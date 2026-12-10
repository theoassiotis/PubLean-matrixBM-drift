"""Validate source identity, local dependencies and comparator contracts without Lean execution."""
from pathlib import Path
import argparse
import hashlib
import json
import re
import tomllib
from lean_lex import spans, token_hash, self_test

ROOT = Path(__file__).resolve().parents[1]
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
SUITES = ('Matrix', 'Conditioning', 'Arrays', 'Section5', 'Origin', 'Appendices')


def load(path):
    return json.loads((ROOT / path).read_text())


def validate():
    if not __debug__:
        raise SystemExit('Run Python without optimization.')
    self_test()
    expected = {}
    for line in (ROOT / 'verification/files.sha256').read_text().splitlines():
        digest, name = line.split('  ', 1)
        path = ROOT / name
        assert re.fullmatch('[0-9a-f]{64}', digest), name
        assert path.resolve().is_relative_to(ROOT) and not path.is_symlink(), name
        assert hashlib.sha256(path.read_bytes()).hexdigest() == digest, name
        assert name not in expected, name
        expected[name] = digest
    assert not any(p.is_symlink() for p in ROOT.rglob('*')
                   if not any(x in {'.lake', '.git', '__pycache__'} for x in p.relative_to(ROOT).parts)), 'Unexpected payload symlink'
    actual = {p.relative_to(ROOT).as_posix() for p in ROOT.rglob('*') if p.is_file()
              and not any(x in {'.lake', '.git', '__pycache__'} for x in p.relative_to(ROOT).parts)}
    assert actual == set(expected) | {'verification/files.sha256'}, actual ^ set(expected) ^ {'verification/files.sha256'}
    assert not (ROOT / '.github').exists()
    source_contracts = load('verification/lean-sources.json')
    holes = []
    for rel, info in source_contracts.items():
        text = (ROOT / rel).read_text()
        assert token_hash(text) == info['executable_token_sha256'], rel
        holes.extend((rel, word) for kind, word in spans(text)
                     if kind == 'identifier' and word in {'sorry', 'sorryAx', 'admit', 'axiom'})
    assert len(holes) == 26 and all(rel.endswith('/Challenge.lean') and word == 'sorry' for rel, word in holes), holes
    lean_files = {p.relative_to(ROOT).as_posix() for p in ROOT.rglob('*.lean')
                  if not any(x in {'.lake', '.git'} for x in p.relative_to(ROOT).parts)}
    assert lean_files == set(source_contracts) | {'verification/Check.lean'}
    snapshot_hash = hashlib.sha256(json.dumps(source_contracts, sort_keys=True, separators=(',', ':')).encode()).hexdigest()
    source = load('verification/source.json')
    assert snapshot_hash == source['mathematical_source_sha256']
    assert (ROOT / 'lean-toolchain').read_text().strip() == source['lean'] == 'leanprover/lean4:v4.35.0'
    external = {p['name']: (p['url'], p['rev']) for p in source['external_packages']}
    local = {p['name']: p['path'] for p in source['local_packages']}
    assert len(local) == 6 and len(external) == 9
    for prefix in [''] + [p + '/' for p in local.values()]:
        manifest = load(prefix + 'lake-manifest.json')
        own_name = manifest['name']
        expected_packages = set(external) | (set(local) - ({own_name} if prefix else set()))
        package_names = [p['name'] for p in manifest['packages']]
        assert len(package_names) == len(set(package_names)), prefix
        assert set(package_names) == expected_packages, prefix
        for package in manifest['packages']:
            name = package['name']
            if package['type'] == 'git':
                assert (package['url'], package['rev']) == external[name]
                assert re.fullmatch('[0-9a-f]{40}', package['rev'])
                assert package['url'].split('/')[3] in {'leanprover', 'leanprover-community'}
            else:
                assert package['type'] == 'path' and name in local
                assert (ROOT / prefix / package['dir']).resolve() == (ROOT / local[name]).resolve()
        config = tomllib.loads((ROOT / prefix / 'lakefile.toml').read_text())
        assert config['name'] == own_name, prefix
        if prefix:
            assert (ROOT / prefix / config['buildDir']).resolve() == ROOT / '.lake/vendor-build' / own_name
        for requirement in config.get('require', []):
            if requirement['name'] in local:
                assert 'git' not in requirement
                assert (ROOT / prefix / requirement['path']).resolve() == (ROOT / local[requirement['name']]).resolve()
            else:
                assert (requirement['git'], requirement['rev']) == external[requirement['name']]
    statements = load('verification/statements.json')['statements']
    assert len(statements) == 26 and len({s['declaration'] for s in statements}) == 26
    for suite in SUITES:
        config = load(f'comparators/ComparatorChecks/{suite}/comparator.json')
        names = {s['declaration'] for s in statements if s['suite'] == suite}
        assert set(config['theorem_names']) == names
        assert set(config['permitted_axioms']) == ALLOWED_AXIOMS
        assert not config.get('definition_names')
        assert config['challenge_module'] == f'ComparatorChecks.{suite}.Challenge'
        assert config['solution_module'] == f'ComparatorChecks.{suite}.Solution'
    for statement in statements:
        text = (ROOT / statement['source']).read_text()
        name = statement['declaration'].split('.')[-1]
        start = re.search(r'(?m)^(?:public )?theorem ' + re.escape(name) + r'\b', text).start()
        finish = start + re.search(r':=\s*(?:by\s+)?sorry', text[start:]).start()
        assert token_hash(statement['signature']) == statement['signature_token_sha256']
        assert token_hash(text[start:finish].rstrip()) == statement['signature_token_sha256']
    independent = load('comparators/ComparatorChecks/Matrix/independent.json')
    basic = load('comparators/ComparatorChecks/Matrix/comparator.json')
    assert {k: v for k, v in independent.items() if k != 'external_kernels'} == basic
    assert independent['external_kernels'] == {'con-leche': ['con-leche'], 'nanoda': ['nanoda_bin']}
    print(f'File inventory and hashes passed ({len(expected)} files).')
    print(f'Executable Lean contracts passed ({len(source_contracts)} source files).')
    print('Six local companions and nine fixed public dependencies passed.')
    print('26 comparator signatures and isolated challenge placeholders passed.')


def axiom_log(path):
    needed = {s['declaration'] for s in load('verification/statements.json')['statements']}
    found = set()
    for name, raw in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", Path(path).read_text(), re.S):
        assert {x.strip() for x in raw.split(',') if x.strip()} <= ALLOWED_AXIOMS, name
        found.add(name)
    assert needed <= found, needed - found
    print('All 26 transitive axiom reports use only permitted axioms.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--axiom-log')
    options = parser.parse_args()
    validate()
    if options.axiom_log:
        axiom_log(options.axiom_log)
