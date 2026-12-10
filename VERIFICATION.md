# Verification

The exact source inventory is in [verification/files.sha256](verification/files.sha256).
Executable mathematical token hashes and full comparator signatures are in
[verification/lean-sources.json](verification/lean-sources.json) and
[verification/statements.json](verification/statements.json).

## Lightweight source checks

With Python 3.11 or later, run

```sh
python3 verification/check.py
```

This validates the inventory and file hashes, executable Lean token contracts,
26 challenge signatures, isolated challenge placeholders, local companion paths
and exact public dependency pins. It performs no Lean compilation.

## Build, statements and axioms

On Linux with Python 3.11 or later, `taskset`, Lean 4.35.0 and the
locked dependencies available, run

```sh
bash scripts/verify.sh
```

This builds the production library and solution modules, reads all 26 exported
solution declarations through `verification/Check.lean`, and checks their
transitive axiom reports. It verifies the active Lean commit and limits
builds to at most four available CPU cores. `VERIFY_CPUS` can reduce this
limit. The permitted foundational axioms are `propext`,
`Classical.choice` and `Quot.sound`. Mathematical premises in theorem types
are described separately in [CORRESPONDENCE.md](CORRESPONDENCE.md).

## Comparator

On Linux with Bubblewrap, user namespaces, `taskset`, `timeout`, `rg`, Python,
Lean and Lake on `PATH`, run

```sh
bash scripts/verify-comparator.sh
bash scripts/verify-comparator.sh --independent
```

The six suites cover 26 distinct targets. `--independent` additionally checks
the two Matrix targets with the pinned toolchain's `con-leche` and `nanoda_bin`
executables. It requires those binaries on `PATH`.

The runner retains the supported Lake Comparator sandbox and supplies a private
runtime mount. Local companion build artifacts are routed to
`.lake/vendor-build/` within its writable root. The runner requires an isolated
`.lake` directory and obtains public dependencies there. It limits execution to at most four available CPU cores, with
`COMPARATOR_CPUS` available to reduce the limit. Temporary proof exports use
`/dev/shm` by default. Set `COMPARATOR_TMP_BASE` to suitable storage with several
gigabytes available when necessary. `COMPARATOR_TIMEOUT` controls each suite's
timeout. Results and exit statuses are written beneath `.lake/release-verification`.

The challenge modules contain exactly 26 intentional theorem proof placeholders.
They are excluded from the default production build. Each solution module
provides the existing proof at the matching explicit type. Trusted project
imports define the mathematical objects and include supporting proofs.
Comparator compares these environments, checks the permitted axioms and replays
the solutions in Lean's kernel. Additional checkers cover only the targets
specified in their configurations.

See [VERIFICATION_REPORT.md](VERIFICATION_REPORT.md) for the completed checks
and their scope.
