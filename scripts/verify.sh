#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
mkdir -p .lake/release-verification
logs=$(mktemp -d .lake/release-verification/build.XXXXXXXX)
trap 'status=$?; printf "overall\t%s\n" "$status" >> "$logs/status.tsv"' EXIT
printf 'Verification evidence: %s\n' "$logs"
run() {
  local label=$1 status=0
  shift
  "$@" > "$logs/$label.log" 2>&1 || status=$?
  printf '%s\t%s\n' "$label" "$status" | tee -a "$logs/status.tsv"
  tail -n 8 "$logs/$label.log"
  return "$status"
}
run source-check python3 verification/check.py
check_toolchain() { [[ $(lean --githash) == eb6cafb7290e8bd5f2937522d8d804f58f02bafc ]]; }
run toolchain check_toolchain
cpus=$(python3 - <<'PY'
import os
from pathlib import Path
allowed = sorted(os.sched_getaffinity(0))
limit = min(len(allowed), int(os.environ.get('VERIFY_CPUS', '4')))
quota_file = Path('/sys/fs/cgroup/cpu.max')
if quota_file.exists():
    quota, period = quota_file.read_text().split()
    if quota != 'max':
        limit = min(limit, max(1, int(quota) // int(period)))
if limit < 1:
    raise SystemExit('VERIFY_CPUS must be positive')
print(','.join(map(str, allowed[:limit])))
PY
)
{ lean --version; lake --version; printf 'CPU affinity %s\n' "$cpus"; } > "$logs/versions.txt"
run build taskset -c "$cpus" lake build
for suite in Matrix Conditioning Arrays Section5 Origin Appendices; do
  run "solution-$suite" taskset -c "$cpus" lake build "ComparatorChecks.$suite.Solution"
done
run declarations taskset -c "$cpus" lake env lean verification/Check.lean
run axioms python3 verification/check.py --axiom-log "$logs/declarations.log"
