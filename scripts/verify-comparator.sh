#!/usr/bin/env bash
# Run from an isolated Linux checkout with pinned dependency artifacts available.
set -euo pipefail

root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd -P)
case "${1:-}" in
  "") targets=(Matrix Conditioning Arrays Section5 Origin Appendices) ;;
  --independent) targets=(Matrix Conditioning Arrays Section5 Origin Appendices MatrixIndependent) ;;
  *) echo "usage: $0 [--independent]" >&2; exit 2 ;;
esac
[[ $# -le 1 ]] || exit 2
mkdir -p "$root/.lake/release-verification"
logs=$(mktemp -d "$root/.lake/release-verification/comparator.XXXXXXXX")
trap 'status=$?; printf "overall\t%s\n" "$status" >> "$logs/status.tsv"' EXIT
printf 'Verification evidence: %s\n' "$logs"

case "$root" in
  /tmp|/tmp/*) echo "the checkout must be outside the private /tmp mount" >&2; exit 2 ;;
esac
cd "$root"
lean_bin=$(command -v lean)
lake_bin=$(command -v lake)
test "$("$lean_bin" --githash)" = eb6cafb7290e8bd5f2937522d8d804f58f02bafc
test "$(cat lean-toolchain)" = leanprover/lean4:v4.35.0
test "$(realpath .lake)" = "$root/.lake"
mkdir -p .lake/packages
test "$(realpath .lake/packages)" = "$root/.lake/packages"

python3 verification/check.py > "$logs/source-check.txt"
{ "$lean_bin" --version; "$lake_bin" --version; bwrap --version; } > "$logs/versions.txt"

cpus=$(python3 - <<'PY'
import os
import pathlib

allowed = sorted(os.sched_getaffinity(0))
quota_file = pathlib.Path("/sys/fs/cgroup/cpu.max")
limit = min(len(allowed), int(os.environ.get("COMPARATOR_CPUS", "4")))
if quota_file.exists():
    quota, period = quota_file.read_text().split()
    if quota != "max":
        limit = min(limit, max(1, int(quota) // int(period)))
if limit < 1:
    raise SystemExit("COMPARATOR_CPUS must be positive")
print(",".join(map(str, allowed[:limit])))
PY
)
mode=()
case "${COMPARATOR_PARANOID:-0}" in
  0) ;;
  1) mode=(--paranoid) ;;
  *) echo "COMPARATOR_PARANOID must be 0 or 1" >&2; exit 2 ;;
esac
# The comparable theorem closures can occupy gigabytes before parsing.
# Mount a dedicated temporary directory, never the host /tmp, into the runner.
temporary=$(mktemp -d "${COMPARATOR_TMP_BASE:-/dev/shm}/matrixbm-comparator.XXXXXXXX")
trap 'status=$?; rm -rf -- "$temporary"; printf "overall\t%s\n" "$status" >> "$logs/status.tsv"' EXIT
# A private /run supplies /run/user on minimal Linux images.
# Lake Comparator still invokes its own Bubblewrap sandbox and controls child writes.
sandbox=(taskset -c "$cpus" bwrap --ro-bind / / --bind "$root/.lake" "$root/.lake"
  --bind "$temporary" /tmp --setenv TMPDIR /tmp
  --tmpfs /run --dir /run/user --proc /proc --dev-bind /dev /dev
  --chdir "$root" --die-with-parent --)

result=0
for target in "${targets[@]}"; do
  case "$target" in
    build) args=(build --no-ansi) ;;
    Matrix|Conditioning|Arrays|Section5|Origin|Appendices)
      args=(comparator --config "comparators/ComparatorChecks/$target/comparator.json" "${mode[@]}") ;;
    MatrixIndependent)
      args=(comparator --config comparators/ComparatorChecks/Matrix/independent.json "${mode[@]}") ;;
    *) echo "unknown target: $target" >&2; exit 2 ;;
  esac
  log="$logs/$target.log"
  printf 'CPU affinity %s\n' "$cpus" > "$log"
  printf 'Command lake %s\n' "${args[*]}" >> "$log"
  status=0
  timeout --kill-after=30s "${COMPARATOR_TIMEOUT:-2700s}" "${sandbox[@]}" "$lake_bin" "${args[@]}" >> "$log" 2>&1 || status=$?
  if [[ $target == build && $status == 0 ]] &&
     rg -q 'declaration uses .sorry.' "$log"; then
    echo "Unexpected proof-hole warning in the ordinary project build" >> "$log"
    status=1
  fi
  printf 'Exit status %s\n' "$status" >> "$log"
  printf '%s\t%s\n' "$target" "$status" | tee -a "$logs/status.tsv"
  if (( status != 0 )); then
    result=1
    tail -n 14 "$log" >&2
    if [[ $target == build ]]; then
      break
    fi
  fi
done
exit "$result"
