#!/usr/bin/env bash
# Run from the project root with the pinned toolchain and Mathlib available.
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
ulimit -s 65536
sha256sum --strict --check SHA256SUMS
sha256sum --strict --check audit/source.SHA256SUMS
python3 scripts/check.py layout
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
(
  cd audit/almost_perfect
  python3 verify.py
  python3 tamper.py
) > "$work/finite.log"
diff -u audit/almost_perfect/verification.log "$work/finite.log"
cat "$work/finite.log"
lean --version
lake --wfail build
lake build Challenge
lake env python3 scripts/check.py dependencies
lake env python3 scripts/check.py replay
lake comparator | tee "$work/comparator.log"
grep -Fq 'Lean default kernel accepts the solution' "$work/comparator.log"
grep -Fq 'Your solution is okay!' "$work/comparator.log"
echo "PASS all release checks"
