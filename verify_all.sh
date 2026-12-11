#!/usr/bin/env bash
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"

echo "=== 1. Exact Python Bit-Parallel Verification (all 16 JSON circuits) ==="
python3 -B "$HERE/verify_all_circuits.py"

echo "=== 2. Adversarial JSON Decoy Self-Test (--corrupt must exit non-zero) ==="
if python3 -B "$HERE/verify_all_circuits.py" --corrupt; then
  echo "ERROR: JSON --corrupt exited 0!" >&2
  exit 1
fi

echo "=== 3. Exact Bristol Fashion Verification (all 16 MP-SPDZ .txt circuits) ==="
python3 -B "$HERE/verify_bristol_fashion.py"

echo "=== 4. Adversarial Bristol Fashion Decoy Self-Test (--corrupt must exit non-zero) ==="
if python3 -B "$HERE/verify_bristol_fashion.py" --corrupt; then
  echo "ERROR: Bristol Fashion --corrupt exited 0!" >&2
  exit 1
fi

echo "=== 5. Constant-Time Branchless C99 Exhaustive KAT Testbench ==="
if command -v cc >/dev/null 2>&1; then
  TMP_BIN="$(mktemp "${TMPDIR:-/tmp}/pqc_kat.XXXXXX")"
  trap 'rm -f "$TMP_BIN"' EXIT
  cc -O2 -std=c99 -Wall -Wextra -Werror "$HERE/c99/test_kat_c99.c" -I"$HERE/c99" -o "$TMP_BIN"
  "$TMP_BIN"
else
  echo "NOTE: 'cc' not found in PATH; skipping optional C99 KAT build."
fi

echo "=== 6. Pure-Kernel Lean 4.36.0 Verification (44 headline theorems, 0 Mathlib) ==="
if command -v lake >/dev/null 2>&1; then
  (
    cd "$HERE/lean4_certs"
    lake build PqcCircuits Challenge AuditAxioms
    for mod in PqcCircuits.Statements PqcCircuits.Proofs PqcCircuits.LowerBounds PqcCircuits.HqcProofs PqcCircuits.Dichotomy Challenge; do
      lake env leanchecker "$mod"
    done
  )
  echo "PASS: Lean 4 build, axiom audit, and modular leanchecker (6/6) completed."
else
  echo "NOTE: 'lake' not found in PATH; install elan + leanprover/lean4:v4.36.0 to re-check Lean proofs."
fi
