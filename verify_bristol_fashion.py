#!/usr/bin/env python3
"""
Standalone Bristol Fashion (.txt) parser and exhaustive bit-parallel verifier
for all 16 ML-KEM (FIPS 203) & HQC-128/192/256 circuits in bristol_fashion/*.txt.
Verifies official Bristol Fashion header/wire invariants, exact AND-count and
AND-depth parity against manifest.json, and 100% functional equivalence on every
input (up to 2^22 = 4,194,304 inputs). Supports --corrupt decoy self-test.
Zero external dependencies (Python 3 stdlib only).
"""

import argparse
import json
import os
import sys
import time
from typing import Dict, List, Tuple

from verify_all_circuits import verify_entry


def parse_bristol_fashion(path: str) -> Tuple[Dict, List[int], int]:
    with open(path, "r", encoding="utf-8") as f:
        raw_lines = [ln.strip() for ln in f.readlines() if ln.strip()]
    if len(raw_lines) < 3:
        raise ValueError("Header too short")
    n_gates, n_wires = map(int, raw_lines[0].split())
    in_parts = list(map(int, raw_lines[1].split()))
    out_parts = list(map(int, raw_lines[2].split()))
    if in_parts[0] != len(in_parts) - 1:
        raise ValueError("Malformed input header")
    if out_parts[0] != len(out_parts) - 1:
        raise ValueError("Malformed output header")
    n_in = sum(in_parts[1:])
    n_out = sum(out_parts[1:])
    gate_lines = raw_lines[3:]
    if len(gate_lines) != n_gates:
        raise ValueError(f"Gate count mismatch: header={n_gates} actual={len(gate_lines)}")
    if n_in + n_gates != n_wires:
        raise ValueError(f"Wire count mismatch: n_in({n_in}) + n_gates({n_gates}) != n_wires({n_wires})")

    gates = []
    for idx, line in enumerate(gate_lines):
        toks = line.split()
        n_gin, n_gout = int(toks[0]), int(toks[1])
        if n_gout != 1:
            raise ValueError(f"Expected 1 output wire at gate {idx}")
        op = toks[-1]
        expected_w = n_in + idx
        if op in ("AND", "XOR"):
            if n_gin != 2 or len(toks) != 6:
                raise ValueError(f"Malformed {op} gate at {idx}: {line}")
            i0, i1, out_w = int(toks[2]), int(toks[3]), int(toks[4])
            if out_w != expected_w:
                raise ValueError(f"Non-topological wire index {out_w} != {expected_w}")
            gates.append({"op": op, "in": [i0, i1]})
        elif op == "INV":
            if n_gin != 1 or len(toks) != 5:
                raise ValueError(f"Malformed INV gate at {idx}: {line}")
            i0, out_w = int(toks[2]), int(toks[3])
            if out_w != expected_w:
                raise ValueError(f"Non-topological wire index {out_w} != {expected_w}")
            gates.append({"op": "NOT", "in": [i0]})
        else:
            raise ValueError(f"Unsupported Bristol Fashion gate op: {op}")

    outputs = list(range(n_wires - n_out, n_wires))
    return {"n_in": n_in, "gates": gates, "outputs": outputs}, in_parts[1:], n_out


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--corrupt", action="store_true", help="Run adversarial Bristol Fashion decoy check (must exit 1)")
    args = ap.parse_args()

    here = os.path.dirname(os.path.abspath(__file__))
    with open(os.path.join(here, "manifest.json"), "r", encoding="utf-8") as f:
        manifest = json.load(f)

    if args.corrupt:
        c, _, _ = parse_bristol_fashion(os.path.join(here, "bristol_fashion", "mlkem_compress1_and11_ad4.txt"))
        ok1, msg1 = verify_entry(c, "compress1_strict")
        c2, _, _ = parse_bristol_fashion(os.path.join(here, "bristol_fashion", "hqc128_rm17_cmp_tour_and9_ad9.txt"))
        c2["gates"].append({"op": "NOT", "in": [c2["outputs"][0]]})
        c2["outputs"][0] = c2["n_in"] + len(c2["gates"]) - 1
        ok2, msg2 = verify_entry(c2, "hqc128_rm17_cmp_tour")
        if not ok1 and not ok2:
            print(f"BRISTOL_CORRUPT_CAUGHT: careset_vs_strict={msg1}, cmp_tour_flip={msg2}")
            return 1
        print("ERROR: Bristol Fashion corrupt decoy was NOT caught!")
        return 0

    t0 = time.perf_counter()
    for entry in manifest:
        bf_path = os.path.join(here, "bristol_fashion", f"{entry['name']}.txt")
        c, in_split, n_out = parse_bristol_fashion(bf_path)
        if n_out != entry["n_out"]:
            print(f"  [FAIL] {entry['name']}: n_out mismatch {n_out} != {entry['n_out']}")
            return 1
        ok, info = verify_entry(c, entry["spec"])
        # Confirm exact AND-count and AND-depth parity with manifest
        parts = dict(kv.split("=") for kv in info.split())
        if int(parts["AND"]) != entry["and_count"] or int(parts["AD"]) != entry["and_depth"]:
            print(f"  [FAIL] {entry['name']}: metric mismatch {info} vs manifest AND={entry['and_count']} AD={entry['and_depth']}")
            return 1
        print(f"  [{'PASS' if ok else 'FAIL'}] {entry['name']:34s} | split={in_split} -> {n_out} | {info}")
        if not ok:
            return 1
    dt = (time.perf_counter() - t0) * 1000.0
    print(f"PASS: ALL {len(manifest)} BRISTOL FASHION CIRCUITS VERIFIED EXACTLY ({dt:.1f} ms).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
