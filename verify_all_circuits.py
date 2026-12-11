#!/usr/bin/env python3
"""
Standalone exact bit-parallel verifier for all 16 ML-KEM (FIPS 203) & HQC-128/192/256 XAG circuits
in circuits/*.json, with a mandatory --corrupt decoy self-test (exits non-zero).
Zero external dependencies (Python 3 stdlib only).
"""

import argparse
import json
import os
import sys
import time
from typing import Dict, List, Tuple

Q_MLKEM = 3329
N_HQC128 = 17669


def check_dag_and_metrics(c: Dict) -> Tuple[bool, int, int, int]:
    n_in = c["n_in"]
    gates = c["gates"]
    depths = [0] * (n_in + len(gates))
    ands = 0
    for idx, g in enumerate(gates):
        w = n_in + idx
        op = g["op"]
        ins = g["in"]
        for inp in ins:
            if not (0 <= inp < w):
                return False, 0, 0, 0
        if op == "AND":
            ands += 1
            depths[w] = max(depths[ins[0]], depths[ins[1]]) + 1
        elif op == "XOR":
            depths[w] = max(depths[ins[0]], depths[ins[1]])
        elif op == "NOT":
            depths[w] = depths[ins[0]]
        elif op in ("CONST0", "CONST1"):
            depths[w] = 0
        else:
            return False, 0, 0, 0
    for o in c["outputs"]:
        if not (0 <= o < n_in + len(gates)):
            return False, 0, 0, 0
    ad = max((depths[o] for o in c["outputs"]), default=0)
    return True, ands, ad, len(gates)


def eval_bp(c: Dict, in_vecs: List[int], full_mask: int) -> List[int]:
    n_in = c["n_in"]
    wires = [0] * (n_in + len(c["gates"]))
    for i in range(n_in):
        wires[i] = in_vecs[i]
    for idx, g in enumerate(c["gates"]):
        op = g["op"]
        ins = g["in"]
        if op == "AND":
            v = wires[ins[0]] & wires[ins[1]]
        elif op == "XOR":
            v = wires[ins[0]] ^ wires[ins[1]]
        elif op == "NOT":
            v = (~wires[ins[0]]) & full_mask
        elif op == "CONST0":
            v = 0
        elif op == "CONST1":
            v = full_mask
        else:
            raise ValueError(op)
        wires[n_in + idx] = v
    return [wires[o] for o in c["outputs"]]


def periodic_input_vecs(n_bits: int) -> List[int]:
    N = 1 << n_bits
    vecs = []
    for bit in range(n_bits):
        half = 1 << bit
        cur = ((1 << half) - 1) << half
        w = 2 * half
        while w < N:
            cur = cur | (cur << w)
            w *= 2
        vecs.append(cur)
    return vecs


def verify_entry(c: Dict, spec: str) -> Tuple[bool, str]:
    ok_dag, ands, ad, tot = check_dag_and_metrics(c)
    if not ok_dag:
        return False, "DAG_ERROR"
    if spec in ("compress1_careset", "compress1_strict", "compress4_careset", "compress5_careset"):
        n_bits = 12
        dom = 4096 if spec == "compress1_strict" else Q_MLKEM
        dom_mask = (1 << dom) - 1
        in_vecs = periodic_input_vecs(n_bits)
        outs = eval_bp(c, in_vecs, (1 << 4096) - 1)
        d = 1 if "compress1" in spec else (4 if "compress4" in spec else 5)
        for b_i in range(d):
            if spec == "compress1_strict":
                exp_bits = ["1" if (833 <= x <= 2496) else "0" for x in range(dom - 1, -1, -1)]
            else:
                exp_bits = [str((((((1 << d) * x + 1664) // Q_MLKEM) & ((1 << d) - 1)) >> b_i) & 1) for x in range(dom - 1, -1, -1)]
            exp_v = int("".join(exp_bits), 2)
            if (outs[b_i] & dom_mask) != exp_v:
                return False, f"MISMATCH_BIT_{b_i}"
        return True, f"AND={ands} AD={ad} TOT={tot}"
    elif spec == "mod3329_sub13_careset":
        dom = 2 * Q_MLKEM
        dom_mask = (1 << dom) - 1
        in_vecs = periodic_input_vecs(13)
        outs = eval_bp(c, in_vecs, (1 << 8192) - 1)
        for b_i in range(12):
            exp_bits = [str((((x - Q_MLKEM if x >= Q_MLKEM else x) >> b_i) & 1)) for x in range(dom - 1, -1, -1)]
            if (outs[b_i] & dom_mask) != int("".join(exp_bits), 2):
                return False, f"MISMATCH_BIT_{b_i}"
        return True, f"AND={ands} AD={ad} TOT={tot}"
    elif spec == "hqc_rm17_abs_gt":
        t_vecs = periodic_input_vecs(10)
        mask_t = (1 << 1024) - 1
        abs_t = [t if t < 512 else 1024 - t for t in range(1024)]
        for peak in range(512):
            in_vecs = t_vecs + [mask_t if ((peak >> b) & 1) else 0 for b in range(9)]
            out_v = eval_bp(c, in_vecs, mask_t)[0]
            exp_v = 0
            for t in range(1024):
                if abs_t[t] > peak:
                    exp_v |= (1 << t)
            if out_v != exp_v:
                return False, f"MISMATCH_PEAK_{peak}"
        return True, f"AND={ands} AD={ad} TOT={tot}"
    elif spec == "hqc_mod17669_u16":
        in_vecs = periodic_input_vecs(16)
        outs = eval_bp(c, in_vecs, (1 << 65536) - 1)
        for b_i in range(15):
            exp_bits = [str(((x % N_HQC128) >> b_i) & 1) for x in range(65535, -1, -1)]
            if outs[b_i] != int("".join(exp_bits), 2):
                return False, f"MISMATCH_BIT_{b_i}"
        return True, f"AND={ands} AD={ad} TOT={tot}"
    elif spec in ("hqc128_rm17_cmp_tour", "hqc192_rm17_cmp_tour"):
        w = 9 if spec == "hqc128_rm17_cmp_tour" else 10
        n_bits = 2 * (w + 1)
        full_mask = (1 << (1 << n_bits)) - 1
        in_vecs = periodic_input_vecs(n_bits)
        sa = in_vecs[w]
        sb = in_vecs[2 * w + 1]
        ua = [in_vecs[i] ^ sa for i in range(w)]
        nub = [(in_vecs[w + 1 + i] ^ sb) ^ full_mask for i in range(w)]
        c_ref = sa
        for i in range(w):
            c_ref = (ua[i] & nub[i]) | (c_ref & (ua[i] ^ nub[i]))
        out_v = eval_bp(c, in_vecs, full_mask)[0]
        if out_v != c_ref:
            return False, f"MISMATCH_CMP_TOUR_W{w}"
        return True, f"AND={ands} AD={ad} TOT={tot}"
    else:
        return False, f"UNKNOWN_SPEC_{spec}"


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--corrupt", action="store_true", help="Run adversarial decoy checks (must fail with rc=1)")
    args = ap.parse_args()

    here = os.path.dirname(os.path.abspath(__file__))
    with open(os.path.join(here, "manifest.json"), "r", encoding="utf-8") as f:
        manifest = json.load(f)

    if args.corrupt:
        # Decoy 1: care-set Compress_1 (valid on [0,3328]) tested against strict [0,4095] -> must fail!
        with open(os.path.join(here, "circuits", "mlkem_compress1_and11_ad4.json"), "r", encoding="utf-8") as f:
            c_cs = json.load(f)
        ok1, msg1 = verify_entry(c_cs, "compress1_strict")
        # Decoy 2: flipped output gate on HQC mod17669 -> must fail!
        with open(os.path.join(here, "circuits", "hqc_mod17669_u16_and45_ad18.json"), "r", encoding="utf-8") as f:
            c_hqc = json.load(f)
        c_hqc["gates"].append({"op": "NOT", "in": [c_hqc["outputs"][0]]})
        c_hqc["outputs"][0] = c_hqc["n_in"] + len(c_hqc["gates"]) - 1
        ok2, msg2 = verify_entry(c_hqc, "hqc_mod17669_u16")
        # Decoy 3: cyclic DAG -> must fail!
        c_cyc = {"n_in": 12, "gates": [{"op": "AND", "in": [0, 12]}], "outputs": [12]}
        ok3, msg3 = verify_entry(c_cyc, "compress1_careset")
        if not ok1 and not ok2 and not ok3:
            print(f"CORRUPT_DECOYS_CAUGHT: careset_vs_strict={msg1}, hqc_flip={msg2}, dag_cycle={msg3}")
            return 1
        print("ERROR: A corrupt decoy was NOT caught!")
        return 0

    t0 = time.perf_counter()
    for entry in manifest:
        with open(os.path.join(here, "circuits", f"{entry['name']}.json"), "r", encoding="utf-8") as f:
            c = json.load(f)
        ok, info = verify_entry(c, entry["spec"])
        print(f"  [{'PASS' if ok else 'FAIL'}] {entry['name']:34s} | {info}")
        if not ok:
            return 1
    dt = (time.perf_counter() - t0) * 1000.0
    print(f"PASS: ALL {len(manifest)} CIRCUITS VERIFIED EXACTLY ({dt:.1f} ms).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
