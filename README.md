# pqc-formal-circuits

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25104437.svg)](https://doi.org/10.5281/zenodo.25104437)

<sub><b>we*</b> = one independent researcher (<a href="https://github.com/mizopl">@mizopl</a>) + AI coding agents + deterministic verifiers · ORCID: <a href="https://orcid.org/0009-0006-0288-4294">0009-0006-0288-4294</a> · DOI: <a href="https://doi.org/10.5281/zenodo.25104437">10.5281/zenodo.25104437</a> · MIT License</sub>

Machine-checked (`Lean 4.36.0`, zero Mathlib, `0 sorryAx`, `0 native_decide`, `0 ofReduceBool`, `0` custom axioms) low-`AND` (multiplicative complexity, `MC`) and low-`AND`-depth (`AD`) Boolean XAG circuits, exact complexity lower bounds, and a universal parametric signed-magnitude complexity dichotomy (`forall w >= 1`) for nonlinear masked and MPC primitives in **NIST FIPS 203 (ML-KEM, `q = 3329`)** and **NIST HQC-128 / HQC-192 / HQC-256**.

All 16 circuits are exported in four formats: canonical JSON (`circuits/`), **Bristol Fashion** for `MP-SPDZ` and MPC engines (`bristol_fashion/`), combinational Verilog-2001 (`rtl/`), and constant-time branchless C99 (`c99/`).

---

## Limitations First (Scope & Assumptions)

1. **Validation Tier (`Tier A` formal kernel + exhaustive bit-parallel check):** All 44 Lean 4 headline theorems (`88/88` audited declarations across `PqcCircuits.*` and `Challenge.*`) compile under `leanprover/lean4:v4.36.0` with zero Mathlib and pass `leanchecker` strictly inside Lean's three standard axioms `{propext, Classical.choice, Quot.sound}` (`0 sorryAx`, `0 native_decide`, `0 ofReduceBool`). All 16 JSON circuits, all 16 Bristol Fashion `.txt` circuits, and the constant-time branchless C99 header are verified exhaustively over 100% of their input domains (up to `2^22 = 4,194,304` inputs) by `./verify_all.sh`.
2. **Boolean XAG model (not arithmetic-share pre-shifts):** Every circuit operates on raw Boolean-shared bit-vectors (`AND`, `XOR`, `NOT`), the standard setting after `A2B` conversion or in Boolean-masked hardware and MPC. These counts are not directly comparable to arithmetic-domain pre-shifts such as Bos et al. (CHES 2021), where `(x - 833) mod 3329` is assumed free in arithmetic shares prior to `A2B`.
3. **Care-set vs. strict domains explicitly separated:** Circuits marked `[0, 3328]` or `[0, 6657]` rely on valid modular input ranges; they are not guaranteed to match the mathematical formula on out-of-range inputs (`[3329, 4095]` or `[6658, 8191]`) unless explicitly labeled `strict [0, 4095]` (provided separately for `Compress_1`).
4. **Exact tie-breaking caveat for `cmp_tour` (`hqc*_rm17_cmp_tour_*`):** On every strict inequality (`|a| > |b|` or `|a| < |b|`), `cmp_tour(a, b)` is 100% exact (including `-2^w`) and is formally proved (`cmp_tour_tournament_sound`) to preserve the exact maximum magnitude across any sequential fold or binary tournament tree. On an **exact tie `|a| = |b|` with `b < 0`**, `cmp_tour` returns `true` (selecting `a`; positive beats negative on `|+k| = |-k|`), whereas the NIST HQC reference C `find_peaks` uses strict `>` (lowest index wins). For Reed-Muller maximum-likelihood decoding of valid ciphertexts under FO re-encryption both tied peaks have identical Euclidean distance, so the recovered peak magnitude is identical, but `cmp_tour` is **not** bit-for-bit identical to NIST HQC reference C on adversarial or malformed inputs that hit an exact maximum-magnitude tie. Our machine-checked theorem `signed_abs_gt_signed_lower_bound` proves that relaxing tie-breaking is mathematically necessary to cross the `2w + 1` AND-gate barrier.
5. **Combinational netlists only (no glitch-resistant gadget insertion):** This repository provides minimal combinational XAG netlists (`AND` count and `AND` depth) in JSON, Bristol Fashion, Verilog-2001, and C99. Inserting HPC2/DOM/PINI register stages and fresh randomness masks for physical FPGA/ASIC probing security is left to the hardware integrator.
6. **HQC modular reduction scope:** `hqc_mod17669_u16_*` covers fixed-modulus reduction `x mod 17669` (HQC-128 on `uint16`); variable-divisor Fisher-Yates vector sampling `mod (n - i)` is a separate primitive not covered here. For HQC-192 (`35851`) and HQC-256 (`57637`), `2n > 65535`, so `uint16` reduction is already a single conditional subtraction.
7. **Negative result preserved:** An attempted radix-256 seam decomposition for `mod3329_sub13` targeting `<= 19 AND, AD <= 6` was falsified by SAT (`UNSAT` for `k_top <= 4` unconstrained and `k_top = 5..8` at `AD <= 5`). The certified `31 AND, AD = 5` circuit uses a direct algebraic shared-prefix collapse instead.

---

## In Plain Language

Post-quantum encryption standards such as **ML-KEM (FIPS 203)** and **HQC** protect internet traffic against quantum and classical cryptanalysis. When those algorithms run inside smartcards, hardware security modules, or multi-party computation (MPC) servers where no single machine holds the secret key, ordinary integer code leaks secret bits through power draw, electromagnetic emissions, or timing. Engineers defend against these side-channel attacks by splitting secrets into random shares and evaluating masked Boolean logic circuits made of `XOR` and `AND` gates.

In both masked hardware and MPC, `XOR` gates are nearly free, while every `AND` gate consumes fresh randomness, silicon area, or network bandwidth, and the circuit's `AND`-depth directly sets the number of sequential communication rounds or pipeline register stages. This package provides 16 compact Boolean circuits for the nonlinear bottlenecks of ML-KEM (`Compress_1`, `Compress_4`, `Compress_5`, `mod 3329`) and HQC (`RM(1,7) find_peaks` and `x mod 17669`), together with formal Lean 4 proofs showing that the circuits match the exact mathematical specification on every input and proving exact lower bounds (`MC = 10`, `AD = 4` for `Compress_1`; a universal 2x multiplicative complexity cliff `w` vs. `2w + 1` for signed-magnitude comparisons).

- **Central Files:**
  - Specification & Lean 4 TCB (`0` internal imports): [`lean4_certs/PqcCircuits/Statements.lean`](./lean4_certs/PqcCircuits/Statements.lean)
  - Universal Parametric Dichotomy (`forall w >= 1`): [`lean4_certs/PqcCircuits/Dichotomy.lean`](./lean4_certs/PqcCircuits/Dichotomy.lean)
  - One-Command Verifier (JSON + Bristol Fashion + C99 + Lean 4): [`verify_all.sh`](./verify_all.sh) and [`verify_all_circuits.py`](./verify_all_circuits.py)

---

## One-Command Verification

```bash
chmod +x verify_all.sh
./verify_all.sh
```

This runs six checks from scratch:
1. `python3 verify_all_circuits.py`: bit-parallel exhaustive check of all 16 JSON circuits (`< 0.3s`).
2. `python3 verify_all_circuits.py --corrupt`: adversarial decoy self-test (care-set leak, output bit flip, cyclic DAG; must exit `1`).
3. `python3 verify_bristol_fashion.py`: standalone Bristol Fashion parser + exhaustive bit-parallel verification of all 16 `.txt` circuits and exact `AND`/`AD` parity with `manifest.json`.
4. `python3 verify_bristol_fashion.py --corrupt`: adversarial Bristol Fashion decoy check (must exit `1`).
5. `cc -O2 -std=c99 -Wall -Wextra -Werror c99/test_kat_c99.c -Ic99`: exhaustive constant-time branchless C99 KAT verification (skipped with a note if `cc` is absent).
6. `cd lean4_certs && lake build PqcCircuits Challenge AuditAxioms` + modular `lake env leanchecker` across all 6 proof modules (skipped with a note if `lake` is absent).

---

## Campaign Reasoning Tree & Knowledge Constellation

<p align="center">
  <a href="./assets/arbor_spotlight_pqc_dark.svg">
    <picture>
      <source media="(prefers-color-scheme: dark)" srcset="./assets/arbor_spotlight_pqc_dark.svg">
      <source media="(prefers-color-scheme: light)" srcset="./assets/arbor_spotlight_pqc_light.svg">
      <img alt="Arbor Scientiae spotlight for PQC Formal Circuits (ML-KEM & HQC)" src="./assets/arbor_spotlight_pqc_dark.svg" width="100%">
    </picture>
  </a>
  <br>
  <sub><b>Arbor Scientiae Spotlight (Click-to-Lock):</b> <code>pqc-formal-circuits</code> inside the public <code>v1 -> v26</code> research tree (<a href="./assets/arbor_spotlight_pqc_dark.svg">dark</a> · <a href="./assets/arbor_spotlight_pqc_light.svg">light</a>).</sub>
</p>

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="./assets/we_star_constellation_dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="./assets/we_star_constellation_light.svg">
    <img alt="we* Knowledge Constellation pointing to lean4_certs/PqcCircuits/Statements.lean" src="./assets/we_star_constellation_dark.svg" width="74%">
  </picture>
</p>

---

## Certified Circuits Summary (16 Circuits, 44 Lean 4 Headline Theorems)

| Primitive | Domain | Circuit Name | `AND` | `AD` | Same-Harness Baseline | Delta | Lean 4 Theorem |
| :--- | :--- | :--- | :---: | :---: | :--- | :--- | :--- |
| **ML-KEM `Compress_1`** | Strict `[0, 4095]` & `[0, 3328]` | `mlkem_compress1_and10_ad8` | **10** | 8 | 14 AND AD=12 ripple; 15 AND AD=11 ROBDD; 68 AND AD=18 Barrett | **Exact `MC = 10`** (`-28.6%` vs ripple) | `compress1_opt_and10_*` + `compress1_exact_lower_bounds` |
| **ML-KEM `Compress_1`** | Care-set `[0, 3328]` | `mlkem_compress1_and11_ad4` | **11** | **4** | 43 AND AD=8 prefix; 14 AND AD=12 ripple | **Exact `AD = 4`** (`-74.4%` AND, `-4` AD vs prefix) | `compress1_ad4_careset` + `compress1_exact_lower_bounds` |
| **ML-KEM `Compress_1`** | Strict `[0, 4095]` | `mlkem_compress1_strict_and11_ad5` | **11** | **5** | 43 AND AD=8 prefix | `-74.4%` AND, `-3` AD | `compress1_strict_and11_ad5` |
| **ML-KEM `Compress_4`** | Care-set `[0, 3328]` | `mlkem_compress4_and28_ad17` | **28** | 17 | 68 AND AD=11 ROBDD; 71 AND AD=18 Barrett | `-58.8%` AND vs ROBDD (`-60.6%` vs Barrett) | `compress4_and28_careset` |
| **ML-KEM `Compress_4`** | Care-set `[0, 3328]` | `mlkem_compress4_and50_ad6` | **50** | **6** | 68 AND AD=11 ROBDD; 71 AND AD=18 Barrett | `-26.5%` AND, `-5` AD vs ROBDD | `compress4_ad6_careset` |
| **ML-KEM `Compress_5`** | Care-set `[0, 3328]` | `mlkem_compress5_and29_ad17` | **29** | 17 | 72 AND AD=18 Barrett; 108 AND AD=11 ROBDD | `-59.7%` AND vs Barrett (`-73.1%` vs ROBDD) | `compress5_and29_careset` |
| **ML-KEM `Compress_5`** | Care-set `[0, 3328]` | `mlkem_compress5_and51_ad6` | **51** | **6** | 72 AND AD=18 Barrett; 108 AND AD=11 ROBDD | `-29.2%` AND, `-12` AD vs Barrett | `compress5_ad6_careset` |
| **ML-KEM `mod3329_sub13`** | Care-set `[0, 6657]` | `mlkem_mod3329_sub13_and31_ad5` | **31** | **5** | 58 AND AD=7 prefix; 75 AND AD=30 Barrett | `-46.6%` AND, `-2` AD vs prefix | `mod3329_sub13_ad5_careset` |
| **HQC-128 `RM(1,7) \|t\|>peak`** | All `524,288` (`19`-bit) | `hqc_rm17_abs_gt_and9_ad9` | **9** | 9 | 19 AND AD=10 textbook `abs`+`>` ripple | **Exact `MC = 9`** (`-52.6%` AND) | `hqc_rm17_abs_gt_and9_exact` + `signed_abs_gt_exact_mc` |
| **HQC-128 `RM(1,7) \|t\|>peak`** | All `524,288` (`19`-bit) | `hqc_rm17_abs_gt_and23_ad4` | **23** | **4** | 36 AND AD=9 textbook `abs`+`>` Sklansky | **Exact `AD = 4`** (`-36.1%` AND, `-5` AD) | `hqc_rm17_abs_gt_ad4_exact` |
| **HQC-128 `RM(1,7) cmp_tour`** | All `1,048,576` (`20`-bit) | `hqc128_rm17_cmp_tour_and9_ad9` | **9** | 9 | 25+ AND (`abs`+`abs`+`>`); `MC(\|a\|>\|b\|) >= 19` | **Exact `MC = 9`** (`0` `abs` subcircuits) | `hqc128_cmp_tour_and9_exact` + `signed_abs_cmp_tour_exact_mc` |
| **HQC-128 `RM(1,7) cmp_tour`** | All `1,048,576` (`20`-bit) | `hqc128_rm17_cmp_tour_and22_ad4` | **22** | **4** | `AD(\|a\|>\|b\|) >= 5` (universal lower bound) | **Exact `AD = 4`** (128-elem tournament `AD = 35`) | `hqc128_cmp_tour_ad4_exact` |
| **HQC-192/256 `RM(1,7) cmp_tour`** | All `4,194,304` (`22`-bit) | `hqc192_rm17_cmp_tour_and10_ad10` | **10** | 10 | 28+ AND (`abs`+`abs`+`>`); `MC(\|a\|>\|b\|) >= 21` | **Exact `MC = 10`** (`0` `abs` subcircuits) | `hqc192_cmp_tour_and10_exact` + `signed_abs_cmp_tour_exact_mc` |
| **HQC-192/256 `RM(1,7) cmp_tour`** | All `4,194,304` (`22`-bit) | `hqc192_rm17_cmp_tour_and25_ad4` | **25** | **4** | `AD(\|a\|>\|b\|) >= 5` (universal lower bound) | **Exact `AD = 4`** (128-elem tournament `AD = 35`) | `hqc192_cmp_tour_ad4_exact` |
| **HQC-128 `x mod 17669`** | All `65,536` (`16`-bit) | `hqc_mod17669_u16_and45_ad18` | **45** | 18 | 85 AND AD=31 2-stage; 126 AND AD=36 Barrett | `-47.1%` AND vs 2-stage (`-64.3%` vs Barrett) | `hqc_mod17669_and45_exact` |
| **HQC-128 `x mod 17669`** | All `65,536` (`16`-bit) | `hqc_mod17669_u16_and62_ad8` | **62** | **8** | 118 AND AD=10 2-stage Sklansky; 126 AND AD=36 Barrett | `-47.5%` AND, `-2` AD vs Sklansky | `hqc_mod17669_ad8_exact` |

---

## Machine-Checked Universal Lower Bounds & Complexity Dichotomy

1. **NIST FIPS 203 ML-KEM `Compress_1` (`lean4_certs/PqcCircuits/LowerBounds.lean`):**
   `compress1_exact_lower_bounds` proves that every XAG circuit agreeing with `fips203Compress 1` on `[0, 3328]` (for arbitrary `nIn`, arbitrary DAG topology, and any don't-care completion on `[3329, 4095]`) satisfies `10 <= c.andCount` and `4 <= c.andDepth`, establishing `MC = 10` and `AD = 4` exactly.
2. **Universal Signed-Magnitude Complexity Dichotomy (`lean4_certs/PqcCircuits/Dichotomy.lean`, `forall w >= 1`, `forall c : Circuit`):**
   - `signed_abs_gt_exact_mc`: **`MC(|t| > p) = w`** (constructive `w`-AND circuit + `w <= c.andCount` and `w + 1 <= 2 ^ c.andDepth`).
   - `signed_abs_cmp_tour_exact_mc`: **`MC(cmp_tour) = w`** (constructive `w`-AND circuit + `w <= c.andCount` and `w + 1 <= 2 ^ c.andDepth`).
   - `signed_abs_ge_lower_bound`: **`2 * w <= c.andCount`** and `2 * w + 1 <= 2 ^ c.andDepth` for `|t| >= p`.
   - `signed_abs_gt_signed_lower_bound` & `signed_abs_ge_signed_lower_bound`: **`2 * w + 1 <= c.andCount`** and `2 * w + 2 <= 2 ^ c.andDepth` for strict `|a| > |b|` and `|a| >= |b|`.
   - `cmp_tour_order_and_ties` & `cmp_tour_tournament_sound`: Exact strict order preservation, explicit tie characterization (`decide (2^w <= b)`), and universal maximum-magnitude soundness for both sequential folds (`tourFold`) and pairwise binary tournament rounds (`tourPairRound`).

---

## Bristol Fashion (`MP-SPDZ` / MPC) Export Details

All 16 netlists in `bristol_fashion/*.txt` follow the standard Bristol Fashion format using strictly `{AND, XOR, INV}` gates with exact `AND`-count and `AND`-depth parity against `manifest.json`:
- Input bits are ordered LSB-first (`wire 0` is bit `0`).
- Two-operand circuits split inputs cleanly on header line 2 (`2 10 9` for `hqc_rm17_abs_gt`, `2 10 10` for `hqc128_rm17_cmp_tour`, `2 11 11` for `hqc192_rm17_cmp_tour`).
- Output wires always occupy the final `n_out` wire indices (LSB-first). Where an internal gate wire was already an output in JSON, a zero-`AND` `XOR` buffer against `x_0 XOR x_0 = 0` routes it to the final output wire without changing `AND`-count or `AND`-depth.

---

## Repository Layout

- `circuits/*.json`: Canonical XAG DAG netlists for all 16 circuits.
- `bristol_fashion/*.txt`: Standard Bristol Fashion netlists for `MP-SPDZ` and MPC engines.
- `rtl/*.v`: Combinational Verilog-2001 hardware modules.
- `c99/pqc_circuits.h`, `c99/test_kat_c99.c`: Constant-time branchless C99 header and exhaustive KAT testbench.
- `lean4_certs/`: Zero-Mathlib Lean `4.36.0` proofs (`PqcCircuits/Statements.lean`, `Proofs.lean`, `LowerBounds.lean`, `HqcProofs.lean`, `Dichotomy.lean`, `Challenge.lean`, `AuditAxioms.lean`, `comparator.json`).
- `verify_all.sh`, `verify_all_circuits.py`, `verify_bristol_fashion.py`: Zero-dependency verification suite with `--corrupt` decoy gates.
- `ci/verify.yml`: Ready-to-enable GitHub Actions CI workflow verifying `SHA256SUMS`, JSON + Bristol Fashion + `--corrupt`, `gcc` C99 KAT, and cold Lean `4.36.0` `lake build` + `leanchecker`.
- `assets/`: Monochrome dark/light `Arbor Scientiae` Click-to-Lock spotlight and `we*` knowledge constellation SVGs.
- `CATALOG.json`, `llms.txt`: Machine-readable index of all 16 circuits (4 formats + SHA-256 digests), 185 Lean 4 declarations, verifiers, and scope limitations for automated tooling and research agents.
- `manifest.json`, `SHA256SUMS`, `CITATION.cff`, `.zenodo.json`, `LICENSE`.

---

*Engineered & verified by **we\*** (PROOFER v26 powered by Gemini + @mizopl).*
