/* Exhaustive C99 KAT verifier for all 16 ML-KEM (FIPS 203) & HQC-128/192/256 XAG circuits. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include "pqc_circuits.h"

static uint32_t fips203_compress(uint32_t d, uint32_t x) {
    return (((x << d) + 1664U) / 3329U) & ((1U << d) - 1U);
}

int main(void) {
    /* 1. ML-KEM Compress_1 (strict [0, 4095] & careset [0, 3328]) */
    for (uint32_t x = 0; x < 4096U; x++) {
        uint32_t exp_strict = (x >= 833U && x <= 2496U) ? 1U : 0U;
        if (mlkem_compress1_and10_ad8(x) != exp_strict) { fprintf(stderr, "FAIL compress1_and10 at %u\n", x); return 1; }
        if (mlkem_compress1_strict_and11_ad5(x) != exp_strict) { fprintf(stderr, "FAIL compress1_strict at %u\n", x); return 1; }
        if (x < 3329U) {
            uint32_t exp = fips203_compress(1U, x);
            if (mlkem_compress1_and10_ad8(x) != exp) { fprintf(stderr, "FAIL compress1_and10 careset at %u\n", x); return 1; }
            if (mlkem_compress1_and11_ad4(x) != exp) { fprintf(stderr, "FAIL compress1_ad4 at %u\n", x); return 1; }
        }
    }
    /* 2. ML-KEM Compress_4 & Compress_5 ([0, 3328]) */
    for (uint32_t x = 0; x < 3329U; x++) {
        uint32_t e4 = fips203_compress(4U, x);
        uint32_t e5 = fips203_compress(5U, x);
        if (mlkem_compress4_and28_ad17(x) != e4) { fprintf(stderr, "FAIL compress4_28 at %u\n", x); return 1; }
        if (mlkem_compress4_and50_ad6(x) != e4)  { fprintf(stderr, "FAIL compress4_ad6 at %u\n", x); return 1; }
        if (mlkem_compress5_and29_ad17(x) != e5) { fprintf(stderr, "FAIL compress5_29 at %u\n", x); return 1; }
        if (mlkem_compress5_and51_ad6(x) != e5)  { fprintf(stderr, "FAIL compress5_ad6 at %u\n", x); return 1; }
    }
    /* 3. ML-KEM mod3329_sub13 ([0, 6657]) */
    for (uint32_t x = 0; x < 6658U; x++) {
        uint32_t exp = (x >= 3329U) ? (x - 3329U) : x;
        if (mlkem_mod3329_sub13_and31_ad5(x) != exp) { fprintf(stderr, "FAIL mod3329_sub13 at %u\n", x); return 1; }
    }
    /* 4. HQC-128 RM(1,7) find_peaks |t| > peak (all 2^19 = 524,288 inputs) */
    for (uint32_t peak = 0; peak < 512U; peak++) {
        for (uint32_t t = 0; t < 1024U; t++) {
            uint32_t abs_t = (t < 512U) ? t : (1024U - t);
            uint32_t exp = (abs_t > peak) ? 1U : 0U;
            uint32_t inp = t | (peak << 10);
            if (hqc_rm17_abs_gt_and9_ad9(inp) != exp)  { fprintf(stderr, "FAIL hqc_abs9 at t=%u p=%u\n", t, peak); return 1; }
            if (hqc_rm17_abs_gt_and23_ad4(inp) != exp) { fprintf(stderr, "FAIL hqc_abs_ad4 at t=%u p=%u\n", t, peak); return 1; }
        }
    }
    /* 5. HQC-128 masked vector sampling x mod 17669 (all 65,536 inputs) */
    for (uint32_t x = 0; x < 65536U; x++) {
        uint32_t exp = x % 17669U;
        if (hqc_mod17669_u16_and45_ad18(x) != exp) { fprintf(stderr, "FAIL hqc_mod45 at %u\n", x); return 1; }
        if (hqc_mod17669_u16_and62_ad8(x) != exp)  { fprintf(stderr, "FAIL hqc_mod_ad8 at %u\n", x); return 1; }
    }
    /* 6. HQC-128 lazy tournament comparator cmp_tour (all 2^20 = 1,048,576 signed pairs) */
    for (uint32_t b = 0; b < 1024U; b++) {
        uint32_t sb = b >> 9;
        uint32_t ub = (b & 511U) ^ (sb ? 511U : 0U);
        for (uint32_t a = 0; a < 1024U; a++) {
            uint32_t sa = a >> 9;
            uint32_t ua = (a & 511U) ^ (sa ? 511U : 0U);
            uint32_t exp = (ua + (511U ^ ub) + sa >= 512U) ? 1U : 0U;
            uint32_t inp = a | (b << 10);
            if (hqc128_rm17_cmp_tour_and9_ad9(inp) != exp)  { fprintf(stderr, "FAIL cmp_tour9 at a=%u b=%u\n", a, b); return 1; }
            if (hqc128_rm17_cmp_tour_and22_ad4(inp) != exp) { fprintf(stderr, "FAIL cmp_tour22 at a=%u b=%u\n", a, b); return 1; }
        }
    }
    /* 7. HQC-192/256 lazy tournament comparator cmp_tour (all 2^22 = 4,194,304 signed pairs) */
    for (uint32_t b = 0; b < 2048U; b++) {
        uint32_t sb = b >> 10;
        uint32_t ub = (b & 1023U) ^ (sb ? 1023U : 0U);
        for (uint32_t a = 0; a < 2048U; a++) {
            uint32_t sa = a >> 10;
            uint32_t ua = (a & 1023U) ^ (sa ? 1023U : 0U);
            uint32_t exp = (ua + (1023U ^ ub) + sa >= 1024U) ? 1U : 0U;
            uint32_t inp = a | (b << 11);
            if (hqc192_rm17_cmp_tour_and10_ad10(inp) != exp) { fprintf(stderr, "FAIL cmp_tour10 at a=%u b=%u\n", a, b); return 1; }
            if (hqc192_rm17_cmp_tour_and25_ad4(inp) != exp)  { fprintf(stderr, "FAIL cmp_tour25 at a=%u b=%u\n", a, b); return 1; }
        }
    }
    printf("PASS: All 16 C99 ML-KEM & HQC-128/192/256 XAG circuits verified exhaustively (0 mismatches).\n");
    return 0;
}
