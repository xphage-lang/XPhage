// ============================================================
// xprt_numeric.h — extended numeric types runtime
//
// The heap-object runtime behind XPhage's `decimal`, `bigint`
// and SIMD lane vector types (f32x4 / f64x2 / i32x4 / i64x2)
// for the xpcompiler LLVM and Lysogen backends. A value of
// one of these types is a pointer to an opaque heap object
// owned by this module; every operation returns a fresh
// object, so the backends' copy-on-store value semantics are
// a deep copy (xprt_*_copy) and a whole-value assignment
// through a ref parameter is xprt_*_assign into the caller's
// object. Objects are leaked by the generated code (no owner
// tracking in those backends yet, exactly like their strings
// and aggregates); the allocation is real, the free is simply
// never emitted yet.
//
// Semantics are the language contract in docs/NUMERIC_TYPES.md,
// identical to the transpiler/XIL generated-code preambles:
// decimal is exact base-10 (coefficient x 10^-scale, exact
// scale-preserving add/subtract/multiply, division exact at
// the preferred scale or half-even to 34 significant digits,
// truncating remainder, half-even quantize/set_scale); bigint
// is arbitrary precision with truncating division, infinite
// two's-complement bitwise operators and arithmetic right
// shift; lane vectors are lane-wise with all-lanes equality
// and lexicographic ordering. The panic paths (division by
// zero, invalid parse text, negative pow/shift, quantize
// scale out of range, lane index out of range, non-finite
// float conversion) print `panic: <message>` to stderr and
// exit 101, stage 0's contract; a panic is never caught by
// vortex/catch, exactly as on the other backends.
//
// to_cstr results are malloc'd NUL-terminated strings the
// caller owns (the backends copy them into their own string
// representation and leak the original, like an extern str
// return). A NULL object reads as the zero value everywhere,
// so a default-constructed slot is never a crash.
// ============================================================
#pragma once
#ifndef XPRT_NUMERIC_H
#define XPRT_NUMERIC_H

#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

// ---- bigint -------------------------------------------------
void*    xprt_bigint_from_i64(int64_t v);
void*    xprt_bigint_from_u64(uint64_t v);
void*    xprt_bigint_parse(const char* text);
void*    xprt_bigint_copy(const void* v);
void     xprt_bigint_assign(void* dst, const void* src);
char*    xprt_bigint_to_cstr(const void* v);
int64_t  xprt_bigint_to_i64(const void* v);    // saturating
uint64_t xprt_bigint_low_bits(const void* v);  // two's-complement low 64
double   xprt_bigint_to_f64(const void* v);
int64_t  xprt_bigint_sign(const void* v);
int64_t  xprt_bigint_is_zero(const void* v);
int64_t  xprt_bigint_bit_len(const void* v);
void*    xprt_bigint_abs(const void* v);
void*    xprt_bigint_neg(const void* v);
void*    xprt_bigint_not(const void* v);
void*    xprt_bigint_pow(const void* v, int64_t exp);
void*    xprt_bigint_gcd(const void* a, const void* b);
void*    xprt_bigint_add(const void* a, const void* b);
void*    xprt_bigint_sub(const void* a, const void* b);
void*    xprt_bigint_mul(const void* a, const void* b);
void*    xprt_bigint_div(const void* a, const void* b);
void*    xprt_bigint_mod(const void* a, const void* b);
void*    xprt_bigint_and(const void* a, const void* b);
void*    xprt_bigint_or(const void* a, const void* b);
void*    xprt_bigint_xor(const void* a, const void* b);
void*    xprt_bigint_shl(const void* a, int64_t count);
void*    xprt_bigint_shr(const void* a, int64_t count);
int64_t  xprt_bigint_cmp(const void* a, const void* b);
uint64_t xprt_bigint_hash(const void* v);

// ---- decimal ------------------------------------------------
void*    xprt_decimal_from_i64(int64_t v);
void*    xprt_decimal_from_u64(uint64_t v);
void*    xprt_decimal_from_f64(double v);
void*    xprt_decimal_from_bigint(const void* v);
void*    xprt_decimal_parse(const char* text);
void*    xprt_decimal_copy(const void* v);
void     xprt_decimal_assign(void* dst, const void* src);
char*    xprt_decimal_to_cstr(const void* v);
double   xprt_decimal_to_f64(const void* v);
void*    xprt_decimal_to_bigint(const void* v);  // truncating
int64_t  xprt_decimal_scale(const void* v);
int64_t  xprt_decimal_sign(const void* v);
int64_t  xprt_decimal_is_zero(const void* v);
void*    xprt_decimal_abs(const void* v);
void*    xprt_decimal_neg(const void* v);
void*    xprt_decimal_quantize(const void* v, int64_t scale);
void*    xprt_decimal_add(const void* a, const void* b);
void*    xprt_decimal_sub(const void* a, const void* b);
void*    xprt_decimal_mul(const void* a, const void* b);
void*    xprt_decimal_div(const void* a, const void* b);
void*    xprt_decimal_mod(const void* a, const void* b);
int64_t  xprt_decimal_cmp(const void* a, const void* b);
uint64_t xprt_decimal_hash(const void* v);

// ---- SIMD lane vectors --------------------------------------
// kind: 0 = f32x4, 1 = f64x2, 2 = i32x4, 3 = i64x2. A lane
// crosses this boundary as its raw bits in a uint64_t (an f32
// lane in the low 32 bits, an i32 lane sign-extended), so one
// signature serves every lane type on both backends.
void*    xprt_simd_zero(int64_t kind);
void*    xprt_simd_splat(int64_t kind, uint64_t lane_bits);
void*    xprt_simd_from_lanes(int64_t kind, uint64_t l0, uint64_t l1,
                              uint64_t l2, uint64_t l3);
void*    xprt_simd_copy(int64_t kind, const void* v);
void     xprt_simd_assign(int64_t kind, void* dst, const void* src);
char*    xprt_simd_to_cstr(int64_t kind, const void* v);
uint64_t xprt_simd_lane(int64_t kind, const void* v, int64_t index);
void*    xprt_simd_with_lane(int64_t kind, const void* v, int64_t index,
                             uint64_t lane_bits);
void*    xprt_simd_add(int64_t kind, const void* a, const void* b);
void*    xprt_simd_sub(int64_t kind, const void* a, const void* b);
void*    xprt_simd_mul(int64_t kind, const void* a, const void* b);
void*    xprt_simd_div(int64_t kind, const void* a, const void* b);
void*    xprt_simd_mod(int64_t kind, const void* a, const void* b);
void*    xprt_simd_neg(int64_t kind, const void* v);
void*    xprt_simd_abs(int64_t kind, const void* v);
void*    xprt_simd_lane_min(int64_t kind, const void* a, const void* b);
void*    xprt_simd_lane_max(int64_t kind, const void* a, const void* b);
uint64_t xprt_simd_sum(int64_t kind, const void* v);
uint64_t xprt_simd_dot(int64_t kind, const void* a, const void* b);
int64_t  xprt_simd_eq(int64_t kind, const void* a, const void* b);
int64_t  xprt_simd_lt(int64_t kind, const void* a, const void* b);
uint64_t xprt_simd_hash(int64_t kind, const void* v);

#ifdef __cplusplus
}
#endif

#endif  // XPRT_NUMERIC_H
