// ============================================================
// xprt_numeric.c — extended numeric types runtime
// See xprt_numeric.h for the contract. Pure C (malloc / stdio
// / math only), so it builds everywhere xprt builds,
// including wasi. The algorithms follow docs/NUMERIC_TYPES.md:
// sign + little-endian base-2^32 magnitude for bigint, an
// exact base-10 coefficient x 10^-scale for decimal, and raw
// 128-bit lane storage for the SIMD vectors.
// ============================================================
#include "xprt_numeric.h"

#include <ctype.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>


static void num_panic(const char* msg) {
    fflush(stdout);
    fprintf(stderr, "panic: %s\n", msg);
    fflush(stderr);
    exit(101);
}

static void* num_alloc(size_t bytes) {
    void* p = malloc(bytes ? bytes : 1);
    if (!p) num_panic("out of memory");
    return p;
}

static void* num_realloc(void* p, size_t bytes) {
    void* q = realloc(p, bytes ? bytes : 1);
    if (!q) num_panic("out of memory");
    return q;
}

// ============================================================
// bigint
// ============================================================
typedef struct {
    int32_t   sign;  // -1, 0, +1
    uint32_t  n;     // limbs in use, no leading zero limb
    uint32_t  cap;
    uint32_t* mag;   // little-endian base 2^32
} XpBig;

static const XpBig big_zero = {0, 0, 0, NULL};

static const XpBig* big_of(const void* v) {
    return v ? (const XpBig*)v : &big_zero;
}

static XpBig* big_new(uint32_t cap) {
    XpBig* b = (XpBig*)num_alloc(sizeof(XpBig));
    b->sign = 0;
    b->n = 0;
    b->cap = cap;
    b->mag = cap ? (uint32_t*)num_alloc(sizeof(uint32_t) * cap) : NULL;
    return b;
}

static void big_free(XpBig* b) {
    if (!b) return;
    free(b->mag);
    free(b);
}

static void big_reserve(XpBig* b, uint32_t cap) {
    if (cap <= b->cap) return;
    uint32_t next = b->cap ? b->cap : 4;
    while (next < cap) next *= 2;
    b->mag = (uint32_t*)num_realloc(b->mag, sizeof(uint32_t) * next);
    b->cap = next;
}

static void big_norm(XpBig* b) {
    while (b->n > 0 && b->mag[b->n - 1] == 0) b->n--;
    if (b->n == 0) b->sign = 0;
}

static XpBig* big_clone(const XpBig* a) {
    XpBig* b = big_new(a->n);
    b->sign = a->sign;
    b->n = a->n;
    if (a->n) memcpy(b->mag, a->mag, sizeof(uint32_t) * a->n);
    return b;
}

static int big_cmp_mag(const XpBig* a, const XpBig* b) {
    if (a->n != b->n) return a->n < b->n ? -1 : 1;
    for (uint32_t i = a->n; i-- > 0;) {
        if (a->mag[i] != b->mag[i]) return a->mag[i] < b->mag[i] ? -1 : 1;
    }
    return 0;
}

// |a| + |b| as a fresh positive magnitude (sign set by caller).
static XpBig* big_add_mag(const XpBig* a, const XpBig* b) {
    uint32_t n = a->n > b->n ? a->n : b->n;
    XpBig* r = big_new(n + 1);
    uint64_t carry = 0;
    for (uint32_t i = 0; i < n; i++) {
        uint64_t cur = carry + (i < a->n ? a->mag[i] : 0) +
                       (i < b->n ? b->mag[i] : 0);
        r->mag[i] = (uint32_t)cur;
        carry = cur >> 32;
    }
    r->n = n;
    if (carry) r->mag[r->n++] = (uint32_t)carry;
    r->sign = 1;
    big_norm(r);
    return r;
}

// |a| - |b|, requires |a| >= |b|.
static XpBig* big_sub_mag(const XpBig* a, const XpBig* b) {
    XpBig* r = big_new(a->n);
    int64_t borrow = 0;
    for (uint32_t i = 0; i < a->n; i++) {
        int64_t cur = (int64_t)a->mag[i] - borrow -
                      (i < b->n ? (int64_t)b->mag[i] : 0);
        if (cur < 0) {
            cur += (int64_t)1 << 32;
            borrow = 1;
        } else {
            borrow = 0;
        }
        r->mag[i] = (uint32_t)cur;
    }
    r->n = a->n;
    r->sign = 1;
    big_norm(r);
    return r;
}

static XpBig* big_add(const XpBig* a, const XpBig* b) {
    if (a->sign == 0) return big_clone(b);
    if (b->sign == 0) return big_clone(a);
    if (a->sign == b->sign) {
        XpBig* r = big_add_mag(a, b);
        if (r->sign) r->sign = a->sign;
        return r;
    }
    int c = big_cmp_mag(a, b);
    if (c == 0) return big_new(0);
    if (c > 0) {
        XpBig* r = big_sub_mag(a, b);
        if (r->sign) r->sign = a->sign;
        return r;
    }
    XpBig* r = big_sub_mag(b, a);
    if (r->sign) r->sign = b->sign;
    return r;
}

static XpBig* big_neg_clone(const XpBig* a) {
    XpBig* r = big_clone(a);
    r->sign = -r->sign;
    return r;
}

static XpBig* big_sub(const XpBig* a, const XpBig* b) {
    XpBig* nb = big_neg_clone(b);
    XpBig* r = big_add(a, nb);
    big_free(nb);
    return r;
}

static XpBig* big_mul(const XpBig* a, const XpBig* b) {
    if (a->sign == 0 || b->sign == 0) return big_new(0);
    XpBig* r = big_new(a->n + b->n);
    memset(r->mag, 0, sizeof(uint32_t) * (a->n + b->n));
    for (uint32_t i = 0; i < a->n; i++) {
        uint64_t carry = 0;
        for (uint32_t j = 0; j < b->n; j++) {
            uint64_t cur = (uint64_t)r->mag[i + j] +
                           (uint64_t)a->mag[i] * b->mag[j] + carry;
            r->mag[i + j] = (uint32_t)cur;
            carry = cur >> 32;
        }
        r->mag[i + b->n] = (uint32_t)(r->mag[i + b->n] + carry);
    }
    r->n = a->n + b->n;
    r->sign = a->sign * b->sign;
    big_norm(r);
    return r;
}

static void big_mul_small_inplace(XpBig* a, uint32_t m) {
    if (a->sign == 0 || m == 1) return;
    if (m == 0) {
        a->n = 0;
        a->sign = 0;
        return;
    }
    big_reserve(a, a->n + 1);
    uint64_t carry = 0;
    for (uint32_t i = 0; i < a->n; i++) {
        uint64_t cur = (uint64_t)a->mag[i] * m + carry;
        a->mag[i] = (uint32_t)cur;
        carry = cur >> 32;
    }
    if (carry) a->mag[a->n++] = (uint32_t)carry;
}

static void big_add_small_inplace(XpBig* a, uint32_t v) {
    if (v == 0) return;
    if (a->sign == 0) {
        big_reserve(a, 1);
        a->mag[0] = v;
        a->n = 1;
        a->sign = 1;
        return;
    }
    big_reserve(a, a->n + 1);
    uint64_t carry = v;
    uint32_t i = 0;
    while (carry) {
        if (i == a->n) a->mag[a->n++] = 0;
        uint64_t cur = (uint64_t)a->mag[i] + carry;
        a->mag[i] = (uint32_t)cur;
        carry = cur >> 32;
        i++;
    }
}

// a /= d in place (magnitude), returns the remainder.
static uint32_t big_div_small_inplace(XpBig* a, uint32_t d) {
    uint64_t rem = 0;
    for (uint32_t i = a->n; i-- > 0;) {
        uint64_t cur = (rem << 32) | a->mag[i];
        a->mag[i] = (uint32_t)(cur / d);
        rem = cur % d;
    }
    big_norm(a);
    return (uint32_t)rem;
}

static uint32_t big_bit_len_mag(const XpBig* a) {
    if (a->n == 0) return 0;
    uint32_t top = a->mag[a->n - 1];
    uint32_t bits = 0;
    while (top) {
        bits++;
        top >>= 1;
    }
    return (a->n - 1) * 32 + bits;
}

// |a| << bits (bits >= 0), sign preserved.
static XpBig* big_shl(const XpBig* a, uint64_t bits) {
    if (a->sign == 0) return big_new(0);
    uint32_t limbs = (uint32_t)(bits / 32);
    uint32_t rem = (uint32_t)(bits % 32);
    XpBig* r = big_new(a->n + limbs + 1);
    memset(r->mag, 0, sizeof(uint32_t) * (a->n + limbs + 1));
    for (uint32_t i = 0; i < a->n; i++) {
        uint64_t cur = (uint64_t)a->mag[i] << rem;
        r->mag[i + limbs] |= (uint32_t)cur;
        r->mag[i + limbs + 1] |= (uint32_t)(cur >> 32);
    }
    r->n = a->n + limbs + 1;
    r->sign = a->sign;
    big_norm(r);
    return r;
}

// |a| >> bits (bits >= 0), sign preserved (magnitude shift).
static XpBig* big_shr_mag(const XpBig* a, uint64_t bits) {
    uint32_t limbs = (uint32_t)(bits / 32);
    uint32_t rem = (uint32_t)(bits % 32);
    if (limbs >= a->n) return big_new(0);
    XpBig* r = big_new(a->n - limbs);
    for (uint32_t i = limbs; i < a->n; i++) {
        uint32_t lo = a->mag[i] >> rem;
        uint32_t hi = 0;
        if (rem && i + 1 < a->n) hi = a->mag[i + 1] << (32 - rem);
        r->mag[i - limbs] = lo | hi;
    }
    r->n = a->n - limbs;
    r->sign = a->sign;
    big_norm(r);
    return r;
}

// Truncating division: q truncates toward zero, r takes a's
// sign (C/Java rule). b must be non-zero.
static void big_divmod(const XpBig* a, const XpBig* b, XpBig** q_out,
                       XpBig** r_out) {
    if (big_cmp_mag(a, b) < 0) {
        *q_out = big_new(0);
        *r_out = big_clone(a);
        return;
    }
    // Binary long division on magnitudes, the same algorithm
    // the generated-code preambles use.
    XpBig* rem = big_clone(a);
    rem->sign = 1;
    XpBig* quo = big_new(a->n);
    memset(quo->mag, 0, sizeof(uint32_t) * (a->n ? a->n : 1));
    quo->n = a->n;
    quo->sign = 1;
    int64_t shift = (int64_t)big_bit_len_mag(a) - (int64_t)big_bit_len_mag(b);
    XpBig* shifted = big_shl(b, (uint64_t)shift);
    shifted->sign = 1;
    for (int64_t i = shift; i >= 0; i--) {
        if (big_cmp_mag(rem, shifted) >= 0) {
            XpBig* next = big_sub_mag(rem, shifted);
            big_free(rem);
            rem = next;
            quo->mag[i / 32] |= (uint32_t)1 << (i % 32);
        }
        XpBig* half = big_shr_mag(shifted, 1);
        big_free(shifted);
        shifted = half;
        if (shifted->n) shifted->sign = 1;
    }
    big_free(shifted);
    big_norm(quo);
    if (quo->sign) quo->sign = a->sign * b->sign;
    if (rem->n) {
        rem->sign = a->sign;
    } else {
        rem->sign = 0;
    }
    *q_out = quo;
    *r_out = rem;
}

static int big_cmp(const XpBig* a, const XpBig* b) {
    if (a->sign != b->sign) return a->sign < b->sign ? -1 : 1;
    if (a->sign == 0) return 0;
    int c = big_cmp_mag(a, b);
    return a->sign > 0 ? c : -c;
}

// Infinite two's-complement bitwise: materialise sign-extended
// limbs up to a width that covers both operands plus a sign
// limb, combine, then convert back to sign + magnitude.
static uint32_t big_tc_limb(const XpBig* a, uint32_t i, int negated) {
    // Two's-complement limb of a at position i. For a negative
    // a = -m, the representation is ~m + 1 over the infinite
    // width; negated=1 asks for the inverted magnitude limbs
    // before the +1, handled by big_tc_materialise.
    uint32_t m = i < a->n ? a->mag[i] : 0;
    return negated ? ~m : m;
}

static void big_tc_materialise(const XpBig* a, uint32_t width, uint32_t* out) {
    if (a->sign >= 0) {
        for (uint32_t i = 0; i < width; i++) out[i] = big_tc_limb(a, i, 0);
        return;
    }
    uint64_t carry = 1;
    for (uint32_t i = 0; i < width; i++) {
        uint64_t cur = (uint64_t)big_tc_limb(a, i, 1) + carry;
        out[i] = (uint32_t)cur;
        carry = cur >> 32;
    }
}

static XpBig* big_from_tc(const uint32_t* limbs, uint32_t width) {
    int negative = width > 0 && (limbs[width - 1] & 0x80000000u) != 0;
    XpBig* r = big_new(width);
    if (!negative) {
        memcpy(r->mag, limbs, sizeof(uint32_t) * width);
        r->n = width;
        r->sign = 1;
    } else {
        uint64_t carry = 1;
        for (uint32_t i = 0; i < width; i++) {
            uint64_t cur = (uint64_t)(~limbs[i]) + carry;
            r->mag[i] = (uint32_t)cur;
            carry = cur >> 32;
        }
        r->n = width;
        r->sign = -1;
    }
    big_norm(r);
    return r;
}

// op: 0 = and, 1 = or, 2 = xor
static XpBig* big_bitwise(const XpBig* a, const XpBig* b, int op) {
    uint32_t width = (a->n > b->n ? a->n : b->n) + 2;
    uint32_t* la = (uint32_t*)num_alloc(sizeof(uint32_t) * width);
    uint32_t* lb = (uint32_t*)num_alloc(sizeof(uint32_t) * width);
    uint32_t* lr = (uint32_t*)num_alloc(sizeof(uint32_t) * width);
    big_tc_materialise(a, width, la);
    big_tc_materialise(b, width, lb);
    for (uint32_t i = 0; i < width; i++) {
        lr[i] = op == 0 ? (la[i] & lb[i]) : op == 1 ? (la[i] | lb[i])
                                                    : (la[i] ^ lb[i]);
    }
    XpBig* r = big_from_tc(lr, width);
    free(la);
    free(lb);
    free(lr);
    return r;
}

static XpBig* big_from_u64(uint64_t v) {
    XpBig* r = big_new(2);
    r->mag[0] = (uint32_t)v;
    r->mag[1] = (uint32_t)(v >> 32);
    r->n = 2;
    r->sign = 1;
    big_norm(r);
    return r;
}

static XpBig* big_from_i64(int64_t v) {
    if (v >= 0) return big_from_u64((uint64_t)v);
    XpBig* r = big_from_u64((uint64_t)(-(v + 1)) + 1);
    if (r->sign) r->sign = -1;
    return r;
}

// Parse [+-]?digits, the whole string. Panics on anything else.
static XpBig* big_parse(const char* text) {
    const char* p = text;
    int negative = 0;
    if (*p == '+' || *p == '-') {
        negative = *p == '-';
        p++;
    }
    if (!isdigit((unsigned char)*p)) num_panic("bigint: invalid integer text");
    XpBig* r = big_new(4);
    r->sign = 1;
    for (; *p; p++) {
        if (!isdigit((unsigned char)*p)) {
            big_free(r);
            num_panic("bigint: invalid integer text");
        }
        big_mul_small_inplace(r, 10);
        big_add_small_inplace(r, (uint32_t)(*p - '0'));
    }
    if (r->n == 0) {
        r->sign = 0;
    } else if (negative) {
        r->sign = -1;
    }
    return r;
}

static char* big_to_cstr(const XpBig* a) {
    if (a->sign == 0) {
        char* s = (char*)num_alloc(2);
        s[0] = '0';
        s[1] = '\0';
        return s;
    }
    XpBig* work = big_clone(a);
    work->sign = 1;
    // 10^9 chunks, least significant first.
    size_t cap = 16, count = 0;
    uint32_t* chunks = (uint32_t*)num_alloc(sizeof(uint32_t) * cap);
    while (work->n > 0) {
        if (count == cap) {
            cap *= 2;
            chunks = (uint32_t*)num_realloc(chunks, sizeof(uint32_t) * cap);
        }
        chunks[count++] = big_div_small_inplace(work, 1000000000u);
    }
    big_free(work);
    size_t len = (a->sign < 0 ? 1 : 0) + count * 9 + 1;
    char* s = (char*)num_alloc(len);
    char* w = s;
    if (a->sign < 0) *w++ = '-';
    w += sprintf(w, "%u", chunks[count - 1]);
    for (size_t i = count - 1; i-- > 0;) w += sprintf(w, "%09u", chunks[i]);
    free(chunks);
    return s;
}

static XpBig* big_pow10(uint64_t exp) {
    XpBig* r = big_from_u64(1);
    while (exp >= 9) {
        big_mul_small_inplace(r, 1000000000u);
        exp -= 9;
    }
    uint32_t m = 1;
    while (exp--) m *= 10;
    big_mul_small_inplace(r, m);
    return r;
}

static uint64_t big_hash(const XpBig* a) {
    uint64_t h = 1469598103934665603ULL ^ (uint64_t)(a->sign + 1);
    for (uint32_t i = 0; i < a->n; i++) {
        h ^= a->mag[i];
        h *= 1099511628211ULL;
    }
    return h;
}

void* xprt_bigint_from_i64(int64_t v) { return big_from_i64(v); }
void* xprt_bigint_from_u64(uint64_t v) { return big_from_u64(v); }
void* xprt_bigint_parse(const char* text) { return big_parse(text); }
void* xprt_bigint_copy(const void* v) { return big_clone(big_of(v)); }

void xprt_bigint_assign(void* dst, const void* src) {
    XpBig* d = (XpBig*)dst;
    const XpBig* s = big_of(src);
    if (d == s) return;
    free(d->mag);
    d->mag = NULL;
    d->cap = 0;
    d->n = 0;
    d->sign = 0;
    big_reserve(d, s->n);
    if (s->n) memcpy(d->mag, s->mag, sizeof(uint32_t) * s->n);
    d->n = s->n;
    d->sign = s->sign;
}

char* xprt_bigint_to_cstr(const void* v) { return big_to_cstr(big_of(v)); }

int64_t xprt_bigint_to_i64(const void* v) {
    const XpBig* a = big_of(v);
    if (a->sign == 0) return 0;
    if (a->n > 2) return a->sign > 0 ? INT64_MAX : INT64_MIN;
    uint64_t mag = a->mag[0] | ((uint64_t)(a->n > 1 ? a->mag[1] : 0) << 32);
    if (a->sign > 0) {
        return mag > (uint64_t)INT64_MAX ? INT64_MAX : (int64_t)mag;
    }
    if (mag >= (uint64_t)INT64_MAX + 1) return INT64_MIN;
    return -(int64_t)mag;
}

uint64_t xprt_bigint_low_bits(const void* v) {
    const XpBig* a = big_of(v);
    uint64_t mag = 0;
    if (a->n > 0) mag = a->mag[0];
    if (a->n > 1) mag |= (uint64_t)a->mag[1] << 32;
    return a->sign < 0 ? (uint64_t)(0 - mag) : mag;
}

double xprt_bigint_to_f64(const void* v) {
    const XpBig* a = big_of(v);
    double r = 0.0;
    for (uint32_t i = a->n; i-- > 0;) r = r * 4294967296.0 + (double)a->mag[i];
    return a->sign < 0 ? -r : r;
}

int64_t xprt_bigint_sign(const void* v) { return big_of(v)->sign; }
int64_t xprt_bigint_is_zero(const void* v) { return big_of(v)->sign == 0; }

int64_t xprt_bigint_bit_len(const void* v) {
    return (int64_t)big_bit_len_mag(big_of(v));
}

void* xprt_bigint_abs(const void* v) {
    XpBig* r = big_clone(big_of(v));
    if (r->sign < 0) r->sign = 1;
    return r;
}

void* xprt_bigint_neg(const void* v) { return big_neg_clone(big_of(v)); }

void* xprt_bigint_not(const void* v) {
    // ~a == -a - 1 in infinite two's complement.
    XpBig* n = big_neg_clone(big_of(v));
    XpBig* one = big_from_u64(1);
    XpBig* r = big_sub(n, one);
    big_free(n);
    big_free(one);
    return r;
}

void* xprt_bigint_pow(const void* v, int64_t exp) {
    if (exp < 0) num_panic("bigint.pow: negative exponent");
    XpBig* result = big_from_u64(1);
    XpBig* base = big_clone(big_of(v));
    uint64_t e = (uint64_t)exp;
    while (e) {
        if (e & 1) {
            XpBig* next = big_mul(result, base);
            big_free(result);
            result = next;
        }
        e >>= 1;
        if (e) {
            XpBig* next = big_mul(base, base);
            big_free(base);
            base = next;
        }
    }
    big_free(base);
    return result;
}

void* xprt_bigint_gcd(const void* a, const void* b) {
    XpBig* x = big_clone(big_of(a));
    XpBig* y = big_clone(big_of(b));
    if (x->sign < 0) x->sign = 1;
    if (y->sign < 0) y->sign = 1;
    while (y->sign != 0) {
        XpBig *q, *r;
        big_divmod(x, y, &q, &r);
        big_free(q);
        big_free(x);
        x = y;
        y = r;
        if (y->sign < 0) y->sign = 1;
    }
    big_free(y);
    return x;
}

void* xprt_bigint_add(const void* a, const void* b) {
    return big_add(big_of(a), big_of(b));
}
void* xprt_bigint_sub(const void* a, const void* b) {
    return big_sub(big_of(a), big_of(b));
}
void* xprt_bigint_mul(const void* a, const void* b) {
    return big_mul(big_of(a), big_of(b));
}

void* xprt_bigint_div(const void* a, const void* b) {
    if (big_of(b)->sign == 0) num_panic("division by zero");
    XpBig *q, *r;
    big_divmod(big_of(a), big_of(b), &q, &r);
    big_free(r);
    return q;
}

void* xprt_bigint_mod(const void* a, const void* b) {
    if (big_of(b)->sign == 0) num_panic("division by zero");
    XpBig *q, *r;
    big_divmod(big_of(a), big_of(b), &q, &r);
    big_free(q);
    return r;
}

void* xprt_bigint_and(const void* a, const void* b) {
    return big_bitwise(big_of(a), big_of(b), 0);
}
void* xprt_bigint_or(const void* a, const void* b) {
    return big_bitwise(big_of(a), big_of(b), 1);
}
void* xprt_bigint_xor(const void* a, const void* b) {
    return big_bitwise(big_of(a), big_of(b), 2);
}

void* xprt_bigint_shl(const void* a, int64_t count) {
    if (count < 0) num_panic("bigint: negative shift count");
    return big_shl(big_of(a), (uint64_t)count);
}

void* xprt_bigint_shr(const void* a, int64_t count) {
    if (count < 0) num_panic("bigint: negative shift count");
    const XpBig* v = big_of(a);
    if (v->sign >= 0) return big_shr_mag(v, (uint64_t)count);
    // Arithmetic shift: floor division by 2^count.
    XpBig* mag = big_shr_mag(v, (uint64_t)count);
    // Any dropped bit makes the floor one lower.
    uint64_t limbs = (uint64_t)count / 32;
    uint32_t rem = (uint32_t)(count % 32);
    int dropped = 0;
    for (uint64_t i = 0; i < limbs && i < v->n; i++) {
        if (v->mag[i]) dropped = 1;
    }
    if (rem && limbs < v->n && (v->mag[limbs] & (((uint32_t)1 << rem) - 1))) {
        dropped = 1;
    }
    if (mag->sign) mag->sign = -1;
    if (dropped) {
        XpBig* one = big_from_u64(1);
        XpBig* r = big_sub(mag, one);
        big_free(mag);
        big_free(one);
        return r;
    }
    return mag;
}

int64_t xprt_bigint_cmp(const void* a, const void* b) {
    return big_cmp(big_of(a), big_of(b));
}

uint64_t xprt_bigint_hash(const void* v) { return big_hash(big_of(v)); }

// ============================================================
// decimal: coeff x 10^-scale, coeff an arbitrary-precision
// integer. Scale is preserved exactly the pencil-and-paper
// way; equality and hashing are by numeric value.
// ============================================================
typedef struct {
    XpBig   coeff;
    int64_t scale;
} XpDec;

static const XpDec dec_zero = {{0, 0, 0, NULL}, 0};

static const XpDec* dec_of(const void* v) {
    return v ? (const XpDec*)v : &dec_zero;
}

// Takes ownership of coeff.
static XpDec* dec_new(XpBig* coeff, int64_t scale) {
    XpDec* d = (XpDec*)num_alloc(sizeof(XpDec));
    d->coeff = *coeff;
    free(coeff);
    d->scale = scale;
    return d;
}

static void dec_free(XpDec* d) {
    if (!d) return;
    free(d->coeff.mag);
    free(d);
}

static XpDec* dec_clone(const XpDec* a) {
    return dec_new(big_clone(&a->coeff), a->scale);
}

// coeff scaled up by 10^k (k >= 0) as a fresh bigint.
static XpBig* dec_coeff_scaled(const XpDec* a, int64_t k) {
    XpBig* c = big_clone(&a->coeff);
    if (k > 0 && c->sign != 0) {
        XpBig* p = big_pow10((uint64_t)k);
        XpBig* r = big_mul(c, p);
        big_free(c);
        big_free(p);
        c = r;
    }
    return c;
}

static XpDec* dec_add(const XpDec* a, const XpDec* b, int subtract) {
    int64_t s = a->scale > b->scale ? a->scale : b->scale;
    XpBig* ca = dec_coeff_scaled(a, s - a->scale);
    XpBig* cb = dec_coeff_scaled(b, s - b->scale);
    XpBig* r = subtract ? big_sub(ca, cb) : big_add(ca, cb);
    big_free(ca);
    big_free(cb);
    return dec_new(r, s);
}

static int dec_cmp(const XpDec* a, const XpDec* b) {
    if (a->coeff.sign != b->coeff.sign) {
        return a->coeff.sign < b->coeff.sign ? -1 : 1;
    }
    if (a->coeff.sign == 0) return 0;
    int64_t s = a->scale > b->scale ? a->scale : b->scale;
    XpBig* ca = dec_coeff_scaled(a, s - a->scale);
    XpBig* cb = dec_coeff_scaled(b, s - b->scale);
    int c = big_cmp(ca, cb);
    big_free(ca);
    big_free(cb);
    return c;
}

// Round to exactly `target` fractional digits, half-even.
static XpDec* dec_rounded_to(const XpDec* a, int64_t target) {
    if (a->scale <= target) {
        return dec_new(dec_coeff_scaled(a, target - a->scale), target);
    }
    int64_t drop = a->scale - target;
    XpBig* p = big_pow10((uint64_t)drop);
    XpBig *q, *r;
    big_divmod(&a->coeff, p, &q, &r);
    // Compare 2*|r| with p: above half rounds away from zero,
    // an exact tie rounds to an even last kept digit.
    XpBig* r_abs = big_clone(r);
    if (r_abs->sign < 0) r_abs->sign = 1;
    XpBig* twice = big_add(r_abs, r_abs);
    int c = big_cmp(twice, p);
    int q_odd = q->n > 0 && (q->mag[0] & 1);
    if (c > 0 || (c == 0 && q_odd)) {
        XpBig* one = big_from_i64(a->coeff.sign < 0 ? -1 : 1);
        XpBig* next = big_add(q, one);
        big_free(q);
        big_free(one);
        q = next;
    }
    big_free(p);
    big_free(r);
    big_free(r_abs);
    big_free(twice);
    return dec_new(q, target);
}

static XpDec* dec_div(const XpDec* a, const XpDec* b) {
    if (b->coeff.sign == 0) num_panic("division by zero");
    if (a->coeff.sign == 0) {
        int64_t s = a->scale - b->scale;
        return dec_new(big_new(0), s > 0 ? s : 0);
    }
    // Preferred scale first; while the division is inexact and
    // fewer than 34 significant digits are in hand, extend one
    // place. At 34 digits an inexact tail rounds half-even
    // (a non-zero division remainder breaks an apparent tie
    // upward, since the true tail is above the half).
    int64_t s = a->scale - b->scale;
    if (s < 0) s = 0;
    for (int guard = 0; guard < 64; guard++) {
        int64_t shift = s + b->scale - a->scale;
        XpBig* num;
        XpBig* den;
        if (shift >= 0) {
            num = dec_coeff_scaled(a, shift);
            den = big_clone(&b->coeff);
        } else {
            num = big_clone(&a->coeff);
            XpDec tmp = {b->coeff, b->scale};
            den = dec_coeff_scaled(&tmp, -shift);
        }
        XpBig *q, *r;
        big_divmod(num, den, &q, &r);
        int exact = r->sign == 0;
        char* q_text = big_to_cstr(q);
        size_t digits = strlen(q_text) - (q_text[0] == '-' ? 1 : 0);
        free(q_text);
        if (exact) {
            big_free(num);
            big_free(den);
            big_free(r);
            return dec_new(q, s);
        }
        if (digits >= 34) {
            // Half-even at the current scale using the remainder.
            XpBig* r_abs = big_clone(r);
            if (r_abs->sign < 0) r_abs->sign = 1;
            XpBig* den_abs = big_clone(den);
            if (den_abs->sign < 0) den_abs->sign = 1;
            XpBig* twice = big_add(r_abs, r_abs);
            int c = big_cmp(twice, den_abs);
            int q_odd = q->n > 0 && (q->mag[0] & 1);
            if (c > 0 || (c == 0 && q_odd)) {
                XpBig* one = big_from_i64(q->sign < 0 ? -1 : 1);
                XpBig* next = big_add(q, one);
                big_free(q);
                big_free(one);
                q = next;
            }
            big_free(num);
            big_free(den);
            big_free(r);
            big_free(r_abs);
            big_free(den_abs);
            big_free(twice);
            if (digits == 34) {
                // Rounding may have produced a 35th digit
                // (999... -> 1000...); that value is exact at
                // this scale, so keep it as is.
                return dec_new(q, s);
            }
            // digits > 34 cannot happen: the loop extends one
            // place at a time from below.
            return dec_new(q, s);
        }
        big_free(num);
        big_free(den);
        big_free(q);
        big_free(r);
        s++;
    }
    num_panic("decimal: division did not converge");
    return NULL;
}

static XpDec* dec_mod(const XpDec* a, const XpDec* b) {
    if (b->coeff.sign == 0) num_panic("division by zero");
    int64_t s = a->scale > b->scale ? a->scale : b->scale;
    XpBig* ca = dec_coeff_scaled(a, s - a->scale);
    XpBig* cb = dec_coeff_scaled(b, s - b->scale);
    XpBig *q, *r;
    big_divmod(ca, cb, &q, &r);
    big_free(ca);
    big_free(cb);
    big_free(q);
    return dec_new(r, s);
}

// Parse [+-]?digits[.digits][(e|E)[+-]?digits] (a leading or
// trailing dot is accepted, as in the generated preambles).
static XpDec* dec_parse(const char* text) {
    const char* p = text;
    int negative = 0;
    if (*p == '+' || *p == '-') {
        negative = *p == '-';
        p++;
    }
    XpBig* coeff = big_new(4);
    coeff->sign = 1;
    int64_t frac_digits = 0;
    int seen_digit = 0;
    int seen_dot = 0;
    for (; *p; p++) {
        if (*p == '.') {
            if (seen_dot) break;
            seen_dot = 1;
            continue;
        }
        if (!isdigit((unsigned char)*p)) break;
        seen_digit = 1;
        big_mul_small_inplace(coeff, 10);
        big_add_small_inplace(coeff, (uint32_t)(*p - '0'));
        if (seen_dot) frac_digits++;
    }
    if (!seen_digit) {
        big_free(coeff);
        num_panic("decimal: invalid decimal text");
    }
    int64_t exp10 = 0;
    if (*p == 'e' || *p == 'E') {
        p++;
        int exp_negative = 0;
        if (*p == '+' || *p == '-') {
            exp_negative = *p == '-';
            p++;
        }
        if (!isdigit((unsigned char)*p)) {
            big_free(coeff);
            num_panic("decimal: invalid decimal text");
        }
        for (; isdigit((unsigned char)*p); p++) {
            exp10 = exp10 * 10 + (*p - '0');
            if (exp10 > 100000) {
                big_free(coeff);
                num_panic("decimal: exponent out of range");
            }
        }
        if (exp_negative) exp10 = -exp10;
    }
    if (*p != '\0') {
        big_free(coeff);
        num_panic("decimal: invalid decimal text");
    }
    int64_t scale = frac_digits - exp10;
    if (scale > 100000 || scale < -100000) {
        big_free(coeff);
        num_panic("decimal: exponent out of range");
    }
    if (coeff->n == 0) {
        coeff->sign = 0;
    } else if (negative) {
        coeff->sign = -1;
    }
    return dec_new(coeff, scale);
}

static char* dec_to_cstr(const XpDec* a) {
    char* digits = big_to_cstr(&a->coeff);
    int negative = digits[0] == '-';
    const char* d = digits + (negative ? 1 : 0);
    size_t len = strlen(d);
    int64_t scale = a->scale;
    char* out;
    if (scale <= 0) {
        size_t zeros = (size_t)(-scale);
        out = (char*)num_alloc((negative ? 1 : 0) + len + zeros + 1);
        char* w = out;
        if (negative) *w++ = '-';
        memcpy(w, d, len);
        w += len;
        memset(w, '0', zeros);
        w += zeros;
        *w = '\0';
    } else if ((int64_t)len > scale) {
        size_t int_part = len - (size_t)scale;
        out = (char*)num_alloc((negative ? 1 : 0) + len + 2);
        char* w = out;
        if (negative) *w++ = '-';
        memcpy(w, d, int_part);
        w += int_part;
        *w++ = '.';
        memcpy(w, d + int_part, (size_t)scale);
        w += scale;
        *w = '\0';
    } else {
        size_t zeros = (size_t)(scale - (int64_t)len);
        out = (char*)num_alloc((negative ? 1 : 0) + 2 + zeros + len + 1);
        char* w = out;
        if (negative) *w++ = '-';
        *w++ = '0';
        *w++ = '.';
        memset(w, '0', zeros);
        w += zeros;
        memcpy(w, d, len);
        w += len;
        *w = '\0';
    }
    free(digits);
    return out;
}

// The double closest to the value, computed exactly as the
// generated preambles compute it: (double)coeff, then scaled
// by powers of ten in steps of at most 22 (exactly
// representable), so the result is bit-identical.
static double dec_to_f64(const XpDec* a) {
    double v = xprt_bigint_to_f64(&a->coeff);
    int64_t s = a->scale;
    while (s > 0) {
        int64_t step = s > 22 ? 22 : s;
        double p = 1.0;
        for (int64_t i = 0; i < step; i++) p *= 10.0;
        v /= p;
        s -= step;
    }
    while (s < 0) {
        int64_t step = -s > 22 ? 22 : -s;
        double p = 1.0;
        for (int64_t i = 0; i < step; i++) p *= 10.0;
        v *= p;
        s += step;
    }
    return v;
}

// Compare x * 2^px with y * 2^py (x, y positive magnitudes).
static int big_cmp_pow2(const XpBig* x, int px, const XpBig* y, int py) {
    if (px == py) return big_cmp_mag(x, y);
    if (px > py) {
        XpBig* xs = big_shl(x, (uint64_t)(px - py));
        int c = big_cmp_mag(xs, y);
        big_free(xs);
        return c;
    }
    XpBig* ys = big_shl(y, (uint64_t)(py - px));
    int c = big_cmp_mag(x, ys);
    big_free(ys);
    return c;
}

// Compare 2a (a > 0 finite) with n * 10^t exactly, where n is
// a positive integer below 2^59. This is the midpoint test
// that decides which of two neighbouring shortest-digit
// candidates is closer to a, with no rounding anywhere.
static int dec_cmp_twice_a(double a, uint64_t n, int t) {
    int e2 = 0;
    double frac = frexp(a, &e2);  // a = frac * 2^e2, frac in [0.5, 1)
    uint64_t m = (uint64_t)ldexp(frac, 53);
    // 2a = m * 2^(e2-52)
    XpBig* left = big_from_u64(m);
    XpBig* right = big_from_u64(n);
    int c;
    if (t >= 0) {
        // n * 10^t = (n * 5^t) * 2^t
        for (int i = 0; i < t; i++) big_mul_small_inplace(right, 5);
        c = big_cmp_pow2(left, e2 - 52, right, t);
    } else {
        // n = (n * 10^-t) * 10^t, so compare m * 10^-t * 2^(e2-52)
        // with n: fold 10^-t into the left magnitude.
        XpBig* p10 = big_pow10((uint64_t)(-t));
        XpBig* scaled = big_mul(left, p10);
        big_free(p10);
        c = big_cmp_pow2(scaled, e2 - 52, right, 0);
        big_free(scaled);
    }
    big_free(left);
    big_free(right);
    return c;
}

// Shortest round-trip decimal digits for a finite non-zero
// double, the same digits std::to_chars (general format)
// produces in the generated preambles: the fewest significant
// digits that parse back to the same double, the closest such
// value, ties to an even last digit. Fills digits (no sign,
// no dot, no trailing zeros) and the scientific exponent X
// (value = d.ddd x 10^X).
static void dec_shortest_digits(double v, char* digits, int* exp_out) {
    double a = fabs(v);
    for (int prec = 1; prec <= 17; prec++) {
        char buf[64];
        snprintf(buf, sizeof(buf), "%.*e", prec - 1, a);
        // buf: d[.ddd]e+-XX
        uint64_t rounded = 0;
        const char* p = buf;
        for (; *p && *p != 'e'; p++) {
            if (*p != '.') rounded = rounded * 10 + (uint64_t)(*p - '0');
        }
        int sci_exp = atoi(p + 1);
        int t = sci_exp - prec + 1;  // candidate value = C * 10^t
        // The correctly rounded digits and their neighbours:
        // the round-trip interval can be asymmetric, so the
        // closest shortest form is not always the rounded one.
        uint64_t best = 0;
        int have_best = 0;
        for (int delta = -1; delta <= 1; delta++) {
            uint64_t cand = (uint64_t)((int64_t)rounded + delta);
            if (cand == 0) continue;
            char text[64];
            snprintf(text, sizeof(text), "%llue%d",
                     (unsigned long long)cand, t);
            if (strtod(text, NULL) != a) continue;
            if (!have_best) {
                best = cand;
                have_best = 1;
                continue;
            }
            // Midpoint between best and cand is
            // (best + cand) * 10^t / 2; compare 2a with
            // (best + cand) * 10^t exactly.
            int c = dec_cmp_twice_a(a, best + cand, t);
            if (c > 0 || (c == 0 && (cand % 10) % 2 == 0 &&
                          (best % 10) % 2 != 0)) {
                best = cand;
            }
        }
        if (have_best) {
            char raw[24];
            snprintf(raw, sizeof(raw), "%llu", (unsigned long long)best);
            size_t len = strlen(raw);
            *exp_out = t + (int)len - 1;
            while (len > 1 && raw[len - 1] == '0') raw[--len] = '\0';
            strcpy(digits, raw);
            return;
        }
    }
    // Unreachable: 17 digits always round-trip.
    strcpy(digits, "0");
    *exp_out = 0;
}

static XpDec* dec_from_f64(double v) {
    if (!isfinite(v)) {
        num_panic("decimal: cannot convert a non-finite float");
    }
    if (v == 0.0) return dec_new(big_new(0), 0);
    char digits[24];
    int sci_exp = 0;
    dec_shortest_digits(v, digits, &sci_exp);
    int64_t prec = (int64_t)strlen(digits);
    int64_t scale = prec - 1 - sci_exp;
    // std::to_chars general format prints whichever of the
    // fixed and scientific spellings is shorter (fixed on a
    // tie), and the scale a decimal takes from a float is
    // the scale of that text. The two spellings parse to the
    // same coefficient and scale except when the fixed form
    // wins with a negative scale: there the text is the
    // exact integer value, trailing zeros and all
    // (decimal(1.373428634809579e18) is ...579008, scale 0,
    // not ...579000 at scale -3).
    int64_t sci_len = prec + (prec > 1 ? 1 : 0) + 4 +
                      (sci_exp >= 100 || sci_exp <= -100 ? 1 : 0);
    int64_t fixed_len = scale <= 0
                            ? sci_exp + 1
                            : (sci_exp >= 0 ? sci_exp + 1 : 1) + 1 + scale;
    if (fixed_len <= sci_len && scale < 0) {
        int e2 = 0;
        double frac = frexp(fabs(v), &e2);
        uint64_t m = (uint64_t)ldexp(frac, 53);
        int e = e2 - 53;  // |v| = m * 2^e exactly
        XpBig* coeff = big_from_u64(m);
        int64_t exact_scale = 0;
        if (e >= 0) {
            XpBig* shifted = big_shl(coeff, (uint64_t)e);
            big_free(coeff);
            coeff = shifted;
        } else {
            // m / 2^-e = (m * 5^-e) x 10^e, then trim the
            // exact expansion's trailing zeros.
            for (int i = 0; i < -e; i++) big_mul_small_inplace(coeff, 5);
            exact_scale = -e;
            while (exact_scale > 0) {
                XpBig* probe = big_clone(coeff);
                if (big_div_small_inplace(probe, 10) != 0) {
                    big_free(probe);
                    break;
                }
                big_free(coeff);
                coeff = probe;
                exact_scale--;
            }
        }
        if (v < 0 && coeff->sign) coeff->sign = -1;
        return dec_new(coeff, exact_scale);
    }
    XpBig* coeff = big_parse(digits);
    if (v < 0) coeff->sign = -1;
    return dec_new(coeff, scale);
}

void* xprt_decimal_from_i64(int64_t v) {
    return dec_new(big_from_i64(v), 0);
}
void* xprt_decimal_from_u64(uint64_t v) {
    return dec_new(big_from_u64(v), 0);
}
void* xprt_decimal_from_f64(double v) { return dec_from_f64(v); }
void* xprt_decimal_from_bigint(const void* v) {
    return dec_new(big_clone(big_of(v)), 0);
}
void* xprt_decimal_parse(const char* text) { return dec_parse(text); }
void* xprt_decimal_copy(const void* v) { return dec_clone(dec_of(v)); }

void xprt_decimal_assign(void* dst, const void* src) {
    XpDec* d = (XpDec*)dst;
    const XpDec* s = dec_of(src);
    if (d == s) return;
    XpBig fresh = *big_clone(&s->coeff);
    free(d->coeff.mag);
    d->coeff = fresh;
    d->scale = s->scale;
}

char* xprt_decimal_to_cstr(const void* v) { return dec_to_cstr(dec_of(v)); }
double xprt_decimal_to_f64(const void* v) { return dec_to_f64(dec_of(v)); }

void* xprt_decimal_to_bigint(const void* v) {
    const XpDec* a = dec_of(v);
    if (a->scale <= 0) return dec_coeff_scaled(a, -a->scale);
    XpBig* p = big_pow10((uint64_t)a->scale);
    XpBig *q, *r;
    big_divmod(&a->coeff, p, &q, &r);
    big_free(p);
    big_free(r);
    return q;
}

int64_t xprt_decimal_scale(const void* v) { return dec_of(v)->scale; }
int64_t xprt_decimal_sign(const void* v) { return dec_of(v)->coeff.sign; }
int64_t xprt_decimal_is_zero(const void* v) {
    return dec_of(v)->coeff.sign == 0;
}

void* xprt_decimal_abs(const void* v) {
    XpDec* r = dec_clone(dec_of(v));
    if (r->coeff.sign < 0) r->coeff.sign = 1;
    return r;
}

void* xprt_decimal_neg(const void* v) {
    XpDec* r = dec_clone(dec_of(v));
    r->coeff.sign = -r->coeff.sign;
    return r;
}

void* xprt_decimal_quantize(const void* v, int64_t scale) {
    if (scale > 100000 || scale < -100000) {
        num_panic("decimal.quantize: scale out of range");
    }
    return dec_rounded_to(dec_of(v), scale);
}

void* xprt_decimal_add(const void* a, const void* b) {
    return dec_add(dec_of(a), dec_of(b), 0);
}
void* xprt_decimal_sub(const void* a, const void* b) {
    return dec_add(dec_of(a), dec_of(b), 1);
}
void* xprt_decimal_mul(const void* a, const void* b) {
    const XpDec* x = dec_of(a);
    const XpDec* y = dec_of(b);
    return dec_new(big_mul(&x->coeff, &y->coeff), x->scale + y->scale);
}
void* xprt_decimal_div(const void* a, const void* b) {
    return dec_div(dec_of(a), dec_of(b));
}
void* xprt_decimal_mod(const void* a, const void* b) {
    return dec_mod(dec_of(a), dec_of(b));
}
int64_t xprt_decimal_cmp(const void* a, const void* b) {
    return dec_cmp(dec_of(a), dec_of(b));
}

uint64_t xprt_decimal_hash(const void* v) {
    // Hash the normalised form (trailing zeros stripped) so
    // 5 and 5.00 hash alike, as their equality requires.
    XpDec* n = dec_clone(dec_of(v));
    while (n->coeff.sign != 0) {
        XpBig* probe = big_clone(&n->coeff);
        uint32_t rem = big_div_small_inplace(probe, 10);
        if (rem != 0) {
            big_free(probe);
            break;
        }
        free(n->coeff.mag);
        n->coeff = *probe;
        free(probe);
        n->scale--;
    }
    uint64_t h = big_hash(&n->coeff) ^
                 (uint64_t)(n->scale + 1000003) * 1099511628211ULL;
    dec_free(n);
    return h;
}

// ============================================================
// SIMD lane vectors: 16 raw bytes, kind selects the lanes.
// kind 0 = f32x4, 1 = f64x2, 2 = i32x4, 3 = i64x2.
// ============================================================
typedef struct {
    uint64_t words[2];
} XpSimd;

static const XpSimd simd_zero = {{0, 0}};

static const XpSimd* simd_of(const void* v) {
    return v ? (const XpSimd*)v : &simd_zero;
}

static int simd_lanes(int64_t kind) { return kind == 0 || kind == 2 ? 4 : 2; }

static XpSimd* simd_new(void) {
    XpSimd* s = (XpSimd*)num_alloc(sizeof(XpSimd));
    s->words[0] = 0;
    s->words[1] = 0;
    return s;
}

// Lane bits in the boundary form: f32 low 32 bits, i32
// sign-extended, f64/i64 the full word.
static uint64_t simd_lane_bits(int64_t kind, const XpSimd* s, int i) {
    if (kind == 1 || kind == 3) return s->words[i];
    uint32_t w = (uint32_t)(s->words[i / 2] >> (32 * (i % 2)));
    if (kind == 2) return (uint64_t)(int64_t)(int32_t)w;
    return w;
}

static void simd_set_lane(int64_t kind, XpSimd* s, int i, uint64_t bits) {
    if (kind == 1 || kind == 3) {
        s->words[i] = bits;
        return;
    }
    uint64_t mask = (uint64_t)0xFFFFFFFFu << (32 * (i % 2));
    s->words[i / 2] = (s->words[i / 2] & ~mask) |
                      ((bits & 0xFFFFFFFFu) << (32 * (i % 2)));
}

static float simd_f32(uint64_t bits) {
    uint32_t w = (uint32_t)bits;
    float f;
    memcpy(&f, &w, sizeof(f));
    return f;
}

static double simd_f64(uint64_t bits) {
    double d;
    memcpy(&d, &bits, sizeof(d));
    return d;
}

static uint64_t simd_bits_f32(float f) {
    uint32_t w;
    memcpy(&w, &f, sizeof(w));
    return w;
}

static uint64_t simd_bits_f64(double d) {
    uint64_t w;
    memcpy(&w, &d, sizeof(w));
    return w;
}

void* xprt_simd_zero(int64_t kind) {
    (void)kind;
    return simd_new();
}

void* xprt_simd_splat(int64_t kind, uint64_t lane_bits) {
    XpSimd* s = simd_new();
    for (int i = 0; i < simd_lanes(kind); i++) {
        simd_set_lane(kind, s, i, lane_bits);
    }
    return s;
}

void* xprt_simd_from_lanes(int64_t kind, uint64_t l0, uint64_t l1,
                           uint64_t l2, uint64_t l3) {
    XpSimd* s = simd_new();
    uint64_t lanes[4] = {l0, l1, l2, l3};
    for (int i = 0; i < simd_lanes(kind); i++) {
        simd_set_lane(kind, s, i, lanes[i]);
    }
    return s;
}

void* xprt_simd_copy(int64_t kind, const void* v) {
    (void)kind;
    XpSimd* s = simd_new();
    *s = *simd_of(v);
    return s;
}

void xprt_simd_assign(int64_t kind, void* dst, const void* src) {
    (void)kind;
    *(XpSimd*)dst = *simd_of(src);
}

char* xprt_simd_to_cstr(int64_t kind, const void* v) {
    const XpSimd* s = simd_of(v);
    int lanes = simd_lanes(kind);
    char* out = (char*)num_alloc(64 * (size_t)lanes + 4);
    char* w = out;
    *w++ = '[';
    for (int i = 0; i < lanes; i++) {
        if (i) w += sprintf(w, ", ");
        uint64_t bits = simd_lane_bits(kind, s, i);
        if (kind == 0) {
            w += sprintf(w, "%g", (double)simd_f32(bits));
        } else if (kind == 1) {
            w += sprintf(w, "%g", simd_f64(bits));
        } else if (kind == 2) {
            w += sprintf(w, "%d", (int)(int32_t)bits);
        } else {
            w += sprintf(w, "%lld", (long long)(int64_t)bits);
        }
    }
    *w++ = ']';
    *w = '\0';
    return out;
}

uint64_t xprt_simd_lane(int64_t kind, const void* v, int64_t index) {
    if (index < 0 || index >= simd_lanes(kind)) {
        num_panic("simd.lane: index out of range");
    }
    return simd_lane_bits(kind, simd_of(v), (int)index);
}

void* xprt_simd_with_lane(int64_t kind, const void* v, int64_t index,
                          uint64_t lane_bits) {
    if (index < 0 || index >= simd_lanes(kind)) {
        num_panic("simd.with_lane: index out of range");
    }
    XpSimd* s = simd_new();
    *s = *simd_of(v);
    simd_set_lane(kind, s, (int)index, lane_bits);
    return s;
}

// op: 0 add, 1 sub, 2 mul, 3 div, 4 mod, 5 lane_min, 6 lane_max
static void* simd_binary(int64_t kind, const void* av, const void* bv,
                         int op) {
    const XpSimd* a = simd_of(av);
    const XpSimd* b = simd_of(bv);
    int lanes = simd_lanes(kind);
    // Integer division by zero panics before any lane is
    // computed, as in the generated preambles.
    if ((kind == 2 || kind == 3) && (op == 3 || op == 4)) {
        for (int i = 0; i < lanes; i++) {
            if ((int64_t)simd_lane_bits(kind, b, i) == 0) {
                num_panic("division by zero");
            }
        }
    }
    XpSimd* r = simd_new();
    for (int i = 0; i < lanes; i++) {
        uint64_t x = simd_lane_bits(kind, a, i);
        uint64_t y = simd_lane_bits(kind, b, i);
        uint64_t out = 0;
        if (kind == 0) {
            float fx = simd_f32(x), fy = simd_f32(y), fr = 0;
            switch (op) {
                case 0: fr = fx + fy; break;
                case 1: fr = fx - fy; break;
                case 2: fr = fx * fy; break;
                case 3: fr = fx / fy; break;
                case 4: fr = (float)fmod((double)fx, (double)fy); break;
                case 5: fr = fx < fy ? fx : fy; break;
                default: fr = fx > fy ? fx : fy; break;
            }
            out = simd_bits_f32(fr);
        } else if (kind == 1) {
            double fx = simd_f64(x), fy = simd_f64(y), fr = 0;
            switch (op) {
                case 0: fr = fx + fy; break;
                case 1: fr = fx - fy; break;
                case 2: fr = fx * fy; break;
                case 3: fr = fx / fy; break;
                case 4: fr = fmod(fx, fy); break;
                case 5: fr = fx < fy ? fx : fy; break;
                default: fr = fx > fy ? fx : fy; break;
            }
            out = simd_bits_f64(fr);
        } else if (kind == 2) {
            int32_t ix = (int32_t)x, iy = (int32_t)y;
            uint32_t ur = 0;
            switch (op) {
                case 0: ur = (uint32_t)ix + (uint32_t)iy; break;
                case 1: ur = (uint32_t)ix - (uint32_t)iy; break;
                case 2: ur = (uint32_t)ix * (uint32_t)iy; break;
                // INT32_MIN / -1 wraps, like scalar int
                // division in the native backends.
                case 3:
                    ur = (ix == INT32_MIN && iy == -1)
                             ? (uint32_t)ix
                             : (uint32_t)(ix / iy);
                    break;
                case 4:
                    ur = (ix == INT32_MIN && iy == -1)
                             ? 0
                             : (uint32_t)(ix % iy);
                    break;
                case 5: ur = (uint32_t)(ix < iy ? ix : iy); break;
                default: ur = (uint32_t)(ix > iy ? ix : iy); break;
            }
            out = (uint64_t)(int64_t)(int32_t)ur;
        } else {
            int64_t ix = (int64_t)x, iy = (int64_t)y;
            uint64_t ur = 0;
            switch (op) {
                case 0: ur = x + y; break;
                case 1: ur = x - y; break;
                case 2: ur = x * y; break;
                case 3:
                    ur = (ix == INT64_MIN && iy == -1)
                             ? x
                             : (uint64_t)(ix / iy);
                    break;
                case 4:
                    ur = (ix == INT64_MIN && iy == -1)
                             ? 0
                             : (uint64_t)(ix % iy);
                    break;
                case 5: ur = (uint64_t)(ix < iy ? ix : iy); break;
                default: ur = (uint64_t)(ix > iy ? ix : iy); break;
            }
            out = ur;
        }
        simd_set_lane(kind, r, i, out);
    }
    return r;
}

void* xprt_simd_add(int64_t kind, const void* a, const void* b) {
    return simd_binary(kind, a, b, 0);
}
void* xprt_simd_sub(int64_t kind, const void* a, const void* b) {
    return simd_binary(kind, a, b, 1);
}
void* xprt_simd_mul(int64_t kind, const void* a, const void* b) {
    return simd_binary(kind, a, b, 2);
}
void* xprt_simd_div(int64_t kind, const void* a, const void* b) {
    return simd_binary(kind, a, b, 3);
}
void* xprt_simd_mod(int64_t kind, const void* a, const void* b) {
    return simd_binary(kind, a, b, 4);
}
void* xprt_simd_lane_min(int64_t kind, const void* a, const void* b) {
    return simd_binary(kind, a, b, 5);
}
void* xprt_simd_lane_max(int64_t kind, const void* a, const void* b) {
    return simd_binary(kind, a, b, 6);
}

void* xprt_simd_neg(int64_t kind, const void* v) {
    const XpSimd* s = simd_of(v);
    XpSimd* r = simd_new();
    for (int i = 0; i < simd_lanes(kind); i++) {
        uint64_t x = simd_lane_bits(kind, s, i);
        uint64_t out;
        if (kind == 0) {
            out = simd_bits_f32(-simd_f32(x));
        } else if (kind == 1) {
            out = simd_bits_f64(-simd_f64(x));
        } else if (kind == 2) {
            out = (uint64_t)(int64_t)(int32_t)(0u - (uint32_t)x);
        } else {
            out = 0 - x;
        }
        simd_set_lane(kind, r, i, out);
    }
    return r;
}

void* xprt_simd_abs(int64_t kind, const void* v) {
    const XpSimd* s = simd_of(v);
    XpSimd* r = simd_new();
    for (int i = 0; i < simd_lanes(kind); i++) {
        uint64_t x = simd_lane_bits(kind, s, i);
        uint64_t out;
        if (kind == 0) {
            float f = simd_f32(x);
            out = simd_bits_f32(f < 0 ? -f : f);
        } else if (kind == 1) {
            double d = simd_f64(x);
            out = simd_bits_f64(d < 0 ? -d : d);
        } else if (kind == 2) {
            int32_t ix = (int32_t)x;
            out = (uint64_t)(int64_t)(int32_t)(ix < 0 ? 0u - (uint32_t)ix
                                                      : (uint32_t)ix);
        } else {
            int64_t ix = (int64_t)x;
            out = ix < 0 ? 0 - x : x;
        }
        simd_set_lane(kind, r, i, out);
    }
    return r;
}

uint64_t xprt_simd_sum(int64_t kind, const void* v) {
    const XpSimd* s = simd_of(v);
    if (kind == 0) {
        float acc = 0;
        for (int i = 0; i < 4; i++) acc = acc + simd_f32(simd_lane_bits(kind, s, i));
        return simd_bits_f32(acc);
    }
    if (kind == 1) {
        double acc = 0;
        for (int i = 0; i < 2; i++) acc = acc + simd_f64(simd_lane_bits(kind, s, i));
        return simd_bits_f64(acc);
    }
    if (kind == 2) {
        uint32_t acc = 0;
        for (int i = 0; i < 4; i++) acc += (uint32_t)simd_lane_bits(kind, s, i);
        return (uint64_t)(int64_t)(int32_t)acc;
    }
    uint64_t acc = 0;
    for (int i = 0; i < 2; i++) acc += simd_lane_bits(kind, s, i);
    return acc;
}

uint64_t xprt_simd_dot(int64_t kind, const void* av, const void* bv) {
    const XpSimd* a = simd_of(av);
    const XpSimd* b = simd_of(bv);
    if (kind == 0) {
        float acc = 0;
        for (int i = 0; i < 4; i++) {
            acc = acc + simd_f32(simd_lane_bits(kind, a, i)) *
                            simd_f32(simd_lane_bits(kind, b, i));
        }
        return simd_bits_f32(acc);
    }
    if (kind == 1) {
        double acc = 0;
        for (int i = 0; i < 2; i++) {
            acc = acc + simd_f64(simd_lane_bits(kind, a, i)) *
                            simd_f64(simd_lane_bits(kind, b, i));
        }
        return simd_bits_f64(acc);
    }
    if (kind == 2) {
        uint32_t acc = 0;
        for (int i = 0; i < 4; i++) {
            acc += (uint32_t)simd_lane_bits(kind, a, i) *
                   (uint32_t)simd_lane_bits(kind, b, i);
        }
        return (uint64_t)(int64_t)(int32_t)acc;
    }
    uint64_t acc = 0;
    for (int i = 0; i < 2; i++) {
        acc += simd_lane_bits(kind, a, i) * simd_lane_bits(kind, b, i);
    }
    return acc;
}

static int simd_lane_eq(int64_t kind, uint64_t x, uint64_t y) {
    if (kind == 0) return simd_f32(x) == simd_f32(y);
    if (kind == 1) return simd_f64(x) == simd_f64(y);
    return x == y;
}

int64_t xprt_simd_eq(int64_t kind, const void* av, const void* bv) {
    const XpSimd* a = simd_of(av);
    const XpSimd* b = simd_of(bv);
    for (int i = 0; i < simd_lanes(kind); i++) {
        if (!simd_lane_eq(kind, simd_lane_bits(kind, a, i),
                          simd_lane_bits(kind, b, i))) {
            return 0;
        }
    }
    return 1;
}

int64_t xprt_simd_lt(int64_t kind, const void* av, const void* bv) {
    const XpSimd* a = simd_of(av);
    const XpSimd* b = simd_of(bv);
    for (int i = 0; i < simd_lanes(kind); i++) {
        uint64_t x = simd_lane_bits(kind, a, i);
        uint64_t y = simd_lane_bits(kind, b, i);
        int less, greater;
        if (kind == 0) {
            float fx = simd_f32(x), fy = simd_f32(y);
            less = fx < fy;
            greater = fx > fy;
        } else if (kind == 1) {
            double fx = simd_f64(x), fy = simd_f64(y);
            less = fx < fy;
            greater = fx > fy;
        } else {
            less = (int64_t)x < (int64_t)y;
            greater = (int64_t)x > (int64_t)y;
        }
        if (less) return 1;
        if (greater) return 0;
        // Equal or unordered (NaN) lanes do not decide; the
        // next lane does, as in the generated preambles.
    }
    return 0;
}

uint64_t xprt_simd_hash(int64_t kind, const void* v) {
    const XpSimd* s = simd_of(v);
    uint64_t h = 1469598103934665603ULL;
    for (int i = 0; i < simd_lanes(kind); i++) {
        uint64_t bits = simd_lane_bits(kind, s, i);
        if (kind == 0) {
            float f = simd_f32(bits);
            if (f == 0) bits = 0;
            bits &= 0xFFFFFFFFu;
        } else if (kind == 1) {
            if (simd_f64(bits) == 0) bits = 0;
        }
        const unsigned char* bytes = (const unsigned char*)&bits;
        size_t width = (kind == 0 || kind == 2) ? 4 : 8;
        for (size_t j = 0; j < width; j++) {
            h ^= bytes[j];
            h *= 1099511628211ULL;
        }
    }
    return h;
}
