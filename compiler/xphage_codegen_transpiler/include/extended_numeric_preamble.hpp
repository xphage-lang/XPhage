#pragma once
// xphage_codegen_transpiler internal: generated-code preamble for the
// extended numeric types (`decimal`, `bigint`, and the 128-bit SIMD
// lane types `f32x4` / `f64x2` / `i32x4` / `i64x2`).
//
// Design (see docs/NUMERIC_TYPES.md for the language rules and the
// research notes behind them):
//  * `bigint` is an arbitrary-precision signed integer (sign +
//    little-endian base-2^32 magnitude). Division truncates toward
//    zero and the remainder takes the dividend's sign, matching
//    C/Java. Bitwise operators use infinite two's-complement
//    semantics (Python/Java), shifts take an `int` count.
//  * `decimal` is an exact base-10 value: an arbitrary-precision
//    integer coefficient times 10^-scale (the Java BigDecimal /
//    .NET decimal model, without a fixed coefficient width).
//    Addition/subtraction/multiplication are exact and preserve
//    scale the pencil-and-paper way (1.20 + 1.1 == 2.30,
//    1.5 * 2.00 == 3.000); division rounds half-even to at most
//    34 significant digits (the IEEE 754 decimal128 precision).
//    Equality and hashing are by numeric value, not scale.
//  * The SIMD types are portable 128-bit lane vectors. On
//    GCC/Clang they wrap a GNU vector type, so lane arithmetic is
//    a single SSE/NEON/WASM SIMD instruction even at -O0; other
//    compilers get an aligned lane array with the same semantics.
//    Comparisons: == is all-lanes-equal, != is any-lane-different,
//    ordering is lexicographic by lane.
namespace xphage::codegen_transpiler {

static const char* xp_extended_numeric_preamble() {
    return R"XP_NUMERIC(
// -- extended numeric types: bigint / decimal / SIMD lanes ----------
#include <cstdint>
#include <cstring>
#include <string>
#include <vector>
#include <algorithm>
#include <ostream>
#include <sstream>
#include <iomanip>
#include <limits>
#include <type_traits>
#include <utility>
#include <cstdio>
#include <cstdlib>
#include <climits>

class _xp_bigint {
    int sign_ = 0;                       // -1, 0, +1
    std::vector<uint32_t> mag_;          // little-endian base 2^32, no leading zeros
    void norm() {
        while (!mag_.empty() && mag_.back() == 0) mag_.pop_back();
        if (mag_.empty()) sign_ = 0;
    }
    static int cmp_mag(const std::vector<uint32_t>& a, const std::vector<uint32_t>& b) {
        if (a.size() != b.size()) return a.size() < b.size() ? -1 : 1;
        for (size_t i = a.size(); i-- > 0;)
            if (a[i] != b[i]) return a[i] < b[i] ? -1 : 1;
        return 0;
    }
    static std::vector<uint32_t> add_mag(const std::vector<uint32_t>& a,
                                         const std::vector<uint32_t>& b) {
        std::vector<uint32_t> r;
        uint64_t carry = 0;
        for (size_t i = 0; i < std::max(a.size(), b.size()) || carry; i++) {
            uint64_t cur = carry + (i < a.size() ? a[i] : 0) + (i < b.size() ? b[i] : 0);
            r.push_back((uint32_t)cur);
            carry = cur >> 32;
        }
        while (!r.empty() && r.back() == 0) r.pop_back();
        return r;
    }
    // requires a >= b
    static std::vector<uint32_t> sub_mag(const std::vector<uint32_t>& a,
                                         const std::vector<uint32_t>& b) {
        std::vector<uint32_t> r;
        int64_t borrow = 0;
        for (size_t i = 0; i < a.size(); i++) {
            int64_t cur = (int64_t)a[i] - borrow - (i < b.size() ? (int64_t)b[i] : 0);
            if (cur < 0) { cur += (int64_t)1 << 32; borrow = 1; } else borrow = 0;
            r.push_back((uint32_t)cur);
        }
        while (!r.empty() && r.back() == 0) r.pop_back();
        return r;
    }
    static std::vector<uint32_t> mul_mag(const std::vector<uint32_t>& a,
                                         const std::vector<uint32_t>& b) {
        if (a.empty() || b.empty()) return {};
        std::vector<uint32_t> r(a.size() + b.size(), 0);
        for (size_t i = 0; i < a.size(); i++) {
            uint64_t carry = 0;
            for (size_t j = 0; j < b.size() || carry; j++) {
                uint64_t cur = r[i + j] + carry +
                               (j < b.size() ? (uint64_t)a[i] * b[j] : 0);
                r[i + j] = (uint32_t)cur;
                carry = cur >> 32;
            }
        }
        while (!r.empty() && r.back() == 0) r.pop_back();
        return r;
    }
    // magnitude divmod by a single limb; returns remainder
    static uint32_t divmod_small(std::vector<uint32_t>& a, uint32_t d) {
        uint64_t rem = 0;
        for (size_t i = a.size(); i-- > 0;) {
            uint64_t cur = (rem << 32) | a[i];
            a[i] = (uint32_t)(cur / d);
            rem = cur % d;
        }
        while (!a.empty() && a.back() == 0) a.pop_back();
        return (uint32_t)rem;
    }
    void mul_small(uint32_t m) {
        if (sign_ == 0 || m == 1) return;
        if (m == 0) { sign_ = 0; mag_.clear(); return; }
        uint64_t carry = 0;
        for (auto& limb : mag_) {
            uint64_t cur = (uint64_t)limb * m + carry;
            limb = (uint32_t)cur;
            carry = cur >> 32;
        }
        while (carry) { mag_.push_back((uint32_t)carry); carry >>= 32; }
    }
    void add_small(uint32_t v) {
        uint64_t carry = v;
        for (size_t i = 0; carry; i++) {
            if (i == mag_.size()) mag_.push_back(0);
            uint64_t cur = (uint64_t)mag_[i] + carry;
            mag_[i] = (uint32_t)cur;
            carry = cur >> 32;
        }
        if (sign_ == 0 && !mag_.empty()) sign_ = 1;
        norm();
    }
    // magnitude shift left by k bits (k >= 0)
    static std::vector<uint32_t> shl_mag(const std::vector<uint32_t>& a, long long k) {
        if (a.empty()) return {};
        size_t limbs = (size_t)(k / 32);
        int bits = (int)(k % 32);
        std::vector<uint32_t> r(limbs, 0);
        uint32_t carry = 0;
        for (uint32_t limb : a) {
            r.push_back(bits ? (uint32_t)((limb << bits) | carry) : limb);
            carry = bits ? (uint32_t)(limb >> (32 - bits)) : 0;
        }
        if (carry) r.push_back(carry);
        while (!r.empty() && r.back() == 0) r.pop_back();
        return r;
    }
    static std::vector<uint32_t> shr_mag(const std::vector<uint32_t>& a, long long k) {
        size_t limbs = (size_t)(k / 32);
        int bits = (int)(k % 32);
        if (limbs >= a.size()) return {};
        std::vector<uint32_t> r;
        for (size_t i = limbs; i < a.size(); i++) {
            uint32_t lo = bits ? (uint32_t)(a[i] >> bits) : a[i];
            uint32_t hi = (bits && i + 1 < a.size())
                              ? (uint32_t)(a[i + 1] << (32 - bits)) : 0;
            r.push_back(lo | hi);
        }
        while (!r.empty() && r.back() == 0) r.pop_back();
        return r;
    }
    // two's-complement view with n limbs (sign-extended), for bitwise ops
    std::vector<uint32_t> to_twos(size_t n) const {
        std::vector<uint32_t> r(n, sign_ < 0 ? 0xFFFFFFFFu : 0u);
        if (sign_ >= 0) {
            for (size_t i = 0; i < std::min(n, mag_.size()); i++) r[i] = mag_[i];
        } else {
            // -mag == ~mag + 1
            uint64_t carry = 1;
            for (size_t i = 0; i < n; i++) {
                uint64_t cur = (uint64_t)(uint32_t)~(i < mag_.size() ? mag_[i] : 0) + carry;
                r[i] = (uint32_t)cur;
                carry = cur >> 32;
            }
        }
        return r;
    }
    static _xp_bigint from_twos(const std::vector<uint32_t>& t) {
        _xp_bigint r;
        if (t.empty()) return r;
        bool neg = (t.back() & 0x80000000u) != 0;
        if (!neg) {
            r.mag_ = t;
            r.sign_ = 1;
        } else {
            uint64_t carry = 1;
            r.mag_.resize(t.size());
            for (size_t i = 0; i < t.size(); i++) {
                uint64_t cur = (uint64_t)(uint32_t)~t[i] + carry;
                r.mag_[i] = (uint32_t)cur;
                carry = cur >> 32;
            }
            r.sign_ = -1;
        }
        r.norm();
        return r;
    }
    _xp_bigint bitwise(const _xp_bigint& o, char op) const {
        size_t n = std::max(mag_.size(), o.mag_.size()) + 1;
        auto a = to_twos(n), b = o.to_twos(n);
        for (size_t i = 0; i < n; i++)
            a[i] = op == '&' ? (a[i] & b[i]) : op == '|' ? (a[i] | b[i]) : (a[i] ^ b[i]);
        return from_twos(a);
    }
    friend class _xp_decimal;
public:
    _xp_bigint() = default;
    _xp_bigint(long long v) {
        if (v == 0) return;
        sign_ = v < 0 ? -1 : 1;
        uint64_t u = v < 0 ? (uint64_t)(-(v + 1)) + 1 : (uint64_t)v;
        while (u) { mag_.push_back((uint32_t)u); u >>= 32; }
    }
    _xp_bigint(unsigned long long v) {
        if (v == 0) return;
        sign_ = 1;
        while (v) { mag_.push_back((uint32_t)v); v >>= 32; }
    }
    _xp_bigint(int v) : _xp_bigint((long long)v) {}
    explicit _xp_bigint(const std::string& s) { *this = parse(s); }
    static _xp_bigint parse(const std::string& s) {
        size_t i = 0;
        bool neg = false;
        if (i < s.size() && (s[i] == '+' || s[i] == '-')) { neg = s[i] == '-'; i++; }
        if (i >= s.size()) panic("bigint: invalid integer text");
        _xp_bigint r;
        for (; i < s.size(); i++) {
            if (s[i] < '0' || s[i] > '9') panic("bigint: invalid integer text");
            r.mul_small(10);
            r.add_small((uint32_t)(s[i] - '0'));
        }
        if (neg && r.sign_ != 0) r.sign_ = -1;
        return r;
    }
    std::string to_str() const {
        if (sign_ == 0) return "0";
        std::vector<uint32_t> m = mag_;
        std::string out;
        while (!m.empty()) {
            uint32_t chunk = divmod_small(m, 1000000000u);
            char buf[16];
            if (m.empty()) std::snprintf(buf, sizeof buf, "%u", chunk);
            else std::snprintf(buf, sizeof buf, "%09u", chunk);
            out = std::string(buf) + out;
        }
        return sign_ < 0 ? "-" + out : out;
    }
    operator std::string() const { return to_str(); }
    // saturating conversion (cast(bigint, int))
    operator long long() const {
        if (sign_ == 0) return 0;
        if (mag_.size() > 2) return sign_ < 0 ? LLONG_MIN : LLONG_MAX;
        uint64_t u = mag_[0] | (mag_.size() > 1 ? ((uint64_t)mag_[1] << 32) : 0);
        if (sign_ > 0) return u > (uint64_t)LLONG_MAX ? LLONG_MAX : (long long)u;
        return u >= (uint64_t)LLONG_MAX + 1 ? LLONG_MIN : -(long long)u;
    }
    operator double() const {
        double r = 0;
        for (size_t i = mag_.size(); i-- > 0;) r = r * 4294967296.0 + (double)mag_[i];
        return sign_ < 0 ? -r : r;
    }
    long long sign() const { return sign_; }
    bool is_zero() const { return sign_ == 0; }
    _xp_bigint abs() const { _xp_bigint r = *this; if (r.sign_ < 0) r.sign_ = 1; return r; }
    long long bit_len() const {
        if (sign_ == 0) return 0;
        long long bits = (long long)(mag_.size() - 1) * 32;
        uint32_t top = mag_.back();
        while (top) { bits++; top >>= 1; }
        return bits;
    }
    _xp_bigint pow(long long exp) const {
        if (exp < 0) panic("bigint.pow: negative exponent");
        _xp_bigint result(1LL), base = *this;
        while (exp > 0) {
            if (exp & 1) result = result * base;
            exp >>= 1;
            if (exp) base = base * base;
        }
        return result;
    }
    _xp_bigint gcd(const _xp_bigint& o) const {
        _xp_bigint a = abs(), b = o.abs();
        while (!b.is_zero()) { _xp_bigint r = a % b; a = b; b = r; }
        return a;
    }
    int cmp(const _xp_bigint& o) const {
        if (sign_ != o.sign_) return sign_ < o.sign_ ? -1 : 1;
        if (sign_ == 0) return 0;
        int c = cmp_mag(mag_, o.mag_);
        return sign_ < 0 ? -c : c;
    }
    _xp_bigint operator-() const { _xp_bigint r = *this; r.sign_ = -r.sign_; return r; }
    _xp_bigint operator+() const { return *this; }
    _xp_bigint operator~() const { return -*this - _xp_bigint(1LL); }
    _xp_bigint operator+(const _xp_bigint& o) const {
        if (sign_ == 0) return o;
        if (o.sign_ == 0) return *this;
        _xp_bigint r;
        if (sign_ == o.sign_) { r.mag_ = add_mag(mag_, o.mag_); r.sign_ = sign_; }
        else {
            int c = cmp_mag(mag_, o.mag_);
            if (c == 0) return _xp_bigint();
            if (c > 0) { r.mag_ = sub_mag(mag_, o.mag_); r.sign_ = sign_; }
            else { r.mag_ = sub_mag(o.mag_, mag_); r.sign_ = o.sign_; }
        }
        r.norm();
        return r;
    }
    _xp_bigint operator-(const _xp_bigint& o) const { return *this + (-o); }
    _xp_bigint operator*(const _xp_bigint& o) const {
        _xp_bigint r;
        r.mag_ = mul_mag(mag_, o.mag_);
        r.sign_ = sign_ * o.sign_;
        r.norm();
        return r;
    }
    // truncating divmod; divisor must be nonzero (callers panic first)
    static void divmod(const _xp_bigint& a, const _xp_bigint& b,
                       _xp_bigint& q, _xp_bigint& r) {
        q = _xp_bigint(); r = _xp_bigint();
        if (cmp_mag(a.mag_, b.mag_) < 0) { r = a; return; }
        // binary long division on magnitudes
        std::vector<uint32_t> rem = a.mag_;
        std::vector<uint32_t> quo(a.mag_.size(), 0);
        long long shift = 0;
        {
            auto top_bits = [](const std::vector<uint32_t>& m) {
                long long bits = (long long)(m.size() - 1) * 32;
                uint32_t top = m.back();
                while (top) { bits++; top >>= 1; }
                return bits;
            };
            shift = top_bits(a.mag_) - top_bits(b.mag_);
        }
        for (long long k = shift; k >= 0; k--) {
            auto cand = shl_mag(b.mag_, k);
            if (cmp_mag(rem, cand) >= 0) {
                rem = sub_mag(rem, cand);
                quo[(size_t)(k / 32)] |= (uint32_t)1 << (k % 32);
            }
        }
        q.mag_ = quo; q.sign_ = a.sign_ * b.sign_; q.norm();
        r.mag_ = rem; r.sign_ = a.sign_; r.norm();
    }
    _xp_bigint operator/(const _xp_bigint& o) const {
        if (o.sign_ == 0) panic("division by zero");
        _xp_bigint q, r; divmod(*this, o, q, r); return q;
    }
    _xp_bigint operator%(const _xp_bigint& o) const {
        if (o.sign_ == 0) panic("division by zero");
        _xp_bigint q, r; divmod(*this, o, q, r); return r;
    }
    _xp_bigint operator&(const _xp_bigint& o) const { return bitwise(o, '&'); }
    _xp_bigint operator|(const _xp_bigint& o) const { return bitwise(o, '|'); }
    _xp_bigint operator^(const _xp_bigint& o) const { return bitwise(o, '^'); }
    _xp_bigint operator<<(long long k) const {
        if (k < 0) panic("bigint: negative shift count");
        _xp_bigint r; r.mag_ = shl_mag(mag_, k); r.sign_ = sign_; r.norm(); return r;
    }
    _xp_bigint operator>>(long long k) const {
        if (k < 0) panic("bigint: negative shift count");
        if (sign_ >= 0) {
            _xp_bigint r; r.mag_ = shr_mag(mag_, k); r.sign_ = sign_; r.norm(); return r;
        }
        // arithmetic shift: floor division by 2^k
        _xp_bigint mag; mag.mag_ = shr_mag(mag_, k); mag.sign_ = 1; mag.norm();
        bool dropped = false;
        size_t full = (size_t)(k / 32);
        for (size_t i = 0; i < std::min(full, mag_.size()); i++)
            if (mag_[i]) dropped = true;
        int bits = (int)(k % 32);
        if (bits && full < mag_.size() && (mag_[full] & (((uint32_t)1 << bits) - 1)))
            dropped = true;
        _xp_bigint r = -mag;
        if (dropped) r = r - _xp_bigint(1LL);
        return r;
    }
    _xp_bigint& operator+=(const _xp_bigint& o) { return *this = *this + o; }
    _xp_bigint& operator-=(const _xp_bigint& o) { return *this = *this - o; }
    _xp_bigint& operator*=(const _xp_bigint& o) { return *this = *this * o; }
    _xp_bigint& operator/=(const _xp_bigint& o) { return *this = *this / o; }
    _xp_bigint& operator%=(const _xp_bigint& o) { return *this = *this % o; }
    _xp_bigint& operator&=(const _xp_bigint& o) { return *this = *this & o; }
    _xp_bigint& operator|=(const _xp_bigint& o) { return *this = *this | o; }
    _xp_bigint& operator^=(const _xp_bigint& o) { return *this = *this ^ o; }
    _xp_bigint& operator<<=(long long k) { return *this = *this << k; }
    _xp_bigint& operator>>=(long long k) { return *this = *this >> k; }
    bool operator==(const _xp_bigint& o) const { return cmp(o) == 0; }
    bool operator!=(const _xp_bigint& o) const { return cmp(o) != 0; }
    bool operator<(const _xp_bigint& o) const { return cmp(o) < 0; }
    bool operator>(const _xp_bigint& o) const { return cmp(o) > 0; }
    bool operator<=(const _xp_bigint& o) const { return cmp(o) <= 0; }
    bool operator>=(const _xp_bigint& o) const { return cmp(o) >= 0; }
    uint64_t hash_value() const {
        uint64_t h = 1469598103934665603ULL ^ (uint64_t)(sign_ + 1);
        for (uint32_t limb : mag_) { h ^= limb; h *= 1099511628211ULL; }
        return h;
    }
};
inline uint64_t _xp_hash_value(const _xp_bigint& v) { return v.hash_value(); }
inline std::ostream& operator<<(std::ostream& os, const _xp_bigint& v) {
    return os << v.to_str();
}

class _xp_decimal {
    _xp_bigint coeff_;   // value = coeff_ * 10^-scale_
    int scale_ = 0;
    _xp_decimal(_xp_bigint c, int s) : coeff_(std::move(c)), scale_(s) {}
    static _xp_bigint pow10(int n) {
        _xp_bigint r(1LL);
        while (n >= 9) { r.mul_small(1000000000u); n -= 9; }
        uint32_t m = 1;
        while (n-- > 0) m *= 10;
        r.mul_small(m);
        return r;
    }
    static int digits_of(const _xp_bigint& v) {
        if (v.is_zero()) return 1;
        return (int)v.abs().to_str().size();
    }
    // this value re-expressed at scale s (s >= scale_): exact
    _xp_bigint coeff_at(int s) const {
        if (s == scale_) return coeff_;
        return coeff_ * pow10(s - scale_);
    }
    // round half-even to scale s (any s); exact when s >= scale_
    _xp_decimal rounded_to(int s) const {
        if (s >= scale_) return _xp_decimal(coeff_at(s), s);
        _xp_bigint div = pow10(scale_ - s);
        _xp_bigint q, r;
        _xp_bigint::divmod(coeff_, div, q, r);
        _xp_bigint twice = r.abs() * _xp_bigint(2LL);
        int c = twice.cmp(div);
        bool up = c > 0 || (c == 0 && !q.is_zero() &&
                            (q.abs().mag_.empty() || (q.abs().mag_[0] & 1u)));
        if (up) q = q + _xp_bigint(coeff_.sign_ < 0 ? -1LL : 1LL);
        return _xp_decimal(q, s);
    }
    _xp_decimal normalized() const {
        _xp_decimal r = *this;
        while (r.scale_ > 0 && !r.coeff_.is_zero()) {
            _xp_bigint q, rem;
            _xp_bigint::divmod(r.coeff_, _xp_bigint(10LL), q, rem);
            if (!rem.is_zero()) break;
            r.coeff_ = q;
            r.scale_--;
        }
        if (r.coeff_.is_zero()) r.scale_ = 0;
        return r;
    }
public:
    _xp_decimal() = default;
    _xp_decimal(long long v) : coeff_(v), scale_(0) {}
    _xp_decimal(unsigned long long v) : coeff_(v), scale_(0) {}
    _xp_decimal(int v) : coeff_((long long)v), scale_(0) {}
    _xp_decimal(const _xp_bigint& v) : coeff_(v), scale_(0) {}
    // float -> decimal through the round-trip decimal text (the
    // Java BigDecimal.valueOf model), not the exact binary value
    _xp_decimal(double v) {
        if (v != v || v == std::numeric_limits<double>::infinity() ||
            v == -std::numeric_limits<double>::infinity())
            panic("decimal: cannot convert a non-finite float");
        // Shortest round-trip text via %g precision search.
        // std::to_chars(double) would do this directly, but it
        // is missing from older standard libraries this
        // preamble must compile against (DragonFly's base
        // libstdc++ 8 has only the integer overload, and this
        // preamble is emitted into every program).
        char buf[64];
        for (int prec = 1; prec <= 17; prec++) {
            std::snprintf(buf, sizeof buf, "%.*g", prec, v);
            if (std::strtod(buf, nullptr) == v) break;
        }
        *this = parse(std::string(buf));
    }
    explicit _xp_decimal(const std::string& s) { *this = parse(s); }
    static _xp_decimal parse(const std::string& s) {
        size_t i = 0;
        bool neg = false;
        if (i < s.size() && (s[i] == '+' || s[i] == '-')) { neg = s[i] == '-'; i++; }
        std::string digits;
        int scale = 0;
        bool any = false, dot = false;
        for (; i < s.size(); i++) {
            char c = s[i];
            if (c == '.') {
                if (dot) panic("decimal: invalid decimal text");
                dot = true;
                continue;
            }
            if (c == 'e' || c == 'E') break;
            if (c < '0' || c > '9') panic("decimal: invalid decimal text");
            digits += c;
            any = true;
            if (dot) scale++;
        }
        if (!any) panic("decimal: invalid decimal text");
        long long exp10 = 0;
        if (i < s.size() && (s[i] == 'e' || s[i] == 'E')) {
            i++;
            bool eneg = false;
            if (i < s.size() && (s[i] == '+' || s[i] == '-')) { eneg = s[i] == '-'; i++; }
            if (i >= s.size()) panic("decimal: invalid decimal text");
            for (; i < s.size(); i++) {
                if (s[i] < '0' || s[i] > '9') panic("decimal: invalid decimal text");
                exp10 = exp10 * 10 + (s[i] - '0');
                if (exp10 > 100000) panic("decimal: exponent out of range");
            }
            if (eneg) exp10 = -exp10;
        }
        _xp_bigint coeff = _xp_bigint::parse(digits);
        if (neg && !coeff.is_zero()) coeff = -coeff;
        long long final_scale = (long long)scale - exp10;
        if (final_scale > 100000 || final_scale < -100000)
            panic("decimal: exponent out of range");
        return _xp_decimal(coeff, (int)final_scale);
    }
    std::string to_str() const {
        std::string digits = coeff_.abs().to_str();
        std::string out;
        if (scale_ <= 0) {
            out = digits + std::string((size_t)(-scale_), '0');
        } else {
            if ((int)digits.size() <= scale_)
                digits = std::string((size_t)(scale_ - (int)digits.size() + 1), '0') + digits;
            out = digits.substr(0, digits.size() - (size_t)scale_) + "." +
                  digits.substr(digits.size() - (size_t)scale_);
        }
        return coeff_.sign_ < 0 ? "-" + out : out;
    }
    operator std::string() const { return to_str(); }
    operator double() const {
        double r = (double)coeff_;
        int s = scale_;
        while (s > 0) { int step = std::min(s, 22); r /= std::pow(10.0, step); s -= step; }
        while (s < 0) { int step = std::min(-s, 22); r *= std::pow(10.0, step); s += step; }
        return r;
    }
    operator long long() const { return (long long)to_bigint(); }
    operator _xp_bigint() const { return to_bigint(); }
    _xp_bigint to_bigint() const {
        if (scale_ <= 0) return coeff_ * pow10(-scale_);
        _xp_bigint q, r;
        _xp_bigint::divmod(coeff_, pow10(scale_), q, r);
        return q;
    }
    double to_float() const { return (double)*this; }
    long long scale() const { return scale_; }
    long long sign() const { return coeff_.sign_; }
    bool is_zero() const { return coeff_.is_zero(); }
    _xp_decimal abs() const { return _xp_decimal(coeff_.abs(), scale_); }
    // round half-even to exactly `s` fractional digits (s may be
    // negative, rounding to tens/hundreds/...)
    _xp_decimal quantize(long long s) const {
        if (s > 100000 || s < -100000) panic("decimal.quantize: scale out of range");
        return rounded_to((int)s);
    }
    _xp_decimal set_scale(long long s) const { return quantize(s); }
    int cmp(const _xp_decimal& o) const {
        int s = std::max(scale_, o.scale_);
        return coeff_at(s).cmp(o.coeff_at(s));
    }
    _xp_decimal operator-() const { return _xp_decimal(-coeff_, scale_); }
    _xp_decimal operator+() const { return *this; }
    _xp_decimal operator+(const _xp_decimal& o) const {
        int s = std::max(scale_, o.scale_);
        return _xp_decimal(coeff_at(s) + o.coeff_at(s), s);
    }
    _xp_decimal operator-(const _xp_decimal& o) const { return *this + (-o); }
    _xp_decimal operator*(const _xp_decimal& o) const {
        return _xp_decimal(coeff_ * o.coeff_, scale_ + o.scale_);
    }
    _xp_decimal operator/(const _xp_decimal& o) const {
        if (o.coeff_.is_zero()) panic("division by zero");
        // Preferred scale keeps exact quotients exact at the
        // scale pencil-and-paper division would write; inexact
        // quotients extend to 34 significant digits, half-even.
        int s = std::max(scale_ - o.scale_, 0);
        for (int guard = 0; guard < 64; guard++) {
            _xp_bigint num = coeff_ * pow10(s + o.scale_ - scale_ > 0
                                               ? s + o.scale_ - scale_ : 0);
            _xp_bigint den = o.coeff_;
            if (s + o.scale_ - scale_ < 0) den = den * pow10(scale_ - s - o.scale_);
            _xp_bigint q, r;
            _xp_bigint::divmod(num, den, q, r);
            if (r.is_zero()) return _xp_decimal(q, s);
            int d = digits_of(q);
            if (d >= 34) {
                // round half-even at 34 significant digits
                _xp_decimal approx(q, s);
                int excess = d - 34;
                if (excess > 0) {
                    _xp_bigint q2, r2;
                    _xp_bigint div = pow10(excess);
                    _xp_bigint::divmod(q, div, q2, r2);
                    _xp_bigint twice = r2.abs() * _xp_bigint(2LL);
                    int c = twice.cmp(div);
                    // A tie in the dropped digits is only a true
                    // tie when the division remainder is also zero;
                    // any remainder pushes the value above the tie.
                    bool up = c > 0 || (c == 0 && (!r.is_zero() ||
                                        (!q2.is_zero() &&
                                         (q2.abs().mag_.empty() || (q2.abs().mag_[0] & 1u)))));
                    if (up) q2 = q2 + _xp_bigint(q.sign_ < 0 ? -1LL : 1LL);
                    return _xp_decimal(q2, s - excess);
                }
                // exactly 34 digits but a remainder remains: the
                // next digit decides; extend one place and round
                s++;
                continue;
            }
            s += std::max(1, 34 - d);
        }
        panic("decimal: division did not converge");
    }
    _xp_decimal operator%(const _xp_decimal& o) const {
        if (o.coeff_.is_zero()) panic("division by zero");
        int s = std::max(scale_, o.scale_);
        _xp_bigint q, r;
        _xp_bigint::divmod(coeff_at(s), o.coeff_at(s), q, r);
        return _xp_decimal(r, s);
    }
    _xp_decimal& operator+=(const _xp_decimal& o) { return *this = *this + o; }
    _xp_decimal& operator-=(const _xp_decimal& o) { return *this = *this - o; }
    _xp_decimal& operator*=(const _xp_decimal& o) { return *this = *this * o; }
    _xp_decimal& operator/=(const _xp_decimal& o) { return *this = *this / o; }
    _xp_decimal& operator%=(const _xp_decimal& o) { return *this = *this % o; }
    bool operator==(const _xp_decimal& o) const { return cmp(o) == 0; }
    bool operator!=(const _xp_decimal& o) const { return cmp(o) != 0; }
    bool operator<(const _xp_decimal& o) const { return cmp(o) < 0; }
    bool operator>(const _xp_decimal& o) const { return cmp(o) > 0; }
    bool operator<=(const _xp_decimal& o) const { return cmp(o) <= 0; }
    bool operator>=(const _xp_decimal& o) const { return cmp(o) >= 0; }
    uint64_t hash_value() const {
        _xp_decimal n = normalized();
        return n.coeff_.hash_value() ^ (uint64_t)(n.scale_ + 1000003) * 1099511628211ULL;
    }
};
inline uint64_t _xp_hash_value(const _xp_decimal& v) { return v.hash_value(); }
inline std::ostream& operator<<(std::ostream& os, const _xp_decimal& v) {
    return os << v.to_str();
}

template <class T, int N>
struct _xp_simd {
#if defined(__GNUC__) || defined(__clang__)
    using Vec __attribute__((vector_size(sizeof(T) * N))) = T;
    Vec v;
#else
    alignas(16) T v[N];
#endif
    _xp_simd() { for (int i = 0; i < N; i++) v[i] = T(0); }
    _xp_simd(T splat) { for (int i = 0; i < N; i++) v[i] = splat; }
    template <class... A, std::enable_if_t<sizeof...(A) == (size_t)N, int> = 0>
    _xp_simd(A... lanes) {
        T tmp[N] = {(T)lanes...};
        for (int i = 0; i < N; i++) v[i] = tmp[i];
    }
    T lane(long long i) const {
        if (i < 0 || i >= N) panic("simd.lane: index out of range");
        return v[(size_t)i];
    }
    _xp_simd with_lane(long long i, T value) const {
        if (i < 0 || i >= N) panic("simd.with_lane: index out of range");
        _xp_simd r = *this;
        r.v[(size_t)i] = value;
        return r;
    }
    T operator[](long long i) const { return lane(i); }
    T sum() const {
        T s = T(0);
        for (int i = 0; i < N; i++) s = (T)(s + v[i]);
        return s;
    }
    T reduce_sum() const { return sum(); }
    T dot(const _xp_simd& o) const {
        T s = T(0);
        for (int i = 0; i < N; i++) s = (T)(s + v[i] * o.v[i]);
        return s;
    }
    _xp_simd lane_min(const _xp_simd& o) const {
        _xp_simd r;
        for (int i = 0; i < N; i++) r.v[i] = v[i] < o.v[i] ? v[i] : o.v[i];
        return r;
    }
    _xp_simd lane_max(const _xp_simd& o) const {
        _xp_simd r;
        for (int i = 0; i < N; i++) r.v[i] = v[i] > o.v[i] ? v[i] : o.v[i];
        return r;
    }
    _xp_simd abs() const {
        _xp_simd r;
        for (int i = 0; i < N; i++) r.v[i] = v[i] < T(0) ? (T)(-v[i]) : v[i];
        return r;
    }
    std::string to_str() const {
        std::ostringstream ss;
        ss << "[";
        for (int i = 0; i < N; i++) {
            if (i) ss << ", ";
            ss << v[i];
        }
        ss << "]";
        return ss.str();
    }
    operator std::string() const { return to_str(); }
    _xp_simd operator-() const {
        _xp_simd r;
#if defined(__GNUC__) || defined(__clang__)
        r.v = -v;
#else
        for (int i = 0; i < N; i++) r.v[i] = (T)(-v[i]);
#endif
        return r;
    }
    _xp_simd operator+() const { return *this; }
    _xp_simd operator+(const _xp_simd& o) const {
        _xp_simd r;
#if defined(__GNUC__) || defined(__clang__)
        r.v = v + o.v;
#else
        for (int i = 0; i < N; i++) r.v[i] = (T)(v[i] + o.v[i]);
#endif
        return r;
    }
    _xp_simd operator-(const _xp_simd& o) const {
        _xp_simd r;
#if defined(__GNUC__) || defined(__clang__)
        r.v = v - o.v;
#else
        for (int i = 0; i < N; i++) r.v[i] = (T)(v[i] - o.v[i]);
#endif
        return r;
    }
    _xp_simd operator*(const _xp_simd& o) const {
        _xp_simd r;
#if defined(__GNUC__) || defined(__clang__)
        r.v = v * o.v;
#else
        for (int i = 0; i < N; i++) r.v[i] = (T)(v[i] * o.v[i]);
#endif
        return r;
    }
    _xp_simd operator/(const _xp_simd& o) const {
        _xp_simd r;
        if constexpr (std::is_integral_v<T>) {
            for (int i = 0; i < N; i++)
                if (o.v[i] == T(0)) panic("division by zero");
        }
#if defined(__GNUC__) || defined(__clang__)
        r.v = v / o.v;
#else
        for (int i = 0; i < N; i++) r.v[i] = (T)(v[i] / o.v[i]);
#endif
        return r;
    }
    _xp_simd operator%(const _xp_simd& o) const {
        _xp_simd r;
        for (int i = 0; i < N; i++) {
            if constexpr (std::is_integral_v<T>) {
                if (o.v[i] == T(0)) panic("division by zero");
                r.v[i] = (T)(v[i] % o.v[i]);
            } else {
                r.v[i] = (T)std::fmod((double)v[i], (double)o.v[i]);
            }
        }
        return r;
    }
    _xp_simd& operator+=(const _xp_simd& o) { return *this = *this + o; }
    _xp_simd& operator-=(const _xp_simd& o) { return *this = *this - o; }
    _xp_simd& operator*=(const _xp_simd& o) { return *this = *this * o; }
    _xp_simd& operator/=(const _xp_simd& o) { return *this = *this / o; }
    _xp_simd& operator%=(const _xp_simd& o) { return *this = *this % o; }
    bool operator==(const _xp_simd& o) const {
        for (int i = 0; i < N; i++) if (!(v[i] == o.v[i])) return false;
        return true;
    }
    bool operator!=(const _xp_simd& o) const { return !(*this == o); }
    bool operator<(const _xp_simd& o) const {
        for (int i = 0; i < N; i++) {
            if (v[i] < o.v[i]) return true;
            if (o.v[i] < v[i]) return false;
        }
        return false;
    }
    bool operator>(const _xp_simd& o) const { return o < *this; }
    bool operator<=(const _xp_simd& o) const { return !(o < *this); }
    bool operator>=(const _xp_simd& o) const { return !(*this < o); }
    uint64_t hash_value() const {
        uint64_t h = 1469598103934665603ULL;
        for (int i = 0; i < N; i++) {
            T lane_v = v[i];
            if constexpr (std::is_floating_point_v<T>) {
                if (lane_v == T(0)) lane_v = T(0);   // -0 hashes as 0
            }
            unsigned char bytes[sizeof(T)];
            std::memcpy(bytes, &lane_v, sizeof(T));
            for (size_t k = 0; k < sizeof(T); k++) { h ^= bytes[k]; h *= 1099511628211ULL; }
        }
        return h;
    }
};
using _xp_f32x4 = _xp_simd<float, 4>;
using _xp_f64x2 = _xp_simd<double, 2>;
using _xp_i32x4 = _xp_simd<int32_t, 4>;
using _xp_i64x2 = _xp_simd<int64_t, 2>;
template <class T, int N>
inline uint64_t _xp_hash_value(const _xp_simd<T, N>& v) { return v.hash_value(); }
template <class T, int N>
inline std::ostream& operator<<(std::ostream& os, const _xp_simd<T, N>& v) {
    return os << v.to_str();
}

)XP_NUMERIC";
}

} // namespace xphage::codegen_transpiler
