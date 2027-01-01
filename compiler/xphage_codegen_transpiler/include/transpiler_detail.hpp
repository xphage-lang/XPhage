#pragma once
// xphage_codegen_transpiler internal: shared preamble + ASTTranspiler declaration.
// ============================================================
// XPhage AST-based C++17 Transpiler
// Phase 1-3: Full AST visitor, production-quality output
// AeonCoreX Lab
// ============================================================
#include "codegen_transpiler.hpp"
#include "extended_numeric_preamble.hpp"
#include <xphage/enum_shape.hpp>
#include <xphage/fn_type.hpp>
#include "xphage/version.hpp"
#include "xphage/ast.hpp"
#include "lexer.hpp"
#include "parser.hpp"
#include <fstream>
#include <sstream>
#include <iostream>
#include <unordered_set>
#include <unordered_map>
#include <regex>
#include <vector>
#include <algorithm>
#include <cctype>

namespace xphage::codegen_transpiler {

// Shared generated-code preamble: _xp_vec / _xp_map / _xp_set and
// the _xp_hash machinery, emitted verbatim by both the AST
// transpiler and the XIL emitter so Vec/Map/Set have identical
// semantics (insertion-ordered enumeration, hash lookup) on the
// two C++ backends, matching the xprt runtime containers the
// LLVM/native backends use.
static const char* xp_containers_preamble() {
    return R"XP_CONTAINERS(
// -- Vec/Map/Set containers ------------------------------------------
// Vec<T> is _xp_vec<T>: geometric growth through realloc for
// trivially-copyable elements (the C/Rust growth path; std::vector
// always allocates+copies+frees, which page-faults on large Vecs),
// move-construction otherwise. Map<K, V> / Set<T> are
// insertion-ordered hash tables: enumeration (keys()/values()/
// to_vec(), range-for) is insertion order on every backend,
// overwriting a key keeps its position, remove + reinsert moves it
// to the end, and sorted order is available only through the
// explicit collections helpers. The hash seed is per-process, so
// precomputed collision sets do not transfer between runs (this is
// hash-flooding resistance, not a SipHash-grade guarantee).
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <random>
#include <algorithm>
#include <initializer_list>
inline uint64_t _xp_hash_mix(uint64_t x) {
    x ^= x >> 30; x *= 0xbf58476d1ce4e5b9ULL;
    x ^= x >> 27; x *= 0x94d049bb133111ebULL;
    x ^= x >> 31; return x;
}
inline uint64_t _xp_hash_combine(uint64_t h, uint64_t v) {
    return _xp_hash_mix(h ^ (v + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2)));
}
inline uint64_t _xp_hash_seed() {
    static const uint64_t s = _xp_hash_mix(
        ((uint64_t)std::random_device{}() << 32) ^
        (uint64_t)std::chrono::steady_clock::now().time_since_epoch().count());
    return s;
}
template <class T> struct _xp_hash {
    uint64_t operator()(const T& v) const {
        if constexpr (std::is_integral_v<T>) {
            uint64_t bits = std::is_unsigned_v<T> ? (uint64_t)v
                                                  : (uint64_t)(int64_t)v;
            // Raw (unmixed): hash_key applies the single seeded
            // splitmix. Mixing here too cost a second splitmix
            // per Map/Set operation (Stage 1c).
            return bits + 0x9e3779b97f4a7c15ULL;
        } else if constexpr (std::is_floating_point_v<T>) {
            double d = (double)v;
            if (d == 0.0) d = 0.0;  // -0.0 hashes as 0.0
            uint64_t bits;
            std::memcpy(&bits, &d, sizeof bits);
            if (d != d) bits = 0x7ff8000000000000ULL;  // canonical NaN
            return bits;
        } else {
            // Forge/enum: the _xp_hash_value overload emitted with
            // the type declaration (found by ADL at instantiation).
            return _xp_hash_value(v);
        }
    }
};
template <> struct _xp_hash<std::string> {
    uint64_t operator()(const std::string& v) const {
        uint64_t h = 1469598103934665603ULL;
        for (unsigned char c : v) { h ^= c; h *= 1099511628211ULL; }
        return h ^ (uint64_t)v.size();
    }
};
template <class A, class B> struct _xp_hash<std::pair<A, B>> {
    uint64_t operator()(const std::pair<A, B>& v) const {
        return _xp_hash_combine(_xp_hash<A>{}(v.first),
                                _xp_hash<B>{}(v.second));
    }
};
template <class... Ts> struct _xp_hash<std::tuple<Ts...>> {
    uint64_t operator()(const std::tuple<Ts...>& v) const {
        uint64_t h = 0x243f6a8885a308d3ULL;
        std::apply([&](const Ts&... e) {
            ((h = _xp_hash_combine(h, _xp_hash<Ts>{}(e))), ...);
        }, v);
        return h;
    }
};
template <> struct _xp_hash<std::monostate> {
    uint64_t operator()(const std::monostate&) const {
        return 0x9e3779b97f4a7c15ULL;
    }
};

template <class T> class _xp_vec {
    T* d_ = nullptr;
    size_t n_ = 0, c_ = 0;
    void destroy_all() { for (size_t i = 0; i < n_; i++) d_[i].~T(); }
    void free_storage() {
        if constexpr (std::is_trivially_copyable_v<T>) std::free(d_);
        else ::operator delete(d_);
    }
    void grow(size_t need) {
        if (need <= c_) return;
        size_t nc = c_ ? c_ : 8;
        while (nc < need) nc += nc / 2 + 1;
        if constexpr (std::is_trivially_copyable_v<T>) {
            T* nd = (T*)std::realloc(d_, nc * sizeof(T));
            if (!nd) std::abort();
            d_ = nd;
        } else {
            T* nd = (T*)::operator new(nc * sizeof(T));
            for (size_t i = 0; i < n_; i++)
                new (nd + i) T(std::move(d_[i]));
            destroy_all();
            free_storage();
            d_ = nd;
        }
        c_ = nc;
    }
    bool aliases(const T& v) const {
        return d_ && &v >= d_ && &v < d_ + n_;
    }
public:
    using iterator = T*;
    using const_iterator = const T*;
    _xp_vec() = default;
    _xp_vec(std::initializer_list<T> il) {
        grow(il.size());
        for (auto& e : il) push_back(e);
    }
    template <class It> _xp_vec(It first, It last) {
        for (auto it = first; it != last; ++it) push_back(*it);
    }
    _xp_vec(const _xp_vec& o) {
        grow(o.n_);
        for (size_t i = 0; i < o.n_; i++) new (d_ + i) T(o.d_[i]);
        n_ = o.n_;
    }
    _xp_vec(_xp_vec&& o) noexcept : d_(o.d_), n_(o.n_), c_(o.c_) {
        o.d_ = nullptr; o.n_ = o.c_ = 0;
    }
    _xp_vec& operator=(const _xp_vec& o) {
        if (this == &o) return *this;
        if (c_ >= o.n_) {
            // Keep the existing allocation (capacity reuse is the
            // point: a reassigned Vec in a loop stops reallocating).
            size_t common = n_ < o.n_ ? n_ : o.n_;
            for (size_t i = 0; i < common; i++) d_[i] = o.d_[i];
            for (size_t i = common; i < o.n_; i++)
                new (d_ + i) T(o.d_[i]);
            for (size_t i = o.n_; i < n_; i++) d_[i].~T();
            n_ = o.n_;
        } else {
            destroy_all();
            free_storage();
            d_ = nullptr; n_ = c_ = 0;
            grow(o.n_);
            for (size_t i = 0; i < o.n_; i++) new (d_ + i) T(o.d_[i]);
            n_ = o.n_;
        }
        return *this;
    }
    _xp_vec& operator=(_xp_vec&& o) noexcept {
        if (this == &o) return *this;
        destroy_all();
        free_storage();
        d_ = o.d_; n_ = o.n_; c_ = o.c_;
        o.d_ = nullptr; o.n_ = o.c_ = 0;
        return *this;
    }
    ~_xp_vec() { destroy_all(); free_storage(); }
    size_t size() const { return n_; }
    bool empty() const { return n_ == 0; }
    size_t capacity() const { return c_; }
    void reserve(size_t need) { grow(need); }
    void clear() { destroy_all(); n_ = 0; }
    void push_back(const T& v) {
        if (n_ == c_) {
            if (aliases(v)) { T tmp = v; grow(n_ + 1); new (d_ + n_) T(std::move(tmp)); n_++; return; }
            grow(n_ + 1);
        }
        new (d_ + n_) T(v);
        n_++;
    }
    void push_back(T&& v) {
        if (n_ == c_) {
            if (aliases(v)) { T tmp = std::move(v); grow(n_ + 1); new (d_ + n_) T(std::move(tmp)); n_++; return; }
            grow(n_ + 1);
        }
        new (d_ + n_) T(std::move(v));
        n_++;
    }
    void pop_back() { d_[--n_].~T(); }
    T& operator[](size_t i) { return d_[i]; }
    const T& operator[](size_t i) const { return d_[i]; }
    T& front() { return d_[0]; }
    const T& front() const { return d_[0]; }
    T& back() { return d_[n_ - 1]; }
    const T& back() const { return d_[n_ - 1]; }
    iterator begin() { return d_; }
    iterator end() { return d_ + n_; }
    const_iterator begin() const { return d_; }
    const_iterator end() const { return d_ + n_; }
    const_iterator cbegin() const { return d_; }
    const_iterator cend() const { return d_ + n_; }
    iterator erase(iterator pos) { return erase(pos, pos + 1); }
    iterator erase(iterator first, iterator last) {
        size_t i = (size_t)(first - d_), cnt = (size_t)(last - first);
        for (size_t j = i + cnt; j < n_; j++)
            d_[j - cnt] = std::move(d_[j]);
        for (size_t j = n_ - cnt; j < n_; j++) d_[j].~T();
        n_ -= cnt;
        return d_ + i;
    }
    bool operator==(const _xp_vec& o) const {
        return n_ == o.n_ &&
               std::equal(begin(), end(), o.begin());
    }
    bool operator!=(const _xp_vec& o) const { return !(*this == o); }
    bool operator<(const _xp_vec& o) const {
        return std::lexicographical_compare(begin(), end(),
                                            o.begin(), o.end());
    }
    bool operator>(const _xp_vec& o) const { return o < *this; }
    bool operator<=(const _xp_vec& o) const { return !(o < *this); }
    bool operator>=(const _xp_vec& o) const { return !(*this < o); }
};
template <class T> struct _xp_hash<_xp_vec<T>> {
    uint64_t operator()(const _xp_vec<T>& v) const {
        uint64_t h = _xp_hash_mix((uint64_t)v.size() + 0x9e3779b97f4a7c15ULL);
        for (auto& e : v) h = _xp_hash_combine(h, _xp_hash<T>{}(e));
        return h;
    }
};

template <class K, class V> class _xp_map {
    struct Node { K first; V second; bool live = false; };
    std::vector<Node> e_;   // insertion order, tombstones included
    std::vector<int> idx_;  // 0 empty, -1 tombstone, else dense pos + 1
    size_t live_ = 0, used_ = 0;
    // Per-process seed cached in the table (Stage B): calling
    // _xp_hash_seed() per operation paid the function-local
    // static's initialization-guard check on every hash. Copies
    // and moves carry seed_ with idx_, so a copied table's index
    // stays valid. The finalizer is the same one-multiply mix
    // the xprt runtime containers use (xp_h_hash), so Map/Set
    // hashing costs the same shape on every backend.
    uint64_t seed_ = _xp_hash_seed();
    size_t hash_key(const K& k) const {
        uint64_t h = _xp_hash<K>{}(k) ^ seed_;
        h ^= h >> 29; h *= 0xbf58476d1ce4e5b9ULL; h ^= h >> 32;
        return (size_t)h;
    }
    int find_pos(const K& k) const {
        if (idx_.empty()) return -1;
        size_t mask = idx_.size() - 1;
        size_t i = hash_key(k) & mask;
        while (true) {
            int s = idx_[i];
            if (s == 0) return -1;
            if (s > 0 && e_[(size_t)s - 1].first == k) return s - 1;
            i = (i + 1) & mask;
        }
    }
    void rehash(size_t ncap) {
        std::vector<Node> ne;
        ne.reserve(ncap / 2);
        for (auto& nd : e_) if (nd.live) ne.push_back(std::move(nd));
        e_ = std::move(ne);
        idx_.assign(ncap, 0);
        used_ = 0;
        size_t mask = ncap - 1;
        for (size_t p = 0; p < e_.size(); p++) {
            size_t i = hash_key(e_[p].first) & mask;
            while (idx_[i] != 0) i = (i + 1) & mask;
            idx_[i] = (int)p + 1;
            used_++;
        }
    }
    void ensure_insert() {
        if (idx_.empty()) { rehash(16); return; }
        if ((used_ + 1) * 2 > idx_.size()) {
            // Grow only when live entries demand it; otherwise the
            // rehash just compacts tombstones away.
            size_t ncap = idx_.size();
            while ((live_ + 1) * 2 > ncap) ncap *= 2;
            rehash(ncap);
        }
    }
    int insert_pos(const K& k) {
        // Dense position of k, inserting a default value if absent.
        ensure_insert();
        size_t mask = idx_.size() - 1;
        size_t i = hash_key(k) & mask;
        size_t first_tomb = SIZE_MAX;
        while (true) {
            int s = idx_[i];
            if (s == 0) {
                size_t slot = first_tomb != SIZE_MAX ? first_tomb : i;
                if (first_tomb == SIZE_MAX) used_++;
                e_.push_back(Node{k, V{}, true});
                idx_[slot] = (int)e_.size();
                live_++;
                return (int)e_.size() - 1;
            }
            if (s == -1) {
                if (first_tomb == SIZE_MAX) first_tomb = i;
            } else if (e_[(size_t)s - 1].first == k) {
                return s - 1;
            }
            i = (i + 1) & mask;
        }
    }
    void remove_at(int pos) {
        size_t mask = idx_.size() - 1;
        size_t i = hash_key(e_[(size_t)pos].first) & mask;
        while (idx_[i] != pos + 1) i = (i + 1) & mask;
        idx_[i] = -1;
        e_[(size_t)pos].live = false;
        e_[(size_t)pos].first = K{};
        e_[(size_t)pos].second = V{};
        live_--;
        if (e_.size() > 64 && live_ * 2 < e_.size())
            rehash(idx_.size());
    }
public:
    template <bool Const> class Iter {
        using Owner = std::conditional_t<Const, const _xp_map, _xp_map>;
        Owner* m_ = nullptr;
        size_t p_ = 0;
        void skip() {
            while (m_ && p_ < m_->e_.size() && !m_->e_[p_].live) p_++;
        }
    public:
        Iter() = default;
        Iter(Owner* m, size_t p) : m_(m), p_(p) { skip(); }
        auto& operator*() const { return m_->e_[p_]; }
        auto* operator->() const { return &m_->e_[p_]; }
        Iter& operator++() { p_++; skip(); return *this; }
        Iter operator++(int) { Iter t = *this; ++*this; return t; }
        bool operator==(const Iter& o) const {
            size_t a = m_ && p_ < m_->e_.size() ? p_ : SIZE_MAX;
            size_t b = o.m_ && o.p_ < o.m_->e_.size() ? o.p_ : SIZE_MAX;
            return a == b;
        }
        bool operator!=(const Iter& o) const { return !(*this == o); }
    };
    using iterator = Iter<false>;
    using const_iterator = Iter<true>;
    _xp_map() = default;
    size_t size() const { return live_; }
    bool empty() const { return live_ == 0; }
    void clear() { e_.clear(); idx_.clear(); live_ = used_ = 0; }
    iterator begin() { return iterator(this, 0); }
    iterator end() { return iterator(this, e_.size()); }
    const_iterator begin() const { return const_iterator(this, 0); }
    const_iterator end() const { return const_iterator(this, e_.size()); }
    const_iterator cbegin() const { return begin(); }
    const_iterator cend() const { return end(); }
    iterator find(const K& k) {
        int p = find_pos(k);
        return p < 0 ? end() : iterator(this, (size_t)p);
    }
    const_iterator find(const K& k) const {
        int p = find_pos(k);
        return p < 0 ? end() : const_iterator(this, (size_t)p);
    }
    size_t count(const K& k) const { return find_pos(k) >= 0 ? 1 : 0; }
    V& operator[](const K& k) { return e_[(size_t)insert_pos(k)].second; }
    std::pair<iterator, bool> insert(const std::pair<K, V>& kv) {
        bool existed = find_pos(kv.first) >= 0;
        int p = insert_pos(kv.first);
        if (!existed) e_[(size_t)p].second = kv.second;
        return {iterator(this, (size_t)p), !existed};
    }
    size_t erase(const K& k) {
        int p = find_pos(k);
        if (p < 0) return 0;
        remove_at(p);
        return 1;
    }
    bool operator==(const _xp_map& o) const {
        if (live_ != o.live_) return false;
        for (auto& nd : e_) {
            if (!nd.live) continue;
            int p = o.find_pos(nd.first);
            if (p < 0 || !(o.e_[(size_t)p].second == nd.second))
                return false;
        }
        return true;
    }
    bool operator!=(const _xp_map& o) const { return !(*this == o); }
    // Ordering is by sorted key sequence (structural, independent
    // of insertion order), matching the runtime's aggregate cmp.
    int compare(const _xp_map& o) const {
        std::vector<const Node*> a, b;
        for (auto& nd : e_) if (nd.live) a.push_back(&nd);
        for (auto& nd : o.e_) if (nd.live) b.push_back(&nd);
        auto by_key = [](const Node* x, const Node* y) {
            return x->first < y->first;
        };
        std::sort(a.begin(), a.end(), by_key);
        std::sort(b.begin(), b.end(), by_key);
        size_t n = a.size() < b.size() ? a.size() : b.size();
        for (size_t i = 0; i < n; i++) {
            if (!(a[i]->first == b[i]->first))
                return a[i]->first < b[i]->first ? -1 : 1;
            if (!(a[i]->second == b[i]->second))
                return a[i]->second < b[i]->second ? -1 : 1;
        }
        return a.size() < b.size() ? -1 : a.size() > b.size() ? 1 : 0;
    }
    bool operator<(const _xp_map& o) const { return compare(o) < 0; }
    bool operator>(const _xp_map& o) const { return compare(o) > 0; }
    bool operator<=(const _xp_map& o) const { return compare(o) <= 0; }
    bool operator>=(const _xp_map& o) const { return compare(o) >= 0; }
};
template <class K, class V> struct _xp_hash<_xp_map<K, V>> {
    uint64_t operator()(const _xp_map<K, V>& m) const {
        // Order-independent: equal maps hash equally regardless of
        // insertion order.
        uint64_t h = _xp_hash_mix((uint64_t)m.size() + 0x9e3779b97f4a7c15ULL);
        for (auto& nd : m)
            h ^= _xp_hash_combine(_xp_hash<K>{}(nd.first),
                                  _xp_hash<V>{}(nd.second));
        return _xp_hash_mix(h);
    }
};

template <class T> class _xp_set {
    struct Node { T value; bool live = false; };
    std::vector<Node> e_;
    std::vector<int> idx_;
    size_t live_ = 0, used_ = 0;
    uint64_t seed_ = _xp_hash_seed();  // cached; see _xp_map
    size_t hash_key(const T& k) const {
        uint64_t h = _xp_hash<T>{}(k) ^ seed_;
        h ^= h >> 29; h *= 0xbf58476d1ce4e5b9ULL; h ^= h >> 32;
        return (size_t)h;
    }
    int find_pos(const T& k) const {
        if (idx_.empty()) return -1;
        size_t mask = idx_.size() - 1;
        size_t i = hash_key(k) & mask;
        while (true) {
            int s = idx_[i];
            if (s == 0) return -1;
            if (s > 0 && e_[(size_t)s - 1].value == k) return s - 1;
            i = (i + 1) & mask;
        }
    }
    void rehash(size_t ncap) {
        std::vector<Node> ne;
        ne.reserve(ncap / 2);
        for (auto& nd : e_) if (nd.live) ne.push_back(std::move(nd));
        e_ = std::move(ne);
        idx_.assign(ncap, 0);
        used_ = 0;
        size_t mask = ncap - 1;
        for (size_t p = 0; p < e_.size(); p++) {
            size_t i = hash_key(e_[p].value) & mask;
            while (idx_[i] != 0) i = (i + 1) & mask;
            idx_[i] = (int)p + 1;
            used_++;
        }
    }
    void ensure_insert() {
        if (idx_.empty()) { rehash(16); return; }
        if ((used_ + 1) * 2 > idx_.size()) {
            size_t ncap = idx_.size();
            while ((live_ + 1) * 2 > ncap) ncap *= 2;
            rehash(ncap);
        }
    }
public:
    template <bool Const> class Iter {
        using Owner = std::conditional_t<Const, const _xp_set, _xp_set>;
        Owner* m_ = nullptr;
        size_t p_ = 0;
        void skip() {
            while (m_ && p_ < m_->e_.size() && !m_->e_[p_].live) p_++;
        }
    public:
        Iter() = default;
        Iter(Owner* m, size_t p) : m_(m), p_(p) { skip(); }
        auto& operator*() const { return m_->e_[p_].value; }
        auto* operator->() const { return &m_->e_[p_].value; }
        Iter& operator++() { p_++; skip(); return *this; }
        Iter operator++(int) { Iter t = *this; ++*this; return t; }
        bool operator==(const Iter& o) const {
            size_t a = m_ && p_ < m_->e_.size() ? p_ : SIZE_MAX;
            size_t b = o.m_ && o.p_ < o.m_->e_.size() ? o.p_ : SIZE_MAX;
            return a == b;
        }
        bool operator!=(const Iter& o) const { return !(*this == o); }
    };
    using iterator = Iter<false>;
    using const_iterator = Iter<true>;
    _xp_set() = default;
    size_t size() const { return live_; }
    bool empty() const { return live_ == 0; }
    void clear() { e_.clear(); idx_.clear(); live_ = used_ = 0; }
    iterator begin() { return iterator(this, 0); }
    iterator end() { return iterator(this, e_.size()); }
    const_iterator begin() const { return const_iterator(this, 0); }
    const_iterator end() const { return const_iterator(this, e_.size()); }
    const_iterator cbegin() const { return begin(); }
    const_iterator cend() const { return end(); }
    iterator find(const T& k) {
        int p = find_pos(k);
        return p < 0 ? end() : iterator(this, (size_t)p);
    }
    const_iterator find(const T& k) const {
        int p = find_pos(k);
        return p < 0 ? end() : const_iterator(this, (size_t)p);
    }
    size_t count(const T& k) const { return find_pos(k) >= 0 ? 1 : 0; }
    std::pair<iterator, bool> insert(const T& v) {
        ensure_insert();
        size_t mask = idx_.size() - 1;
        size_t i = hash_key(v) & mask;
        size_t first_tomb = SIZE_MAX;
        while (true) {
            int s = idx_[i];
            if (s == 0) {
                size_t slot = first_tomb != SIZE_MAX ? first_tomb : i;
                if (first_tomb == SIZE_MAX) used_++;
                e_.push_back(Node{v, true});
                idx_[slot] = (int)e_.size();
                live_++;
                return {iterator(this, e_.size() - 1), true};
            }
            if (s == -1) {
                if (first_tomb == SIZE_MAX) first_tomb = i;
            } else if (e_[(size_t)s - 1].value == v) {
                return {iterator(this, (size_t)s - 1), false};
            }
            i = (i + 1) & mask;
        }
    }
    size_t erase(const T& k) {
        int p = find_pos(k);
        if (p < 0) return 0;
        size_t mask = idx_.size() - 1;
        size_t i = hash_key(e_[(size_t)p].value) & mask;
        while (idx_[i] != p + 1) i = (i + 1) & mask;
        idx_[i] = -1;
        e_[(size_t)p].live = false;
        e_[(size_t)p].value = T{};
        live_--;
        if (e_.size() > 64 && live_ * 2 < e_.size())
            rehash(idx_.size());
        return 1;
    }
    bool operator==(const _xp_set& o) const {
        if (live_ != o.live_) return false;
        for (auto& nd : e_)
            if (nd.live && o.find_pos(nd.value) < 0) return false;
        return true;
    }
    bool operator!=(const _xp_set& o) const { return !(*this == o); }
    int compare(const _xp_set& o) const {
        std::vector<const T*> a, b;
        for (auto& nd : e_) if (nd.live) a.push_back(&nd.value);
        for (auto& nd : o.e_) if (nd.live) b.push_back(&nd.value);
        auto by_val = [](const T* x, const T* y) { return *x < *y; };
        std::sort(a.begin(), a.end(), by_val);
        std::sort(b.begin(), b.end(), by_val);
        size_t n = a.size() < b.size() ? a.size() : b.size();
        for (size_t i = 0; i < n; i++)
            if (!(*a[i] == *b[i])) return *a[i] < *b[i] ? -1 : 1;
        return a.size() < b.size() ? -1 : a.size() > b.size() ? 1 : 0;
    }
    bool operator<(const _xp_set& o) const { return compare(o) < 0; }
    bool operator>(const _xp_set& o) const { return compare(o) > 0; }
    bool operator<=(const _xp_set& o) const { return compare(o) <= 0; }
    bool operator>=(const _xp_set& o) const { return compare(o) >= 0; }
};
template <class T> struct _xp_hash<_xp_set<T>> {
    uint64_t operator()(const _xp_set<T>& s) const {
        uint64_t h = _xp_hash_mix((uint64_t)s.size() + 0x9e3779b97f4a7c15ULL);
        for (auto& e : s) h ^= _xp_hash<T>{}(e);
        return _xp_hash_mix(h);
    }
};
)XP_CONTAINERS";
}

// ============================================================
// ASTTranspiler — visitor that emits C++17
// ============================================================

// Extern (FFI) declarations in generated C++ are renamed to
// `_xp_extern_<symbol>` with an asm label naming the real symbol.
// Declaring the symbol under its real name collides with the C++
// standard library headers the generated code includes whenever
// the widths differ from libc's (`labs(i64)`, `getenv(str) -> str`,
// `malloc` returning a typed pointer, ...): the C++ compiler
// rejects the conflicting redeclaration, so those programs only
// compiled on LLVM/Lysogen. The asm label keeps the link
// against the exact external symbol while the C++-visible name
// can never collide with a header declaration. Generated code is
// always compiled with g++/clang++ (MinGW on Windows), both of
// which support asm labels on function declarations.
inline std::string extern_cpp_name(const std::string& symbol) {
    return "_xp_extern_" + symbol;
}
inline std::string extern_asm_label(const std::string& symbol) {
    // Mach-O symbols carry a leading underscore; an asm label
    // naming the bare symbol links on ELF but is undefined on
    // macOS (every xprt_* reference failed to link there).
    // The generated code selects the spelling per platform.
    return " __asm__(\n#if defined(__APPLE__)\n\"_"
         + symbol + "\"\n#else\n\"" + symbol + "\"\n#endif\n)";
}


class ASTTranspiler {
public:
    explicit ASTTranspiler(const TranspilerConfig& cfg);
    std::string emit(const Program& prog);
private:
    TranspilerConfig cfg_;
    std::unordered_set<std::string> imports_;
    int indent_level_ = 0;
    int capsule_counter_ = 0;
    int finally_counter_ = 0;
    // Per extern function name, which positional parameters are
    // `str`-typed (and therefore need .c_str() at the call site,
    // since extern "C" functions take const char* not std::string).
    std::unordered_map<std::string, std::vector<bool>> extern_str_params_;
    // Per extern function name, which positional parameters are
    // `pulse() -> int` task closures (boxed at the call site).
    std::unordered_map<std::string, std::vector<bool>> extern_closure_params_;
    // Declared XPhage type string for a local variable, keyed by its
    // (un-mangled) source name — e.g. "Vec<int>", "Map<str, int>".
    // Populated in emit_var_decl (from an explicit annotation, or —
    // matching ir_lower.cpp's IRBuilder::var_types fallback exactly —
    // from a SpawnExpr initializer's own type when there's no
    // annotation). Currently only consulted for the Vec/Map/Set
    // method-call dispatch in the CallExpr case below; not a general
    // type-inference facility the way XIL's reg_types_ is.
    // Strips a leading ownership/borrow qualifier ("own ", "ref ",
    // "mut_ref ") from an XPhage type string, leaving the underlying
    // type ("mut_ref Vec<int>" -> "Vec<int>"). The parser folds these
    // qualifiers into the type string, but they change only HOW a value
    // is passed (cpp_type turns them into const&/&), not WHAT it is; the
    // Vec/Map/Set method-dispatch check must classify by the underlying
    // type, so var_types_ always stores the stripped form.
    static std::string strip_ownership(std::string t);
    std::unordered_map<std::string, std::string> var_types_;
    // Module-level globals by qualified and bare name -> declared
    // type, and the subset declared `flux` (storage Flux<T>, so a
    // method receiver / field base / index base is `<name>.value`).
    // A local/parameter shadowing a flux name erases the bare entry
    // for the enclosing pulse (saved/restored in emit_pulse).
    std::unordered_map<std::string, std::string> global_types_;
    std::unordered_set<std::string> flux_vars_;
    // True while emitting a file/namespace-scope initializer, where
    // a spawn lambda may not use a capture-default.
    bool global_scope_ = false;
    bool is_flux_ref(const ASTNode& n);
    // Receiver text for a method/field/index base: flux globals
    // dereference to their stored value.
    std::string recv_expr(const ASTNode& n);
    // Closure capture renaming: inside a lambda body, a captured
    // name reads/writes its environment slot
    // (std::get<i>(*_xp_env)); a parameter or local of the same name
    // shadows the capture (empty rename = ordinary local). Scopes
    // nest with blocks, exactly like lexical scope.
    std::vector<std::unordered_map<std::string, std::string>> rename_scopes_;
    std::string ident_cpp(const std::string& name);
    void rename_shadow(const std::string& name);
    // True when `name` is bound by an enclosing local, parameter,
    // or closure environment slot at this emission point.
    bool is_locally_bound(const std::string& name);
    // Declared type of the module-level global `name` visible here
    // (realm-qualified first, then the bare alias), or "" when no
    // such global exists. `found` distinguishes a global whose
    // recorded type is empty from no global at all.
    std::string global_type_of(const std::string& name, bool* found);
    // Globals (flux or otherwise) are LIVE inside closures, not
    // snapshot captures: they already have file/namespace-scope
    // storage every copy of the closure can reach, matching the IR
    // backends and the shared-global task semantics. Sema may still
    // list a global in a lambda's captures; the LambdaExpr emitter
    // drops those entries instead of building an env slot for them
    // (an env slot also broke flux, whose `.value` dereference then
    // landed on the snapshot). A local/parameter/outer capture of
    // the same name is a real capture and is kept.
    bool is_live_global(const std::string& name);
    // Resolves an arbitrary expression node's XPhage-level type
    // string, recursing through MemberExpr chains — the AST-backend
    // counterpart of ir_lower.cpp's free-function resolve_expr_type
    // (see its own extensive comment there for the full rationale;
    // kept as a member here, rather than a free function, only
    // because it needs var_types_/struct_fields_, both members of
    // this class). Handles Identifier (var_types_ lookup), SpawnExpr
    // (its own value), and MemberExpr (resolve the object recursively,
    // then look up "ObjType::field" in struct_fields_) — this is what
    // makes `b.items.push(x)` resolvable, not just `atom v = spawn
    // Vec<int> {}; v.push(x)`.
    std::string resolve_var_type(const ASTNode& n);
    // Extern function names whose return type is `str` (and
    // therefore return const char*, which call sites must wrap
    // back into std::string(...) to use like any other XPhage str).
    std::unordered_set<std::string> extern_str_return_;
    // Every declared `enum Name { ... }`, keyed by name — populated
    // by a pre-pass in emit() (walking into realms too, since an enum
    // can be declared inside one) before any expression emission
    // happens. Needed so `Status.Ok` / `Status.Error(msg)` can be
    // recognized as enum-variant construction rather than ordinary
    // member/field access — see the MemberExpr and CallExpr cases in
    // emit_expr(). Stores the raw AST node (not a reduced form) so
    // variant payload arity/types are available directly at the call
    // site without a second lookup structure.
    std::unordered_map<std::string, const ASTNode*> enum_decls_;
    // The enclosing pulse's declared (already monomorphized) return type, as
    // an XPhage type string, and a counter for unique temporaries. Both are
    // for `?`: it returns early from the enclosing pulse, so codegen must
    // know that pulse's return type (see PropagateExpr).
    std::string cur_fn_ret_xp_;
    // True while emitting `pulse main` (whose C++ signature is forced
    // to `int main(int, char**)` whatever XPhage declares): a bare
    // `return` there is `return 0;`, not `return;` — see emit_return.
    bool cur_fn_is_main_ = false;
    // Every top-level pulse's declared return type, by name. Lets a variable
    // initialised from a call (`atom xs = load(n)`) or from `load(n)?` be
    // given a type, which the Vec/Map/Set method dispatch needs: without it
    // `xs.push(1)` is emitted as a raw `.push(...)` on a std::vector.
    std::unordered_map<std::string, std::string> fn_ret_xp_;
    // XPhage type of an initializer expression when it can be read off a
    // declared signature: `f(...)` is f's return type; `f(...)?` is the
    // Ok/Some payload type of f's (Result-like/Option-like) return enum.
    // Empty when unknown.
    std::string init_type_of(const ASTNode& e);
    // The angle-bracket arguments of a Vec<...>/Map<...>/Set<...>
    // source type string, split at top-level commas and trimmed —
    // the same bracket-depth-aware split cpp_type() performs inline.
    static std::vector<std::string> coll_args(const std::string& t);
    static bool is_float_key(const std::string& t);
    int         xq_counter_ = 0;
    // Which enums `?` accepts is decided by xphage::enum_try_kind (shared with
    // the analyzer's rule and the XIL lowering — see enum_shape.hpp).
    // Type name (forge/realm-qualified) -> methods declared for it
    // via `impl Type { ... }` / `impl Nexus for Type { ... }`,
    // populated by a pre-pass in emit(), before any type is emitted.
    // emit_forge() needs this to declare each method as a real member
    // inside the struct body — without an in-class declaration, the
    // out-of-line `Type::method(...) { ... }` definition emit_impl()
    // produces has no member to attach to and simply fails to
    // compile ("has no member named ..."). This was a real,
    // pre-existing gap: every `impl` block in the language was
    // affected, not something specific to generics — it surfaced
    // while testing a generic bound-check scenario that happened to
    // need a real `impl Nexus for Type`.
    std::unordered_map<std::string, std::vector<const ASTNode*>> impl_methods_;
    // Realm nesting while emitting (emit_realm pushes): lets
    // emit_forge key its method lookup by the qualified name.
    std::vector<std::string> realm_stack_;
    // Every declared forge's field types, keyed "Type::field" ->
    // declared field type string — the AST-backend counterpart of
    // ir_lower.cpp's IRBuilder::known_struct_fields (see its own
    // comment for why this needs to be a pre-pass rather than
    // populated as each ForgeDecl is emitted in document order: code
    // using a field can appear before the forge's own declaration).
    // Consulted by resolve_var_type below to resolve a MemberExpr
    // receiver's type for Vec/Map/Set (and real impl-method) method
    // dispatch in CallExpr.
    std::unordered_map<std::string, std::string> struct_fields_;
    // Field names that collide with an impl method name on the same
    // forge — emitted as `<name>__f` everywhere (see emit() pre-pass).
    std::unordered_set<std::string> colliding_fields_;
    // The MemberExpr currently being emitted AS A CALL'S CALLEE; it names
    // a method, not a field, so it must never get the field rename.
    const ASTNode* callee_member_ = nullptr;
    std::string field_name(const std::string& n);
    // Mirrors SectionDetector::is_pure_literal (xphage_interface) —
    // duplicated locally rather than taking a dependency on that
    // module from here. Used to decide whether a top-level AtomDecl
    // was emitted as a global constant (and must be excluded from
    // the implicit-main body loops below) or is a non-constant
    // top-level initializer that still belongs in main().
    static bool is_pure_literal(const ASTNodePtr& expr);
    static bool is_top_level_const_atom(const ASTNodePtr& n);
    // Top-level shadow with a literal scalar/str initializer is a
    // mutable file-scope global (matching sema/native/LLVM).
    static bool is_top_level_global_shadow(const ASTNodePtr& n);
    // A top-level Block is an "extern wrapper" if it was produced by
    // `extern "ABI" { pulse ... pulse ... }` — i.e. every child (if
    // any) is an ExternDecl. An empty block doesn't count (it isn't
    // produced by this grammar, but treat conservatively as "not").
    static bool is_extern_block(const ASTNode& n);
    std::string indent(int extra = 0) const;
    // ── C++ reserved keyword sanitizer ────────────────────────
    // XPhage allows names like `double`, `float`, `register` etc.
    // Prefix them with xp_ when emitting to C++. `abs` is not a
    // keyword but belongs here all the same: the stdlib math pulse
    // `abs(x: float) -> float` emitted as a global `double abs(double)`
    // collides with macOS libc++'s `std::abs` noexcept specification
    // (injected into the global namespace by <cstdlib>/<cmath>), so
    // every program linking math failed to compile there. Renaming
    // the generated symbol to `xp_abs` keeps the XPhage-level API
    // (`abs(-2.5)`) exactly as documented. An `extern "C"` pulse
    // named abs is NOT renamed (emit_extern and extern call sites
    // deliberately bypass cpp_name) — that really is libc's symbol.
    static const std::unordered_set<std::string>& cpp_reserved();
    std::string cpp_name(const std::string& name);
    // ── Type mapping ───────────────────────────────────────────
    std::string cpp_type(const std::string& xp_type);
    // ── f-string → C++ stream expression ──────────────────────
    // ── f-string interpolation: real lex→parse→emit pipeline ──
    // Each {expr} chunk is re-lexed and re-parsed as a genuine
    // XPhage expression, then emitted through the SAME emit_expr_node()
    // path as every other expression. This guarantees 100% consistency:
    // reserved-keyword sanitization, await, realm paths, bitwise ops,
    // etc. all behave identically inside and outside f-strings.
    std::string lex_and_emit_fstr_expr(const std::string& raw_expr);
    // `parts`: the pre-parsed interpolation expressions (parser's
    // attach_fstring_parts), one per `{...}` in order — used instead of
    // re-lexing the text so every annotation made by earlier passes (numeric
    // types, monomorphization, trait lowering) is seen. Empty/mismatched ->
    // the original text path.
    std::string fstr_part(const std::string& text, const std::vector<ASTNodePtr>* parts, size_t& k);
    std::string emit_fstring(const std::string& raw, const std::vector<ASTNodePtr>* parts = nullptr);
    std::string escape_str(const std::string& s);
    // ── Pulse signature (for forward decls) ───────────────────
    std::string emit_pulse_signature(const ASTNode& n);
    // ── Top-level node dispatch ────────────────────────────────
    std::string emit_node(const ASTNode& n);
    // ── pulse → C++ function ──────────────────────────────────
    std::string emit_pulse(const ASTNode& n);
    // A member written with `pulse` and without a `self` parameter
    // is an associated function (`Type::f()`), not a method: it has
    // no receiver, so it must not get the `const` qualifier real
    // methods carry (see emit_impl). Mirrors sema's is_assoc.
    // (Associated functions are normally lifted to free functions
    // before codegen; this keeps decl/def in agreement regardless.)
    static bool impl_member_is_assoc(const ASTNode& method);
    // ── forge → C++ struct ────────────────────────────────────
    std::string emit_forge(const ASTNode& n);
    // ── enum → tagged-union C++ struct ────────────────────────
    // Same design as the XIL backend's emit_enum_decl (see that
    // function's own comment for why std::variant was chosen over a
    // string-encoded tag+fields struct: zero runtime cost, type-safe,
    // matches how a Rust enum actually compiles) — kept behaviorally
    // identical between the two backends deliberately, since a
    // program using `enum` should produce the same struct shape and
    // the same generated symbol names regardless of --backend.
    std::string emit_enum(const ASTNode& n);
    // ── nexus → abstract C++ struct ───────────────────────────
    std::string emit_nexus(const ASTNode& n);
    // ── extern "ABI" pulse name(params) -> ret  → FFI declaration ──
    // Produces a C++ `extern "ABI" { ret name(params); }` block.
    // No definition is emitted — the symbol is resolved at link
    // time against whatever object/library provides it (a C
    // library, a Rust `cdylib`/`staticlib` exporting functions as
    // `#[no_mangle] extern "C" fn ...`, or any other ABI-compatible
    // binary). The build script / xphage.pkg is responsible for
    // passing the matching `-l<name>` or object file to the linker.
    std::string emit_extern(const ASTNode& n);
    // ── realm Name { decl* } → C++ namespace ──────────────────
    // Maps directly to C++ namespaces — name resolution (Name::x)
    // is handled natively by the C++ compiler, no extra work needed.
    std::string emit_realm(const ASTNode& n);
    // ── use Realm::member / use Realm::* → C++ using ──────────
    std::string emit_use(const ASTNode& n);
    // ── impl Nexus for Forge ──────────────────────────────────
    std::string emit_impl(const ASTNode& n);
    // ── absorb "event" { body } → EventBus handler ────────────
    std::string emit_absorb(const ASTNode& n);
    // ── Block { stmts } ──────────────────────────────────────
    std::string emit_block(const ASTNode& n);
    // ── Capsule block (Lysogen Phase 2) ───────────────────────
    // A scoped block whose first declaration is the arena guard:
    // every exit path runs the guard destructor, so the arena
    // is bulk-released exactly at the capsule boundary.
    std::string emit_capsule(const ASTNode& n);
    // ── Source Map: #line directives ──────────────────────────
    // Emits a `#line N "file"` directive immediately before a
    // statement, when that statement carries real source-location
    // info (span.file non-empty, span.line > 0). This is the
    // mechanism that makes a downstream C++ compiler error (from
    // the generated _gen.cpp) report the *original* XPhage source
    // file and line instead of the generated file's — g++/clang
    // both honor #line natively, so no custom error-translation
    // logic is needed on our side; we just need to emit accurate
    // directives and the C++ compiler does the rest.
    //
    // Nodes synthesized internally (stdlib runtime functions,
    // implicit wrappers, etc.) have no real source position
    // (span.line == 0) and are deliberately skipped — emitting
    // `#line 0` would be actively misleading, and leaving the
    // previous directive in effect for synthesized code is exactly
    // the not-actively-wrong behavior we want (synthesized code
    // "inherits" whatever real location came before it, which is
    // close enough and never less accurate than line 0 would be).
    void emit_line_directive(std::ostringstream& s, const ASTNode& n);
    // ── Statement dispatch ────────────────────────────────────
    std::string emit_stmt(const ASTNode& n);
    // ── Variable declarations ─────────────────────────────────
    std::string emit_var_decl(const ASTNode& n, bool is_const);
    // atom (lo, hi) = min_max(numbers) — evaluate the initializer
    // once into a hidden temp (so a side-effecting initializer, e.g.
    // a function call, only runs once), then bind each name via
    // std::get<N>(temp). Uses a real C++ statement sequence (not
    // structured bindings — `auto [lo, hi] = ...` — since this
    // backend's statement-emission model produces a single string per
    // statement and structured bindings can't easily be threaded
    // through the same "is this atom or shadow" const-handling
    // emit_var_decl already does; a temp + individual std::get bindings
    // achieves the identical result and stays consistent with how
    // every other declaration form in this file is emitted).
    std::string emit_tuple_destructure(const ASTNode& n);
    std::string emit_const_decl(const ASTNode& n);
    std::string emit_flux_decl(const ASTNode& n);
    // Forward declaration for a module/realm flux global, emitted
    // before the Types section so forge field defaults (and the
    // closures in them, which resolve globals live) can name it
    // while its definition stays deferred. Empty when the flux
    // has no declared type to declare.
    std::string emit_flux_extern_decl(const ASTNode& n);
    // ── beam → std::cout ─────────────────────────────────────
    std::string emit_beam(const ASTNode& n);
    // ── bypass → std::system ─────────────────────────────────
    std::string emit_bypass(const ASTNode& n);
    // ── quantum → std::thread ────────────────────────────────
    std::string emit_quantum(const ASTNode& n);
    // ── scan → std::cin ───────────────────────────────────────
    std::string emit_scan(const ASTNode& n);
    // ── chronos → std::this_thread::sleep_for ────────────────
    std::string emit_chronos(const ASTNode& n);
    // ── if / elif / else ─────────────────────────────────────
    std::string emit_if(const ASTNode& n);
    // ── while ────────────────────────────────────────────────
    std::string emit_while(const ASTNode& n);
    // ── for var in iterable ───────────────────────────────────
    std::string emit_for(const ASTNode& n);
    // ── return ────────────────────────────────────────────────
    std::string emit_return(const ASTNode& n);
    // ── probe → if/else chain ────────────────────────────────
    std::string emit_probe(const ASTNode& n);
    // ── emit → EventBus::global().emit(...) ───────────────────
    std::string emit_emit(const ASTNode& n);
    // ── vortex → try/catch ───────────────────────────────────
    std::string emit_vortex(const ASTNode& n);
    // ── yield → co_yield (requires coroutine support) ────────
    std::string emit_yield(const ASTNode& n);
    // A named pulse used as a closure value. Plain/realm pulses
    // convert from their function pointer; an associated function
    // is a C++ member function, so it gets a forwarding lambda.
    std::string emit_pulse_value(const ASTNode& n);
    // Call through a closure value, with the empty-closure guard:
    // a default-constructed closure (bare `return`, forge field
    // default) panics with a named message instead of throwing
    // std::bad_function_call. The callee is evaluated once.
    std::string emit_closure_call(const std::string& callee_expr,
                                  const std::vector<std::string>& args);
    // ── Expression emission ───────────────────────────────────
    std::string emit_expr(const ASTNodePtr& n);
    std::string emit_expr_node(const ASTNode& n);
    std::string sanitize_id(const std::string& s);
};

} // namespace xphage::codegen_transpiler
