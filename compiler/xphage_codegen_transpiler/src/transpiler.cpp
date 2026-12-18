// ============================================================
// XPhage AST-based C++17 Transpiler
// Phase 1-3: Full AST visitor, production-quality output
// AeonCoreX Lab
// ============================================================
#include "../include/codegen_transpiler.hpp"
#include <xphage/enum_shape.hpp>
#include <xphage/fn_type.hpp>
#include "xphage/version.hpp"
#include "xphage/ast.hpp"
#include "../../xphage_lexer/include/lexer.hpp"
#include "../../xphage_parse/include/parser.hpp"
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
    explicit ASTTranspiler(const TranspilerConfig& cfg) : cfg_(cfg) {}

    std::string emit(const Program& prog) {
        // Collect ~link imports first
        for (auto& n : prog) {
            if (n && n->kind == NodeKind::LinkStmt) {
                imports_.insert(n->value);
            }
        }

        // Collect extern function signatures — specifically, which
        // parameters/return values are `str`, since extern "C"
        // functions cannot use std::string directly (it has no
        // defined C ABI). Call sites need this to know where to
        // insert .c_str() / wrap a returned const char* back into
        // std::string. See emit_extern() and the CallExpr case in
        // emit_expr() for how this gets used.
        auto register_extern = [&](const ASTNodePtr& n) {
            if (!n || n->kind != NodeKind::ExternDecl) return;
            std::vector<bool> str_params;
            for (auto& p : n->children) {
                if (p && p->kind == NodeKind::FieldDecl) str_params.push_back(p->extra == "str");
            }
            extern_str_params_[n->value] = std::move(str_params);
            std::vector<bool> closure_params;
            for (auto& p : n->children) {
                if (p && p->kind == NodeKind::FieldDecl)
                    closure_params.push_back(
                        fntype::is_c_callback_type(p->extra));
            }
            extern_closure_params_[n->value] = std::move(closure_params);
            if (n->extra2 == "str") extern_str_return_.insert(n->value);
        };
        for (auto& n : prog) {
            if (!n) continue;
            if (n->kind == NodeKind::ExternDecl) {
                register_extern(n);
            } else if (n->kind == NodeKind::Block && is_extern_block(*n)) {
                for (auto& c : n->children) register_extern(c);
            }
        }

        // Pre-pass: record every `enum Name { ... }` declaration
        // (walking into realms too) before any expression emission
        // happens — see enum_decls_'s own comment for why.
        std::function<void(const ASTNodePtr&, const std::string&)> collect_enum;
        collect_enum = [&](const ASTNodePtr& n, const std::string& prefix) {
            if (!n) return;
            if (n->kind == NodeKind::EnumDecl && !n->value.empty()) {
                // Qualified key first (Geo::Shape vs Physics::Shape
                // are different enums); bare alias first-wins for
                // unqualified references inside the realm.
                enum_decls_[prefix + n->value] = n.get();
                if (!enum_decls_.count(n->value))
                    enum_decls_[n->value] = n.get();
            }
            if ((n->kind == NodeKind::FluxDecl || n->kind == NodeKind::ConstDecl ||
                 n->kind == NodeKind::AtomDecl || n->kind == NodeKind::ShadowDecl ||
                 n->kind == NodeKind::GlobalDecl) && !n->value.empty()) {
                std::string gt = n->kind == NodeKind::GlobalDecl
                                     ? std::string("str") : n->extra;
                if (!gt.empty()) {
                    global_types_[prefix + n->value] = strip_ownership(gt);
                    if (!global_types_.count(n->value))
                        global_types_[n->value] = strip_ownership(gt);
                }
                if (n->kind == NodeKind::FluxDecl) {
                    flux_vars_.insert(prefix + n->value);
                    flux_vars_.insert(n->value);
                }
            }
            if ((n->kind == NodeKind::PulseDecl || n->kind == NodeKind::AsyncPulseDecl) &&
                !n->value.empty() && !n->extra2.empty()) {
                fn_ret_xp_[prefix + n->value] = n->extra2;
                if (!fn_ret_xp_.count(n->value))
                    fn_ret_xp_[n->value] = n->extra2;
            }
            std::string child_prefix = prefix;
            if (n->kind == NodeKind::RealmDecl && !n->value.empty())
                child_prefix = prefix + n->value + "::";
            for (auto& c : n->children) collect_enum(c, child_prefix);
        };
        for (auto& n : prog) collect_enum(n, "");

        // Pre-pass: record every `impl Type { ... }` / `impl Nexus
        // for Type { ... }` block's methods, keyed by the receiver
        // type name (n->extra — see parse_impl_decl) — needed by
        // emit_forge() so it can declare each method as a real struct
        // member before emit_impl()'s out-of-line definitions try to
        // attach to it. Also walks into realms.
        std::function<void(const ASTNodePtr&, const std::string&)> collect_impl_methods;
        collect_impl_methods = [&](const ASTNodePtr& n, const std::string& prefix) {
            if (!n) return;
            if (n->kind == NodeKind::ImplDecl && !n->extra.empty()) {
                // Key by the realm-qualified receiver: `impl Vec2`
                // inside Geo and inside Physics are different
                // method tables, and `impl Geo::Vec2` written
                // outside the realm must attach to Geo's forge
                // (previously keyed "Geo::Vec2" while emit_forge
                // looked up bare "Vec2", so the method was never
                // declared in the struct and C++ rejected it).
                std::string recv = n->extra;
                if (recv.find("::") == std::string::npos)
                    recv = prefix + recv;
                for (auto& method : n->children) {
                    if (method) impl_methods_[recv].push_back(method.get());
                }
            }
            std::string child_prefix = prefix;
            if (n->kind == NodeKind::RealmDecl && !n->value.empty())
                child_prefix = prefix + n->value + "::";
            for (auto& c : n->children) collect_impl_methods(c, child_prefix);
        };
        for (auto& n : prog) collect_impl_methods(n, "");

        // Pre-pass: record every `forge Type { field: FieldType, ...
        // }` declaration's field types into struct_fields_ — see its
        // own comment above for why.
        std::function<void(const ASTNodePtr&, const std::string&)> collect_struct_fields;
        collect_struct_fields = [&](const ASTNodePtr& n, const std::string& prefix) {
            if (!n) return;
            if (n->kind == NodeKind::ForgeDecl && !n->value.empty()) {
                for (auto& field : n->children) {
                    if (field && field->kind == NodeKind::FieldDecl &&
                        !field->value.empty() && !field->extra.empty()) {
                        struct_fields_[prefix + n->value + "::" + field->value] = field->extra;
                        std::string bare_key = n->value + "::" + field->value;
                        if (!struct_fields_.count(bare_key))
                            struct_fields_[bare_key] = field->extra;
                    }
                }
            }
            std::string child_prefix = prefix;
            if (n->kind == NodeKind::RealmDecl && !n->value.empty())
                child_prefix = prefix + n->value + "::";
            for (auto& c : n->children) collect_struct_fields(c, child_prefix);
        };
        for (auto& n : prog) collect_struct_fields(n, "");

        // Pre-pass: a C++ struct cannot have a data member and a member
        // function with the same name, but XPhage allows both (the
        // language book's own nexus example has `forge Dog { name: str }`
        // together with a method `name()`). For every forge whose field
        // name is also the name of one of its impl methods, that field
        // name is recorded in colliding_fields_ and EVERY forge field of
        // that name is emitted as `<name>__f` (declaration, spawn
        // initializer, and member access alike — see field_name()).
        // Renaming per NAME rather than per type keeps the rewrite
        // consistent at access sites that do not know the receiver's
        // type; method-call callees are never renamed (callee_member_).
        {
            auto bare = [](std::string t) {
                size_t lt = t.find('<');
                if (lt != std::string::npos) t = t.substr(0, lt);
                size_t cc = t.rfind("::");
                return cc == std::string::npos ? t : t.substr(cc + 2);
            };
            std::unordered_map<std::string, std::unordered_set<std::string>> forge_fields;
            std::function<void(const ASTNodePtr&)> gather;
            gather = [&](const ASTNodePtr& n) {
                if (!n) return;
                if (n->kind == NodeKind::ForgeDecl && !n->value.empty())
                    for (auto& f : n->children)
                        if (f && f->kind == NodeKind::FieldDecl) forge_fields[bare(n->value)].insert(f->value);
                for (auto& c : n->children) gather(c);
            };
            for (auto& n : prog) gather(n);
            for (auto& [recv, methods] : impl_methods_) {
                auto fit = forge_fields.find(bare(recv));
                if (fit == forge_fields.end()) continue;
                for (auto* m : methods)
                    if (m && fit->second.count(m->value)) colliding_fields_.insert(m->value);
            }
        }

        std::ostringstream hdr;
        hdr << "// ─────────────────────────────────────────────\n";
        hdr << "// Generated by XPhage Transpiler v" << xphage::VERSION << "\n";
        hdr << "// https://github.com/xphage-lang/XPhage\n";
        hdr << "// ─────────────────────────────────────────────\n";
        hdr << "#include <iostream>\n";
        hdr << "#include <string>\n";
        hdr << "#include <vector>\n";
        hdr << "#include <set>\n";
        hdr << "#include <map>\n";
        hdr << "#include <thread>\n";
        hdr << "#include <chrono>\n";
        hdr << "#include <cstdlib>\n";
        hdr << "#include <functional>\n";
        hdr << "#include <memory>\n";
        hdr << "#include <unordered_map>\n";
        hdr << "#include <future>\n";
        hdr << "#include <mutex>\n";
        hdr << "#include <optional>\n";
        hdr << "#include <stdexcept>\n";
        hdr << "#include <sstream>\n";
        hdr << "#include <filesystem>\n";
        hdr << "#include <type_traits>\n";
        hdr << "#include <variant>\n";
        hdr << "#include <tuple>\n";
        // Program-argument capture: the generated main() (explicit
        // or implicit) receives argc/argv and hands them to the
        // xprt runtime before any user code runs, so the os
        // module's os_argc/os_arg/os_args read the same values on
        // every backend. Declared here (not via xprt.h) because
        // generated code does not include the runtime header.
        hdr << "extern \"C\" void xprt_args_init(int argc, char** argv);\n";
        hdr << R"XP_CAPSULE_GUARD(
// -- capsule guard (Lysogen Phase 2): entering a `capsule` block
// pushes an arena; leaving it by any path (fallthrough, break,
// continue, return, exception) bulk-releases it. Aggregate
// values on this backend are C++ values freed deterministically
// at scope exit; xprt allocations made inside (closure boxes)
// are arena-backed exactly as on the native backends.
extern "C" void xprt_capsule_enter(void);
extern "C" void xprt_capsule_exit(void);
struct _xp_capsule_guard {
    _xp_capsule_guard() { xprt_capsule_enter(); }
    ~_xp_capsule_guard() { xprt_capsule_exit(); }
    _xp_capsule_guard(const _xp_capsule_guard&) = delete;
    _xp_capsule_guard& operator=(const _xp_capsule_guard&) = delete;
};
)XP_CAPSULE_GUARD";
        hdr << R"XP_TASK_BOX(
// -- task closure box: the C ABI of a `pulse() -> int` value crossing
// an extern "C" boundary (task_spawn / task_with_lock). The box is
// { int64 (*fn)(void* env), void* env }, refcounted like every
// closure box (xprt_env_alloc header); the env holds the
// std::function and its destructor runs when the last release
// frees it. The callee retains the box if it keeps it (spawn
// does, releasing after the task finishes). An empty closure
// becomes nullptr, which the xprt task primitives panic on by name.
#include <new>
extern "C" void* xprt_env_alloc(long long bytes);
extern "C" void* xprt_env_alloc_dtor(long long bytes, void (*dtor)(void*));
static long long _xp_task_trampoline(void* env) {
    return (*(std::function<long long()>*)env)();
}
static void _xp_task_env_dtor(void* env) {
    ((std::function<long long()>*)env)->~function();
}
static void* _xp_task_box(std::function<long long()> f) {
    if (!f) return nullptr;
    void* env = xprt_env_alloc_dtor(
        (long long)sizeof(std::function<long long()>), &_xp_task_env_dtor);
    new (env) std::function<long long()>(std::move(f));
    void** box = (void**)xprt_env_alloc(16);
    box[0] = (void*)&_xp_task_trampoline;
    box[1] = env;
    return box;
}
)XP_TASK_BOX";

        // stdlib link headers (unconditional: generated Vec/Map/Set
        // code needs <algorithm> regardless of which modules are
        // ~link'd; these used to be gated on the collections link,
        // back when collections was a transpiler-emitted runtime)
        hdr << "#include <vector>\n";
        hdr << "#include <sstream>\n";
        hdr << "#include <algorithm>\n";
        if (imports_.count("net") || imports_.count("ether")) {
            hdr << "// net stdlib: XPhage source over xprt_net_* primitives in libxprt (ws2_32 added by the link step on Windows)\n";
        }
        if (imports_.count("crypt")) {
            hdr << "// crypt stdlib: XPhage source over xprt_crypt_* primitives in libxprt (OpenSSL EVP loaded at runtime, no -lssl/-lcrypto link)\n";
        }
        hdr << "\n";

        // ── Stdlib runtime implementations ────────────────────
        // Real C++ bodies for the highest-value subset of each
        // resolved stdlib module's declared functions. Anything not
        // covered here still gets a clean forward declaration (see
        // the "Forward declarations" section below) so it links
        // against a future runtime addition rather than silently
        // doing nothing — calling an unimplemented stdlib function
        // today is a linker error, not a wrong answer.
        // (The io module is written in XPhage now -- library/io/io.xh
        // over extern "C" primitives in xprt -- so there is no io
        // runtime block here any more, exactly as for string/math.
        // Seeding/emitting its names here as well made programs that
        // never ~link "io" link against this block instead of
        // failing analysis.)
        // (The collections module is written in XPhage now --
        // library/collections/collections.xh, generic helpers over
        // the builtin Vec/Map/Set types -- so there is no collections
        // runtime block here any more, exactly as for io/string/math.
        // The Phase-1-5 string-handle runtime that used to be emitted
        // here is gone; its names are no longer declared anywhere.)
        hdr << "\n";

        hdr << xp_containers_preamble() << "\n";

        // Flux<T> runtime (Phase 2)
        hdr << "// ── Flux<T> reactive state ─────────────────\n";
        hdr << "template<typename T>\nclass Flux {\n"
            << "public:\n"
            << "  T value;\n"
            << "  std::vector<std::function<void(const T&)>> observers;\n"
            << "  Flux() = default;\n"
            << "  explicit Flux(T v) : value(std::move(v)) {}\n"
            << "  Flux& operator=(T v) { value = std::move(v); notify(); return *this; }\n"
            << "  operator const T&() const { return value; }\n"
            << "  void subscribe(std::function<void(const T&)> cb) { observers.push_back(cb); }\n"
            << "  void notify() { for(auto& cb: observers) cb(value); }\n"
            << "  bool operator==(const T& o) const { return value == o; }\n"
            << "  bool operator!=(const T& o) const { return value != o; }\n"
            << "  friend bool operator==(const T& o,const Flux& f){return f.value==o;}\n"
            << "  friend std::ostream& operator<<(std::ostream& os,const Flux& f){return os<<f.value;}\n"
            << "};\n\n";

        // EventBus runtime (Phase 2)
        hdr << "// ── EventBus emit/absorb ──────────────────────\n";
        hdr << "class EventBus {\n"
            << "public:\n"
            << "  using Handler = std::function<void(const std::unordered_map<std::string,std::string>&)>;\n"
            << "  static EventBus& global() { static EventBus eb; return eb; }\n"
            << "  void emit(const std::string& e, std::unordered_map<std::string,std::string> d={})\n"
            << "    { auto it=handlers.find(e); if(it!=handlers.end()) for(auto& h:it->second) h(d); }\n"
            << "  void on(const std::string& e, Handler h) { handlers[e].push_back(h); }\n"
            << "private:\n"
            << "  std::unordered_map<std::string,std::vector<Handler>> handlers;\n"
            << "};\n\n"
            << "// ── F-string expression helper ────────────────\n"
            << "inline std::string _xp_utf8(char32_t c);  // defined with the other char helpers below\n"
            << "template<typename T>\n"
            << "static std::string _xp_to_str_(T&& v) {\n"
            << "    using _DT = std::decay_t<T>;\n"
            << "    std::ostringstream _s;\n"
            << "    if constexpr (std::is_same_v<_DT, bool>) {\n"
            << "        _s << (v ? \"true\" : \"false\");\n"
            << "    } else if constexpr (std::is_same_v<_DT, char32_t>) {\n"
            << "        _s << _xp_utf8(v);\n"
            << "    } else if constexpr (std::is_integral_v<_DT> && sizeof(_DT) == 1) {\n"
            << "        _s << (int)v;\n"
            << "    } else { _s << v; }\n"
            << "    return _s.str();\n"
            << "}\n\n"
            << "// -- panic: print `panic: <msg>` to stderr and exit with status 101. Always\n"
            << "// available (no ~link). Used by unwrap/expect in the core module.\n"
            << "[[noreturn]] static void panic(const std::string& msg) { std::cerr << \"panic: \" << msg << std::endl; std::exit(101); }\n\n"
            << "// -- beam shows a bool as true/false (language book), never 1/0.\n"
            << "inline const char* _xp_show(bool b) { return b ? \"true\" : \"false\"; }\n"
            << "template <class T> inline const T& _xp_show(const T& v) { return v; }\n\n"
            << "\n"
            << "// -- sized numeric helpers (see compiler/xphage_sema/include/numeric_types.hpp) --\n"
            << "#include <cstdint>\n"
            << "#include <cmath>\n"
            << "#include <limits>\n"
            << "#include <type_traits>\n"
            << "// float -> integer: truncate toward zero, saturate at the type's range, NaN -> 0\n"
            << "template <class T> inline T _xp_f2i(double v) {\n"
            << "    if (v != v) return 0;\n"
            << "    constexpr double lo = (double)std::numeric_limits<T>::min();\n"
            << "    constexpr double hi = (double)std::numeric_limits<T>::max();\n"
            << "    if (v <= lo) return std::numeric_limits<T>::min();\n"
            << "    if (v >= hi) return std::numeric_limits<T>::max();\n"
            << "    return static_cast<T>(v);\n"
            << "}\n"
            << "// integer division/remainder by zero panics (exit 101) on every backend;\n"
            << "// INT_MIN / -1 panics as division overflow instead of trapping (SIGFPE).\n"
            << "// Float division keeps IEEE semantics (inf/NaN), as on LLVM/native.\n"
            << "template <class T> inline T _xp_idiv(T a, T b) {\n"
            << "    if (b == 0) panic(\"division by zero\");\n"
            << "    if constexpr (std::is_signed_v<T>)\n"
            << "        if (a == std::numeric_limits<T>::min() && b == T(-1)) panic(\"division overflow\");\n"
            << "    return static_cast<T>(a / b);\n"
            << "}\n"
            << "template <class T> inline T _xp_imod(T a, T b) {\n"
            << "    if (b == 0) panic(\"division by zero\");\n"
            << "    if constexpr (std::is_signed_v<T>)\n"
            << "        if (a == std::numeric_limits<T>::min() && b == T(-1)) panic(\"division overflow\");\n"
            << "    return static_cast<T>(a % b);\n"
            << "}\n"
            << "template <class A, class B> inline auto _xp_div(A a, B b) {\n"
            << "    if constexpr (std::is_floating_point_v<A> || std::is_floating_point_v<B>) return a / b;\n"
            << "    else return _xp_idiv<decltype(a / b)>(a, b);\n"
            << "}\n"
            << "template <class A, class B> inline auto _xp_mod(A a, B b) {\n"
            << "    if constexpr (std::is_floating_point_v<A> || std::is_floating_point_v<B>) return std::fmod(a, b);\n"
            << "    else return _xp_imod<decltype(a % b)>(a, b);\n"
            << "}\n"
            << "// shifts mask the count to the type's width; << goes through the unsigned type (no UB)\n"
            << "template <class T> inline T _xp_shl(T a, long long n) {\n"
            << "    using U = std::make_unsigned_t<T>;\n"
            << "    return static_cast<T>(static_cast<U>(static_cast<U>(a) << (n & (long long)(sizeof(T) * 8 - 1))));\n"
            << "}\n"
            << "template <class T> inline T _xp_shr(T a, long long n) {\n"
            << "    return static_cast<T>(a >> (n & (long long)(sizeof(T) * 8 - 1)));\n"
            << "}\n"
            << "// 8-bit integers are numbers, not characters, when shown\n"
            << "inline int _xp_show(int8_t v)  { return v; }\n"
            << "inline int _xp_show(uint8_t v) { return v; }\n"
            << "\n"
            << "// -- char (a Unicode scalar value) and the str primitives -------------------\n"
            << "inline void _xp_utf8_append(std::string& s, uint32_t cp) {\n"
            << "    if (cp < 0x80) s += (char)cp;\n"
            << "    else if (cp < 0x800)   { s += (char)(0xC0 | (cp >> 6));  s += (char)(0x80 | (cp & 0x3F)); }\n"
            << "    else if (cp < 0x10000) { s += (char)(0xE0 | (cp >> 12)); s += (char)(0x80 | ((cp >> 6) & 0x3F)); s += (char)(0x80 | (cp & 0x3F)); }\n"
            << "    else { s += (char)(0xF0 | (cp >> 18)); s += (char)(0x80 | ((cp >> 12) & 0x3F)); s += (char)(0x80 | ((cp >> 6) & 0x3F)); s += (char)(0x80 | (cp & 0x3F)); }\n"
            << "}\n"
            << "inline std::string _xp_utf8(char32_t c) { std::string s; _xp_utf8_append(s, (uint32_t)c); return s; }\n"
            << "inline std::string _xp_show(char32_t v) { return _xp_utf8(v); }\n"
            << "// integer -> char: anything that is not a Unicode scalar value becomes U+FFFD\n"
            << "inline char32_t _xp_to_char(uint64_t v) {\n"
            << "    if (v > 0x10FFFF || (v >= 0xD800 && v <= 0xDFFF)) return 0xFFFD;\n"
            << "    return (char32_t)v;\n"
            << "}\n"
            << "[[noreturn]] inline void _xp_str_oob(const char* what, long long i, size_t n) {\n"
            << "    std::cerr << \"panic: str.\" << what << \": index \" << i << \" out of range (len \" << n << \")\" << std::endl;\n"
            << "    std::exit(101);\n"
            << "}\n"
            << "// length in bytes of the UTF-8 sequence that starts with byte b (1 for an invalid lead byte)\n"
            << "inline int _xp_utf8_len(unsigned char b) { return b < 0x80 ? 1 : (b >> 5) == 6 ? 2 : (b >> 4) == 14 ? 3 : (b >> 3) == 30 ? 4 : 1; }\n"
            << "inline long long xp_str_len(const std::string& s) { return (long long)s.size(); }\n"
            << "inline uint8_t xp_str_byte_at(const std::string& s, long long i) {\n"
            << "    if (i < 0 || (size_t)i >= s.size()) _xp_str_oob(\"byte_at\", i, s.size());\n"
            << "    return (uint8_t)s[(size_t)i];\n"
            << "}\n"
            << "inline long long xp_str_char_len_at(const std::string& s, long long i) {\n"
            << "    if (i < 0 || (size_t)i >= s.size()) _xp_str_oob(\"char_len_at\", i, s.size());\n"
            << "    int n = _xp_utf8_len((unsigned char)s[(size_t)i]);\n"
            << "    return (size_t)i + n <= s.size() ? n : 1;\n"
            << "}\n"
            << "inline char32_t xp_str_char_at(const std::string& s, long long i) {\n"
            << "    if (i < 0 || (size_t)i >= s.size()) _xp_str_oob(\"char_at\", i, s.size());\n"
            << "    unsigned char b0 = (unsigned char)s[(size_t)i];\n"
            << "    int n = _xp_utf8_len(b0);\n"
            << "    if (n == 1) return b0 < 0x80 ? (char32_t)b0 : (char32_t)0xFFFD;\n"
            << "    if ((size_t)i + n > s.size()) return 0xFFFD;\n"
            << "    uint32_t cp = n == 2 ? (b0 & 0x1F) : n == 3 ? (b0 & 0x0F) : (b0 & 0x07);\n"
            << "    for (int k = 1; k < n; k++) {\n"
            << "        unsigned char c = (unsigned char)s[(size_t)i + k];\n"
            << "        if ((c & 0xC0) != 0x80) return 0xFFFD;\n"
            << "        cp = (cp << 6) | (c & 0x3F);\n"
            << "    }\n"
            << "    static const uint32_t kMin[5] = {0, 0, 0x80, 0x800, 0x10000};\n"
            << "    if (cp < kMin[n] || cp > 0x10FFFF || (cp >= 0xD800 && cp <= 0xDFFF)) return 0xFFFD;\n"
            << "    return (char32_t)cp;\n"
            << "}\n"
            << "inline std::string xp_str_slice(const std::string& s, long long a, long long b) {\n"
            << "    if (a < 0 || b < a || (size_t)b > s.size()) _xp_str_oob(\"slice\", a < 0 || b < a ? a : b, s.size());\n"
            << "    return s.substr((size_t)a, (size_t)(b - a));\n"
            << "}\n"
            << "\n"
            << "\n"
            << "\n";

        // Global variables section
        std::ostringstream globals;
        for (auto& n : prog) {
            if (!n) continue;
            if (n->kind == NodeKind::GlobalDecl) {
                globals << "static std::string " << cpp_name(n->value) << " = "
                        << emit_expr(n->children.empty() ? nullptr : n->children[0])
                        << ";\n";
            }
            if (n->kind == NodeKind::ConstDecl) {
                std::string cname = cpp_name(n->value);
                globals << "#ifdef " << cname << "\n#undef " << cname << "\n#endif\n";
                globals << "static " << emit_const_decl(*n) << "\n";
                if (!n->extra.empty()) var_types_[n->value] = strip_ownership(n->extra);
            }
            if (is_top_level_global_shadow(n)) {
                globals << "static " << cpp_type(n->extra) << " " << cpp_name(n->value);
                if (!n->children.empty() && n->children[0])
                    globals << " = " << emit_expr(n->children[0]);
                globals << ";\n";
                var_types_[n->value] = strip_ownership(n->extra);
            }
            // FluxDecl is deferred (see below): an aggregate flux
            // (`flux items: Vec<int> = spawn Vec<int> {}` or a forge
            // value) needs the forge/container types and pulse
            // forward declarations emitted first — emitting it here,
            // before the Types section, produced "‘Bag’ was not
            // declared" and a capture-default lambda at file scope.
            // `atom NAME: type = literal` at module/top level (not
            // inside any function) is a module-level constant — e.g.
            // the stdlib's `atom PI: float = 3.14159...` in math.xh.
            // This must become a real file-scope C++ constant using
            // its declared type, not the GlobalDecl path's hardcoded
            // std::string, and not a local variable inside whatever
            // function happens to be emitted (which is what would
            // otherwise happen, since plain `atom` is normally a
            // local-variable construct).
            //
            // Critical guard: only pure-literal initializers qualify.
            // `atom result = add(mul(6,7), 0)` calls user functions
            // that are only visible inside main() — SectionDetector
            // classifies that as Execution (so it's emitted inside
            // top_stmts further below), and it must NOT also be
            // emitted here as a global, or the global initializer
            // runs before any function is in scope (in the case of
            // forward-referenced functions) and we'd get a duplicate
            // declaration besides.
            if (is_top_level_const_atom(n)) {
                std::string type = n->extra.empty() ? "auto" : cpp_type(n->extra);
                std::string cname = cpp_name(n->value);
                // Defend against a name collision with a C/C++
                // standard-library macro (NAN, INF/HUGE_VAL-style
                // macros, EOF, errno, etc.) — these are textual
                // substitutions that happen before the compiler ever
                // sees our identifier, so even a perfectly legal
                // name like the stdlib's `atom NAN: float = ...`
                // would otherwise expand into nonsense. #undef-ing
                // any same-named macro immediately before our
                // declaration is safe: it only affects this
                // translation unit, after all real engine headers
                // have already been included.
                globals << "#ifdef " << cname << "\n";
                globals << "#undef " << cname << "\n";
                globals << "#endif\n";
                globals << "static const " << type << " " << cname;
                if (!n->children.empty() && n->children[0])
                    globals << " = " << emit_expr(n->children[0]);
                globals << ";\n";
            }
        }
        if (globals.str().size() > 0) {
            hdr << "// ── Global variables ─────────────────────────\n";
            hdr << globals.str() << "\n";
        }

        // ── Types (forge/nexus/realm/enum) FIRST — must exist before
        // any forward declaration / pulse signature references them ──
        std::ostringstream types_sec;
        // Forward-declare every top-level forge/enum first. A forge's
        // member-function DECLARATIONS (generated from its impl blocks) can
        // name a type defined later in the file — e.g. `Result__int__str
        // withdraw(...)` where the monomorphized enum is emitted after the
        // struct. A declaration only needs the name, not the definition, so
        // this removes the ordering constraint entirely (the definitions
        // stay in source order; anything that needs a COMPLETE type is a
        // by-value field, which the monomorphizer already emits in
        // dependency order).
        {
            std::ostringstream fwd;
            for (auto& n : prog) {
                if (!n || n->value.empty()) continue;
                if (n->kind == NodeKind::ForgeDecl || n->kind == NodeKind::EnumDecl)
                    fwd << "struct " << cpp_name(n->value) << ";\n";
            }
            if (fwd.str().size() > 0) types_sec << fwd.str() << "\n";
        }
        {
            // Flux globals are DEFINED after the Types section
            // (their initializers may need forge types / pulse
            // signatures), but a forge field default may name one
            // — `f: pulse(int) -> int = |x| x + counter` resolves
            // the live global inside the closure — so declare them
            // here, after the forge forward declarations their
            // Flux<T> type may name. The definition below therefore
            // has external linkage (no `static`).
            std::ostringstream flux_fwd;
            for (auto& n : prog) {
                if (!n || n->kind != NodeKind::FluxDecl) continue;
                flux_fwd << emit_flux_extern_decl(*n);
            }
            if (flux_fwd.str().size() > 0) types_sec << flux_fwd.str() << "\n";
        }
        {
            // Extern (FFI) declarations BEFORE type definitions:
            // realm pulse bodies are emitted with the types and
            // may call externs (stdlib sqrt/log/... from a
            // file-scope realm main), so the declarations must
            // precede them. Signatures name scalar/str types or
            // forward-declared forges, which a declaration needs
            // only by name.
            std::ostringstream extern_fwd;
            for (auto& n : prog) {
                if (!n) continue;
                if (n->kind == NodeKind::ExternDecl) {
                    extern_fwd << emit_extern(*n) << "\n";
                } else if (n->kind == NodeKind::Block && is_extern_block(*n)) {
                    for (auto& c : n->children) {
                        if (c && c->kind == NodeKind::ExternDecl)
                            extern_fwd << emit_extern(*c) << "\n";
                    }
                }
            }
            if (extern_fwd.str().size() > 0)
                types_sec << extern_fwd.str() << "\n";
        }
        {
            // Definitions in DEPENDENCY order, not raw source order.
            // The forward declarations above only remove the ordering
            // constraint for DECLARATIONS naming a type (the case the
            // comment there describes); a by-value FIELD still needs the
            // field type's complete definition first, and source order
            // does not guarantee that — `forge WithLvl { lvl: Level }`
            // written before `enum Level` failed with "'Level' was not
            // declared" / incomplete-type errors even though the same
            // program in the other order compiled. Stable topological
            // emission: among declarations whose by-value dependencies
            // are all emitted, original relative order is preserved, so
            // output for programs that already worked is unchanged.
            // Nexus/realm declarations embed no by-value type and are
            // never dependency targets here; they keep their positions
            // relative to the ready set. A by-value cycle has no valid
            // order (and no finite C++ layout); any remainder is emitted
            // in source order and reported by the C++ compiler, as before.
            auto bare_type_name = [](std::string t) {
                for (;;) {
                    if (t.compare(0, 8, "mut_ref ") == 0)     t = t.substr(8);
                    else if (t.compare(0, 4, "ref ") == 0)    t = t.substr(4);
                    else if (t.compare(0, 4, "own ") == 0)    t = t.substr(4);
                    else break;
                }
                size_t lt = t.find('<');
                if (lt != std::string::npos) t = t.substr(0, lt);
                size_t cc = t.rfind("::");
                if (cc != std::string::npos) t = t.substr(cc + 2);
                while (!t.empty() && t.front() == ' ') t.erase(t.begin());
                while (!t.empty() && t.back() == ' ') t.pop_back();
                return t;
            };
            std::vector<const ASTNode*> type_nodes;
            std::unordered_set<std::string> type_names;
            for (auto& n : prog) {
                if (!n) continue;
                if (n->kind == NodeKind::ForgeDecl || n->kind == NodeKind::NexusDecl ||
                    n->kind == NodeKind::RealmDecl || n->kind == NodeKind::EnumDecl) {
                    type_nodes.push_back(n.get());
                    if ((n->kind == NodeKind::ForgeDecl || n->kind == NodeKind::EnumDecl) &&
                        !n->value.empty())
                        type_names.insert(n->value);
                }
            }
            auto deps_of = [&](const ASTNode& n) {
                std::vector<std::string> deps;
                // Scan the whole type string for declared type names:
                // a field `pulse(Foo) -> Foo` or `Vec<Foo>` depends on
                // Foo just as a plain `Foo` field does.
                auto scan = [&](const std::string& t) {
                    size_t i = 0;
                    while (i < t.size()) {
                        if (!(std::isalnum((unsigned char)t[i]) || t[i] == '_')) { i++; continue; }
                        size_t j = i;
                        while (j < t.size() &&
                               (std::isalnum((unsigned char)t[j]) || t[j] == '_')) j++;
                        std::string w = t.substr(i, j - i);
                        if (w != n.value && type_names.count(w)) deps.push_back(w);
                        i = j;
                    }
                };
                if (n.kind == NodeKind::ForgeDecl) {
                    for (auto& f : n.children)
                        if (f && f->kind == NodeKind::FieldDecl) scan(f->extra);
                } else if (n.kind == NodeKind::EnumDecl) {
                    for (auto& v : n.children) {
                        if (!v || v->kind != NodeKind::EnumVariant) continue;
                        for (auto& p : v->children)
                            if (p) scan(p->extra);
                    }
                }
                return deps;
            };
            std::vector<std::vector<std::string>> deps(type_nodes.size());
            for (size_t i = 0; i < type_nodes.size(); i++) deps[i] = deps_of(*type_nodes[i]);
            std::unordered_set<std::string> emitted_names;
            std::vector<bool> done(type_nodes.size(), false);
            size_t remaining = type_nodes.size();
            while (remaining > 0) {
                bool progress = false;
                for (size_t i = 0; i < type_nodes.size(); i++) {
                    if (done[i]) continue;
                    bool ready = true;
                    for (auto& d : deps[i])
                        if (!emitted_names.count(d)) { ready = false; break; }
                    if (!ready) continue;
                    types_sec << emit_node(*type_nodes[i]) << "\n";
                    done[i] = true;
                    if (!type_nodes[i]->value.empty()) emitted_names.insert(type_nodes[i]->value);
                    remaining--;
                    progress = true;
                }
                if (!progress) { // by-value cycle: source order, as before
                    for (size_t i = 0; i < type_nodes.size(); i++) {
                        if (done[i]) continue;
                        types_sec << emit_node(*type_nodes[i]) << "\n";
                        done[i] = true;
                        remaining--;
                    }
                }
            }
        }
        if (types_sec.str().size() > 0) {
            hdr << "// ── Types ────────────────────────────────────\n";
            hdr << types_sec.str() << "\n";
        }

        // ── use Realm::member directives (after types defined) ───
        std::ostringstream uses_sec;
        for (auto& n : prog) {
            if (!n) continue;
            if (n->kind == NodeKind::UseDecl) {
                uses_sec << emit_use(*n) << "\n";
            }
        }
        if (uses_sec.str().size() > 0) {
            hdr << "// ── Using directives ──────────────────────────\n";
            hdr << uses_sec.str() << "\n";
        }

        // Extern (FFI) declarations were emitted with the types
        // above (before realm pulse bodies that may call them).

        // ── Forward declarations AFTER types ──────────────────
        // Pulses WITH a body get a forward decl here too (the
        // actual definition appears later, in `body`). Pulses
        // WITHOUT a body — the normal shape for every stdlib .xh
        // module's function signatures (e.g. `pulse sqrt(x: float)
        // -> float` with no `{ }`) — also need a declaration here,
        // since no definition will ever appear in this translation
        // unit; the real implementation is expected to be supplied
        // by a separately-compiled runtime object that gets linked
        // in (see runtime/<module>_runtime.cpp for stdlib modules).
        bool has_forward = false;
        for (auto& n : prog) {
            if (!n) continue;
            if (n->kind == NodeKind::PulseDecl || n->kind == NodeKind::AsyncPulseDecl) {
                if (!n->value.empty() && n->value != "main") {
                    // Functions already supplied by a stdlib runtime
                    // block (e.g. io's io_read/print/...) live
                    // in their own namespace and are already declared
                    // there — a second, bare global-scope declaration
                    // here would either collide with a real C/C++
                    // standard-library symbol of the same name, or
                    // just be redundant.
                    if (!has_forward) { hdr << "// ── Forward declarations ─────────────────\n"; has_forward = true; }
                    hdr << emit_pulse_signature(*n) << ";\n";
                }
            }
        }
        if (has_forward) hdr << "\n";

        // Deferred flux globals: types and pulse signatures now
        // exist, so aggregate/computed initializers compile. Pulse
        // bodies (below) see the declarations. No `static`: the
        // extern forward declaration in the Types section (which
        // lets forge field defaults name the live global) fixes
        // external linkage for the definition.
        {
            std::ostringstream flux_sec;
            for (auto& n : prog) {
                if (!n || n->kind != NodeKind::FluxDecl) continue;
                global_scope_ = true;
                flux_sec << emit_flux_decl(*n) << "\n";
                global_scope_ = false;
                if (!n->extra.empty())
                    var_types_[n->value] = strip_ownership(n->extra);
            }
            if (flux_sec.str().size() > 0)
                hdr << "// ── Flux globals ─────────────────────────────\n"
                    << flux_sec.str() << "\n";
        }

        // Main body — ONLY declarations (pulses, impls, absorbs)
        // Regular statements are collected into main() below
        std::ostringstream body;
        bool has_main_pulse = false;
        for (auto& n : prog) {
            if (!n) continue;
            // Skip already-emitted sections
            if (n->kind == NodeKind::GlobalDecl || n->kind == NodeKind::FluxDecl ||
                n->kind == NodeKind::ConstDecl ||
                n->kind == NodeKind::ForgeDecl  || n->kind == NodeKind::NexusDecl ||
                n->kind == NodeKind::RealmDecl  || n->kind == NodeKind::UseDecl   ||
                n->kind == NodeKind::EnumDecl   ||
                n->kind == NodeKind::LinkStmt   || n->kind == NodeKind::ExternDecl)  continue;
            if (n->kind == NodeKind::Block && is_extern_block(*n)) continue;
            if (is_top_level_const_atom(n) || is_top_level_global_shadow(n)) continue;

            if ((n->kind == NodeKind::PulseDecl || n->kind == NodeKind::AsyncPulseDecl)) {
                if (n->value == "main") has_main_pulse = true;
                // Only emit pulses WITH a body (signature-only handled above)
                bool _has_body = false;
                for (auto& _c : n->children)
                    if (_c && _c->kind == NodeKind::Block) { _has_body = true; break; }
                if (_has_body) { emit_line_directive(body, *n); body << emit_node(*n) << "\n"; }
                continue;
            }
            if (n->kind == NodeKind::ImplDecl) {
                emit_line_directive(body, *n);
                body << emit_node(*n) << "\n";
                continue;
            }
            if (n->kind == NodeKind::AbsorbStmt) {
                emit_line_directive(body, *n);
                body << emit_absorb(*n) << "\n";
                continue;
            }
            // All other top-level nodes (BeamStmt, IfStmt, ForStmt,
            // AtomDecl, ShadowDecl, ProbeStmt, EmitStmt, ExprStmt …)
            // go into main() — do NOT emit here at global scope
        }

        // Wrap all non-declaration top-level statements in main()
        // Always emit a valid main() even if empty — an empty .xp/.xp0
        // file (or one containing only declarations) must still link.
        if (!has_main_pulse) {
            std::ostringstream top_stmts;
            for (auto& n : prog) {
                if (!n) continue;
                // Skip declaration-level nodes
                if (n->kind == NodeKind::GlobalDecl  || n->kind == NodeKind::FluxDecl    ||
                    n->kind == NodeKind::ConstDecl   ||
                    n->kind == NodeKind::ForgeDecl   || n->kind == NodeKind::NexusDecl   ||
                    n->kind == NodeKind::RealmDecl   || n->kind == NodeKind::UseDecl     ||
                    n->kind == NodeKind::EnumDecl    ||
                    n->kind == NodeKind::LinkStmt     || n->kind == NodeKind::PulseDecl   ||
                    n->kind == NodeKind::AsyncPulseDecl || n->kind == NodeKind::ImplDecl  ||
                    n->kind == NodeKind::AbsorbStmt  || n->kind == NodeKind::ExternDecl)  continue;
                if (n->kind == NodeKind::Block && is_extern_block(*n)) continue;
                if (is_top_level_const_atom(n) || is_top_level_global_shadow(n)) continue;
                emit_line_directive(top_stmts, *n);
                top_stmts << "    " << emit_stmt(*n) << "\n";
            }
            hdr << "int main(int argc, char** argv) {\n";
            hdr << "    xprt_args_init(argc, argv);\n";
            hdr << top_stmts.str();
            hdr << "    return 0;\n}\n\n";
        }

        return hdr.str() + body.str();
    }

private:
    TranspilerConfig cfg_;
    std::unordered_set<std::string> imports_;
    int indent_level_ = 0;
    int capsule_counter_ = 0;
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
    static std::string strip_ownership(std::string t) {
        for (;;) {
            if (t.compare(0, 4, "own ") == 0)          t = t.substr(4);
            else if (t.compare(0, 4, "ref ") == 0)     t = t.substr(4);
            else if (t.compare(0, 8, "mut_ref ") == 0) t = t.substr(8);
            else break;
        }
        return t;
    }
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
    bool is_flux_ref(const ASTNode& n) {
        if (n.kind == NodeKind::PathExpr) return flux_vars_.count(n.value) > 0;
        if (n.kind != NodeKind::Identifier) return false;
        // A name bound by an enclosing local/parameter (empty
        // rename) or by a closure environment slot is NOT the flux
        // global, even when it shares the global's name — appending
        // `.value` to a snapshot env slot (or a plain local) is a
        // raw C++ error. The one exception is a local `flux`
        // declaration, registered with an identity rename (see
        // emit_stmt's FluxDecl case): that really is Flux<T>
        // storage and does need `.value`.
        for (size_t i = rename_scopes_.size(); i-- > 0;) {
            auto it = rename_scopes_[i].find(n.value);
            if (it != rename_scopes_[i].end())
                return it->second == cpp_name(n.value) &&
                       flux_vars_.count(n.value) > 0;
        }
        std::string q;
        for (auto& r : realm_stack_) q += r + "::";
        if (!q.empty() && flux_vars_.count(q + n.value)) return true;
        return flux_vars_.count(n.value) > 0;
    }
    // Receiver text for a method/field/index base: flux globals
    // dereference to their stored value.
    std::string recv_expr(const ASTNode& n) {
        std::string e = emit_expr_node(n);
        return is_flux_ref(n) ? e + ".value" : e;
    }
    // Closure capture renaming: inside a lambda body, a captured
    // name reads/writes its environment slot
    // (std::get<i>(*_xp_env)); a parameter or local of the same name
    // shadows the capture (empty rename = ordinary local). Scopes
    // nest with blocks, exactly like lexical scope.
    std::vector<std::unordered_map<std::string, std::string>> rename_scopes_;
    std::string ident_cpp(const std::string& name) {
        for (size_t i = rename_scopes_.size(); i-- > 0;) {
            auto it = rename_scopes_[i].find(name);
            if (it != rename_scopes_[i].end())
                return it->second.empty() ? cpp_name(name) : it->second;
        }
        return cpp_name(name);
    }
    void rename_shadow(const std::string& name) {
        if (!rename_scopes_.empty() && !name.empty())
            rename_scopes_.back()[name] = "";
    }
    // True when `name` is bound by an enclosing local, parameter,
    // or closure environment slot at this emission point.
    bool is_locally_bound(const std::string& name) {
        for (auto& scope : rename_scopes_)
            if (scope.count(name)) return true;
        return false;
    }
    // Declared type of the module-level global `name` visible here
    // (realm-qualified first, then the bare alias), or "" when no
    // such global exists. `found` distinguishes a global whose
    // recorded type is empty from no global at all.
    std::string global_type_of(const std::string& name, bool* found) {
        std::string q;
        for (auto& r : realm_stack_) q += r + "::";
        if (!q.empty()) {
            auto it = global_types_.find(q + name);
            if (it != global_types_.end()) {
                if (found) *found = true;
                return it->second;
            }
        }
        auto it = global_types_.find(name);
        if (found) *found = it != global_types_.end();
        return it != global_types_.end() ? it->second : std::string();
    }
    // Globals (flux or otherwise) are LIVE inside closures, not
    // snapshot captures: they already have file/namespace-scope
    // storage every copy of the closure can reach, matching the IR
    // backends and the shared-global task semantics. Sema may still
    // list a global in a lambda's captures; the LambdaExpr emitter
    // drops those entries instead of building an env slot for them
    // (an env slot also broke flux, whose `.value` dereference then
    // landed on the snapshot). A local/parameter/outer capture of
    // the same name is a real capture and is kept.
    bool is_live_global(const std::string& name) {
        if (is_locally_bound(name)) return false;
        bool found = false;
        global_type_of(name, &found);
        return found;
    }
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
    std::string resolve_var_type(const ASTNode& n) {
        if (n.kind == NodeKind::Identifier) {
            if (auto it = n.attrs.find("pulse_value"); it != n.attrs.end())
                return it->second;
            auto it = var_types_.find(n.value);
            if (it != var_types_.end()) return it->second;
            std::string q;
            for (auto& r : realm_stack_) q += r + "::";
            if (!q.empty()) {
                auto git = global_types_.find(q + n.value);
                if (git != global_types_.end()) return git->second;
            }
            auto git = global_types_.find(n.value);
            return git != global_types_.end() ? git->second : std::string();
        }
        if (n.kind == NodeKind::PathExpr) {
            if (auto it = n.attrs.find("pulse_value"); it != n.attrs.end())
                return it->second;
            auto git = global_types_.find(n.value);
            return git != global_types_.end() ? git->second : std::string();
        }
        if (n.kind == NodeKind::LambdaExpr) {
            auto it = n.attrs.find("fn_type");
            return it != n.attrs.end() ? it->second : std::string();
        }
        if (n.kind == NodeKind::SpawnExpr) return n.value;
        if (n.kind == NodeKind::IndexExpr && !n.children.empty() && n.children[0]) {
            std::string rt = resolve_var_type(*n.children[0]);
            auto args = coll_args(rt);
            if (rt.compare(0, 4, "Vec<") == 0 && args.size() == 1) return args[0];
            return "";
        }
        if (n.kind == NodeKind::CallExpr) return init_type_of(n);
        if (n.kind == NodeKind::TupleExpr) return init_type_of(n);
        if (n.kind == NodeKind::MemberExpr && !n.children.empty() && n.children[0]) {
            std::string obj_type = resolve_var_type(*n.children[0]);
            if (obj_type.empty()) return "";
            bool is_index = !n.value.empty() &&
                std::all_of(n.value.begin(), n.value.end(),
                            [](unsigned char c) { return std::isdigit(c); });
            if (is_index) {
                std::string t = strip_ownership(obj_type);
                if (t.size() >= 2 && t.front() == '(' && t.back() == ')') {
                    auto elems = fntype::split_top_level(t.substr(1, t.size() - 2));
                    size_t idx = (size_t)std::stoul(n.value);
                    if (idx < elems.size()) return elems[idx];
                }
                return "";
            }
            std::string full = strip_ownership(obj_type);
            size_t lt = full.find('<');
            if (lt != std::string::npos) full = full.substr(0, lt);
            auto it = struct_fields_.find(full + "::" + n.value);
            if (it == struct_fields_.end()) {
                size_t cc = full.rfind("::");
                std::string bare = cc == std::string::npos ? full
                                                           : full.substr(cc + 2);
                it = struct_fields_.find(bare + "::" + n.value);
            }
            return it != struct_fields_.end() ? strip_ownership(it->second) : std::string();
        }
        return "";
    }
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
    std::string init_type_of(const ASTNode& e) {
        // A tuple literal's type string, built from its elements:
        // without it `atom pair = (xs, 7)` registered no type for
        // pair, so a method call on a Vec element (`pair.0.len()`)
        // fell through to raw `.len()` emission on the std::vector.
        // Mirrors ir_lower's resolve_expr_type TupleExpr case.
        if (e.kind == NodeKind::TupleExpr) {
            std::string out = "(";
            for (size_t i = 0; i < e.children.size(); i++) {
                if (!e.children[i]) return std::string();
                std::string et = init_type_of(*e.children[i]);
                if (et.empty()) et = resolve_var_type(*e.children[i]);
                if (et.empty()) return std::string();
                if (i) out += ", ";
                out += strip_ownership(et);
            }
            return out + ")";
        }
        if (e.kind == NodeKind::IntLit) return "int";
        if (e.kind == NodeKind::FloatLit) return "float";
        if (e.kind == NodeKind::BoolLit) return "bool";
        if (e.kind == NodeKind::CharLit) return "char";
        if (e.kind == NodeKind::StringLit || e.kind == NodeKind::FStringLit)
            return "str";
        if (e.kind == NodeKind::SpawnExpr) return e.value;
        if (e.kind == NodeKind::LambdaExpr) {
            auto it = e.attrs.find("fn_type");
            return it != e.attrs.end() ? it->second : std::string();
        }
        if (e.kind == NodeKind::MemberExpr || e.kind == NodeKind::IndexExpr)
            return resolve_var_type(e);
        if (e.kind == NodeKind::CallExpr && !e.children.empty() && e.children[0]) {
            // Call through a closure value returns its return type.
            std::string ct = resolve_var_type(*e.children[0]);
            std::vector<std::string> ps;
            std::string r;
            if (fntype::split_fn_type(ct, ps, r)) return r;
        }
        // A plain variable copy keeps the source variable's tracked
        // type (`atom ks2 = ks` must stay a Vec for later calls).
        if (e.kind == NodeKind::Identifier) {
            if (auto it = e.attrs.find("pulse_value"); it != e.attrs.end())
                return it->second;
            auto it = var_types_.find(e.value);
            return it != var_types_.end() ? it->second : std::string();
        }
        if (e.kind == NodeKind::CallExpr && !e.children.empty() && e.children[0] &&
            e.children[0]->kind == NodeKind::Identifier) {
            auto it = fn_ret_xp_.find(e.children[0]->value);
            return it != fn_ret_xp_.end() ? it->second : std::string();
        }
        if (e.kind == NodeKind::PropagateExpr && !e.children.empty() && e.children[0]) {
            std::string en = init_type_of(*e.children[0]);
            auto eit = enum_decls_.find(en);
            if (eit == enum_decls_.end()) return std::string();
            for (auto& v : eit->second->children) {
                if (v && v->kind == NodeKind::EnumVariant && (v->value == "Ok" || v->value == "Some") &&
                    v->children.size() == 1 && v->children[0])
                    return v->children[0]->extra;
            }
        }
        // A collection method call's result type, read off the
        // receiver's tracked type — the method-call counterpart of
        // the plain-call case above. Without it `atom ks = m.keys()`
        // registered no type for ks, and a later `ks.get(0)` fell
        // through to raw member emission on a std::vector.
        if (e.kind == NodeKind::CallExpr && e.children.size() >= 1 && e.children[0] &&
            e.children[0]->kind == NodeKind::MemberExpr &&
            !e.children[0]->children.empty() && e.children[0]->children[0]) {
            std::string rvt = resolve_var_type(*e.children[0]->children[0]);
            std::string method = e.children[0]->value;
            auto args = coll_args(rvt);
            if (rvt.compare(0, 4, "Vec<") == 0 && args.size() == 1) {
                if (method == "get" || method == "at" || method == "pop" || method == "remove_at") return args[0];
                if (method == "len" || method == "size") return "int";
                if (method == "is_empty") return "bool";
            } else if (rvt.compare(0, 4, "Map<") == 0 && args.size() == 2) {
                if (method == "get" || method == "get_or" || method == "set") return args[1];
                if (method == "has" || method == "is_empty") return "bool";
                if (method == "len" || method == "size" || method == "remove") return "int";
                if (method == "keys")   return "Vec<" + args[0] + ">";
                if (method == "values") return "Vec<" + args[1] + ">";
            } else if (rvt.compare(0, 4, "Set<") == 0 && args.size() == 1) {
                if (method == "add" || method == "has" || method == "is_empty") return "bool";
                if (method == "len" || method == "size" || method == "remove") return "int";
                if (method == "to_vec") return "Vec<" + args[0] + ">";
            }
        }
        return std::string();
    }

    // The angle-bracket arguments of a Vec<...>/Map<...>/Set<...>
    // source type string, split at top-level commas and trimmed —
    // the same bracket-depth-aware split cpp_type() performs inline.
    static std::vector<std::string> coll_args(const std::string& t) {
        size_t lt = t.find('<');
        if (lt == std::string::npos || t.empty() || t.back() != '>') return {};
        return fntype::split_top_level(t.substr(lt + 1, t.size() - lt - 2));
    }
    static bool is_float_key(const std::string& t) {
        return t == "float" || t == "double" || t == "f32";
    }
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
    std::string field_name(const std::string& n) {
        return colliding_fields_.count(n) ? cpp_name(n) + "__f" : cpp_name(n);
    }

    // Mirrors SectionDetector::is_pure_literal (xphage_interface) —
    // duplicated locally rather than taking a dependency on that
    // module from here. Used to decide whether a top-level AtomDecl
    // was emitted as a global constant (and must be excluded from
    // the implicit-main body loops below) or is a non-constant
    // top-level initializer that still belongs in main().
    static bool is_pure_literal(const ASTNodePtr& expr) {
        if (!expr) return true;
        switch (expr->kind) {
            case NodeKind::IntLit: case NodeKind::FloatLit:
            case NodeKind::BoolLit: case NodeKind::StringLit:
            case NodeKind::NullLit:
                return true;
            case NodeKind::UnaryOp:
                return !expr->children.empty() && is_pure_literal(expr->children[0]);
            default:
                return false;
        }
    }

    static bool is_top_level_const_atom(const ASTNodePtr& n) {
        if (!n || n->kind != NodeKind::AtomDecl) return false;
        return n->children.empty() || is_pure_literal(n->children[0]);
    }
    // Top-level shadow with a literal scalar/str initializer is a
    // mutable file-scope global (matching sema/native/LLVM).
    static bool is_top_level_global_shadow(const ASTNodePtr& n) {
        if (!n || n->kind != NodeKind::ShadowDecl || n->extra.empty()) return false;
        std::string t = strip_ownership(n->extra);
        bool scalar = t == "int" || t == "float" || t == "bool" || t == "str" ||
                      t == "char" || t == "i8" || t == "i16" || t == "i32" ||
                      t == "i64" || t == "isize" || t == "u8" || t == "u16" ||
                      t == "u32" || t == "u64" || t == "usize" || t == "f32";
        return scalar && (n->children.empty() || is_pure_literal(n->children[0]));
    }

    // A top-level Block is an "extern wrapper" if it was produced by
    // `extern "ABI" { pulse ... pulse ... }` — i.e. every child (if
    // any) is an ExternDecl. An empty block doesn't count (it isn't
    // produced by this grammar, but treat conservatively as "not").
    static bool is_extern_block(const ASTNode& n) {
        if (n.children.empty()) return false;
        for (auto& c : n.children) {
            if (!c || c->kind != NodeKind::ExternDecl) return false;
        }
        return true;
    }

    std::string indent(int extra = 0) const {
        return std::string((indent_level_ + extra) * 4, ' ');
    }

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
    static const std::unordered_set<std::string>& cpp_reserved() {
        static std::unordered_set<std::string> s = {
            "abs",
            "alignas","alignof","and","and_eq","asm","auto","bitand","bitor",
            "bool","break","case","catch","char","char8_t","char16_t","char32_t",
            "class","compl","concept","const","consteval","constexpr","constinit",
            "const_cast","continue","co_await","co_return","co_yield","decltype",
            "default","delete","do","double","dynamic_cast","else","enum","explicit",
            "export","extern","false","float","for","friend","goto","if","inline",
            "int","long","mutable","namespace","new","noexcept","not","not_eq",
            "nullptr","operator","or","or_eq","private","protected","public",
            "register","reinterpret_cast","requires","return","short","signed",
            "sizeof","static","static_assert","static_cast","struct","switch",
            "template","this","thread_local","throw","true","try","typedef",
            "typeid","typename","union","unsigned","using","virtual","void",
            "volatile","wchar_t","while","xor","xor_eq"
        };
        return s;
    }

    std::string cpp_name(const std::string& name) {
        if (cpp_reserved().count(name)) return "xp_" + name;
        return name;
    }

    // ── Type mapping ───────────────────────────────────────────
    std::string cpp_type(const std::string& xp_type) {
        // Sized numeric types (exact width; see numeric_types.hpp). `int` stays
        // `long long` and `float` stays `double` — the legacy spellings of i64/f64.
        if (xp_type == "char")  return "char32_t";
        if (xp_type == "i8")    return "int8_t";
        if (xp_type == "i16")   return "int16_t";
        if (xp_type == "i32")   return "int32_t";
        if (xp_type == "isize") return "int64_t";
        if (xp_type == "u8")    return "uint8_t";
        if (xp_type == "u16")   return "uint16_t";
        if (xp_type == "u32")   return "uint32_t";
        if (xp_type == "u64")   return "uint64_t";
        if (xp_type == "usize") return "uint64_t";
        if (xp_type == "f32")   return "float";
        if (xp_type == "int")   return "long long";
        if (xp_type == "float") return "double";
        if (xp_type == "bool")  return "bool";
        if (xp_type == "str")   return "std::string";
        if (xp_type == "void")  return "void";
        if (xp_type == "auto")  return "auto";
        // Ownership qualifiers wrap any composite type, closures
        // included (`ref pulse(int) -> int`).
        if (xp_type.compare(0, 8, "mut_ref ") == 0) return cpp_type(xp_type.substr(8)) + "&";
        if (xp_type.compare(0, 4, "own ") == 0)     return cpp_type(xp_type.substr(4));
        if (xp_type.compare(0, 4, "ref ") == 0)     return "const " + cpp_type(xp_type.substr(4)) + "&";
        // Function type: pulse(int, str) -> bool is a closure value,
        // std::function<bool(long long, std::string)>.
        {
            std::vector<std::string> ps;
            std::string r;
            if (fntype::split_fn_type(xp_type, ps, r)) {
                std::string out = "std::function<" + cpp_type(r) + "(";
                for (size_t i = 0; i < ps.size(); i++) {
                    if (i) out += ", ";
                    out += cpp_type(ps[i]);
                }
                return out + ")>";
            }
        }
        // Tuple type: "(T, U, ...)" — parse_type_name produces this
        // exact flat-string shape (see its own comment). Split on
        // top-level commas (bracket-depth-aware, so a nested
        // "(int, (float, float))" or "Vec<(int, str)>" element isn't
        // mis-split) and recursively map each element type, wrapping
        // the whole thing in std::tuple<...>.
        if (xp_type.size() >= 2 && xp_type.front() == '(' && xp_type.back() == ')') {
            std::vector<std::string> elems =
                fntype::split_top_level(xp_type.substr(1, xp_type.size() - 2));
            std::string out = "std::tuple<";
            for (size_t i = 0; i < elems.size(); i++) {
                if (i) out += ", ";
                std::string e = elems[i];
                while (!e.empty() && e.front() == ' ') e.erase(0, 1);
                out += cpp_type(e);
            }
            out += ">";
            return out;
        }
        // Builtin Vec<T>/Map<K,V>/Set<T> collection: same bracket-depth-
        // aware split as the tuple case above, calling cpp_type()
        // recursively for each element type — simpler here than the XIL
        // side (xil_cpp_type/xil_cpp_type_from_string) since this is a
        // real member function with no forward-declaration ordering
        // issue. `spawn Vec<int> {}` needs no further change beyond
        // this: SpawnExpr's existing emission already calls cpp_type(n.
        // value) for the type and iterates zero fields for an empty
        // spawn, so this alone is what makes `spawn Vec<int> {}` fall
        // out as `[&]{ std::vector<long long> _xp_s_{}; return _xp_s_;
        // }()` — a valid, correct empty-vector construction.
        {
            size_t lt = xp_type.find('<');
            if (lt != std::string::npos && !xp_type.empty() && xp_type.back() == '>') {
                std::string base = xp_type.substr(0, lt);
                if (base == "Vec" || base == "Map" || base == "Set") {
                    std::vector<std::string> elems = fntype::split_top_level(
                        xp_type.substr(lt + 1, xp_type.size() - lt - 2));
                    if (base == "Vec" && elems.size() == 1) {
                        return "_xp_vec<" + cpp_type(elems[0]) + ">";
                    }
                    if (base == "Set" && elems.size() == 1) {
                        return "_xp_set<" + cpp_type(elems[0]) + ">";
                    }
                    if (base == "Map" && elems.size() == 2) {
                        return "_xp_map<" + cpp_type(elems[0]) + ", " + cpp_type(elems[1]) + ">";
                    }
                    // Arity mismatch — fall through to passthrough below;
                    // downstream will surface a clearer error than guessing.
                }
            }
        }
        if (xp_type.substr(0, 4) == "own ") return cpp_type(xp_type.substr(4));
        if (xp_type.substr(0, 4) == "ref ") return "const " + cpp_type(xp_type.substr(4)) + "&";
        if (xp_type.size() > 8 && xp_type.substr(0, 8) == "mut_ref ") return cpp_type(xp_type.substr(8)) + "&";
        if (xp_type.substr(0, 1) == "*") {
            // *mut T  → T*       *const T → const T*
            if (xp_type.substr(0, 5) == "*mut ")   return cpp_type(xp_type.substr(5)) + "*";
            if (xp_type.substr(0, 7) == "*const ") return "const " + cpp_type(xp_type.substr(7)) + "*";
        }
        if (xp_type.empty()) return "auto";
        // Qualified type name (Realm::Type) — sanitize each segment
        if (xp_type.find("::") != std::string::npos) {
            std::vector<std::string> parts;
            size_t pos = 0, prev = 0;
            while ((pos = xp_type.find("::", prev)) != std::string::npos) {
                parts.push_back(xp_type.substr(prev, pos - prev));
                prev = pos + 2;
            }
            parts.push_back(xp_type.substr(prev));
            std::string out;
            for (size_t i = 0; i < parts.size(); i++) {
                if (i > 0) out += "::";
                out += cpp_name(parts[i]);
            }
            return out;
        }
        return xp_type; // user type passthrough
    }

    // ── f-string → C++ stream expression ──────────────────────
    // ── f-string interpolation: real lex→parse→emit pipeline ──
    // Each {expr} chunk is re-lexed and re-parsed as a genuine
    // XPhage expression, then emitted through the SAME emit_expr_node()
    // path as every other expression. This guarantees 100% consistency:
    // reserved-keyword sanitization, await, realm paths, bitwise ops,
    // etc. all behave identically inside and outside f-strings.
    std::string lex_and_emit_fstr_expr(const std::string& raw_expr) {
        std::string e = raw_expr;
        while (!e.empty() && (e.front()==' '||e.front()=='\t')) e.erase(0,1);
        while (!e.empty() && (e.back()==' '||e.back()=='\t'))   e.pop_back();
        if (e.empty()) return "_xp_to_str_(\"\")";

        xphage::lexer::Lexer lex(e, "<fstring>");
        auto tokens = lex.tokenize();
        if (lex.has_errors()) {
            return "_xp_to_str_(/* f-string lex error: " + escape_str(e) + " */ 0)";
        }
        xphage::parse::Parser parser(tokens, "<fstring>");
        ASTNodePtr node = parser.parse_single_expression();

        if (parser.has_errors() || !node) {
            // Best-effort fallback: surface as a compile-visible marker
            // rather than silently mis-emitting or crashing.
            return "_xp_to_str_(/* f-string parse error: " + escape_str(e) + " */ 0)";
        }
        return "_xp_to_str_(" + emit_expr(node) + ")";
    }

    // `parts`: the pre-parsed interpolation expressions (parser's
    // attach_fstring_parts), one per `{...}` in order — used instead of
    // re-lexing the text so every annotation made by earlier passes (numeric
    // types, monomorphization, trait lowering) is seen. Empty/mismatched ->
    // the original text path.
    std::string fstr_part(const std::string& text, const std::vector<ASTNodePtr>* parts, size_t& k) {
        if (parts && k < parts->size() && (*parts)[k])
            return "_xp_to_str_(" + emit_expr((*parts)[k++]) + ")";
        k++;
        return lex_and_emit_fstr_expr(text);
    }

    std::string emit_fstring(const std::string& raw, const std::vector<ASTNodePtr>* parts = nullptr) {
        std::ostringstream out;
        size_t part_k = 0;
        out << "[&]{ std::ostringstream _xs_; _xs_ << ";
        std::string cur;
        bool in_expr = false;
        int  brace_depth = 0;     // tracks nested { } inside an interpolation
        std::string expr_buf;
        for (size_t i = 0; i < raw.size(); i++) {
            if (!in_expr) {
                if (raw[i] == '{') {
                    if (!cur.empty()) {
                        out << "\"" << escape_str(cur) << "\" << ";
                        cur.clear();
                    }
                    in_expr = true;
                    brace_depth = 1;
                } else {
                    cur += raw[i];
                }
            } else {
                if (raw[i] == '{') {
                    brace_depth++;
                    expr_buf += raw[i];
                } else if (raw[i] == '}') {
                    brace_depth--;
                    if (brace_depth == 0) {
                        out << fstr_part(expr_buf, parts, part_k) << " << ";
                        expr_buf.clear();
                        in_expr = false;
                    } else {
                        expr_buf += raw[i];
                    }
                } else {
                    expr_buf += raw[i];
                }
            }
        }
        // Unterminated interpolation (missing closing brace) — best effort
        if (in_expr && !expr_buf.empty())
            out << fstr_part(expr_buf, parts, part_k) << " << ";
        if (!cur.empty()) out << "\"" << escape_str(cur) << "\" << ";
        out << "\"\"; return _xs_.str(); }()";
        return out.str();
    }

    std::string escape_str(const std::string& s) {
        std::string out;
        for (char c : s) {
            if (c == '"')  out += "\\\"";
            else if (c == '\\') out += "\\\\";
            else if (c == '\n') out += "\\n";
            else if (c == '\t') out += "\\t";
            else if ((unsigned char)c < 0x20 || c == 0x7F) {
                char buf[5];
                std::snprintf(buf, sizeof buf, "\\%03o", (unsigned char)c);
                out += buf;
            }
            else out += c;
        }
        return out;
    }

    // ── Pulse signature (for forward decls) ───────────────────
    std::string emit_pulse_signature(const ASTNode& n) {
        std::ostringstream s;
        bool is_async = (n.kind == NodeKind::AsyncPulseDecl);
        // Only a TOP-LEVEL main is the C entry point; a realm
        // main (AeonCoreX::Capsid::main) is an ordinary pulse.
        bool is_main  = realm_stack_.empty() &&
                        (n.value.empty() || n.value == "main");
        std::string ret;
        bool ret_is_auto = (n.extra2 == "auto");
        if (is_main) {
            // C++ requires the literal keyword `int` for main()'s
            // return type — not `long long` (XPhage's int) and not
            // `void` (XPhage's default with no `-> type`). This
            // applies whether main was declared with no return type,
            // `-> int`, or `-> void`.
            ret = "int";
        } else if (ret_is_auto) {
            // Placeholder — actual template parameter name assigned
            // below, once we know how many parameter-side template
            // params already exist (so names don't collide).
            ret = "";
        } else {
            ret = n.extra2.empty() ? "void" : cpp_type(n.extra2);
        }
        if (is_async && !ret_is_auto) ret = "std::future<" + ret + ">";

        // A parameter with no declared type (XPhage's `auto`, used
        // for the function-value parameters of vec_map/vec_filter/
        // vec_reduce/etc. before Phase 6 generics exist) cannot be
        // expressed as a bare `auto` in a plain function's parameter
        // list pre-C++20. The C++17-compatible equivalent is an
        // abbreviated function template: `template<typename T0,...>`
        // with each auto-parameter's type replaced by its own
        // template parameter name. An `auto` RETURN type on a
        // body-less declaration has the same problem one level up
        // (nothing to deduce it from) and gets its own template
        // parameter too.
        std::vector<std::string> template_params;
        int template_idx = 0;
        for (auto& child : n.children) {
            if (child && child->kind == NodeKind::FieldDecl &&
                (child->extra.empty() || child->extra == "auto")) {
                template_params.push_back("T" + std::to_string(template_idx++));
            }
        }
        std::string ret_template_param;
        if (ret_is_auto) {
            ret_template_param = "R" + std::to_string(template_idx);
            ret = is_async ? "std::future<" + ret_template_param + ">" : ret_template_param;
        }
        if (!template_params.empty() || ret_is_auto) {
            s << "template<";
            bool tfirst = true;
            for (auto& tp : template_params) { if (!tfirst) s << ", "; s << "typename " << tp; tfirst = false; }
            if (ret_is_auto) { if (!tfirst) s << ", "; s << "typename " << ret_template_param; }
            s << "> ";
        }

        s << ret << " " << cpp_name(n.value.empty() ? "main" : n.value) << "(";
        if (is_main) {
            // The entry point receives the process arguments so the
            // prologue (emit_pulse) can capture them into the xprt
            // runtime for os_argc/os_arg/os_args. XPhage's main
            // declares no parameters of its own; argc/argv are the
            // C entry-point parameters, not language-level ones.
            s << "int argc, char** argv";
            s << ")";
            return s.str();
        }
        // params come first (FieldDecl children before the body block)
        bool first = true;
        int template_use_idx = 0;
        for (auto& child : n.children) {
            if (!child) continue;
            if (child->kind == NodeKind::FieldDecl) {
                if (!first) s << ", ";
                std::string t = (child->extra.empty() || child->extra == "auto")
                    ? template_params[template_use_idx++]
                    : cpp_type(child->extra);
                s << t << " " << cpp_name(child->value);
                first = false;
            }
        }
        s << ")";
        return s.str();
    }

    // ── Top-level node dispatch ────────────────────────────────
    std::string emit_node(const ASTNode& n) {
        switch (n.kind) {
            case NodeKind::PulseDecl:
            case NodeKind::AsyncPulseDecl: return emit_pulse(n);
            case NodeKind::ImplDecl:       return emit_impl(n);
            case NodeKind::ForgeDecl:      return emit_forge(n);
            case NodeKind::EnumDecl:       return emit_enum(n);
            case NodeKind::NexusDecl:      return emit_nexus(n);
            case NodeKind::RealmDecl:      return emit_realm(n);
            case NodeKind::ExternDecl:     return emit_extern(n);
            case NodeKind::AbsorbStmt:     return emit_absorb(n);
            case NodeKind::FusionDecl:     return "// fusion: " + n.value + " (UI layer)\n";
            default:                       return emit_stmt(n);
        }
    }

    // ── pulse → C++ function ──────────────────────────────────
    std::string emit_pulse(const ASTNode& n) {
        std::ostringstream s;
        bool is_async = (n.kind == NodeKind::AsyncPulseDecl);
        bool is_main  = realm_stack_.empty() &&
                        (n.value.empty() || n.value == "main");
        s << emit_pulse_signature(n) << " ";
        // Register each typed parameter so method-dispatch inside the
        // body can recognise a Vec/Map/Set receiver (`v.push(x)` ->
        // `v.push_back(x)`). Previously only atom/shadow declarations
        // populated var_types_, so a collection passed INTO a function
        // was invisible to dispatch and emitted a raw `.push(...)`.
        // Parameters of the enclosing function are removed again after
        // the body so they cannot leak into an unrelated later function
        // that reuses the same parameter name with a different type.
        auto saved_flux_vars = flux_vars_;
        for (auto& child : n.children)
            if (child && child->kind == NodeKind::FieldDecl)
                flux_vars_.erase(child->value);
        std::vector<std::pair<std::string, std::pair<bool, std::string>>> saved_params;
        for (auto& child : n.children) {
            if (child && child->kind == NodeKind::FieldDecl &&
                !child->value.empty() && !child->extra.empty() && child->extra != "auto") {
                auto prev = var_types_.find(child->value);
                saved_params.push_back({child->value,
                    {prev != var_types_.end(), prev != var_types_.end() ? prev->second : std::string()}});
                var_types_[child->value] = strip_ownership(child->extra);
            }
        }
        // Track the enclosing pulse's return type for `?`. Saved/restored
        // because a pulse body can contain a nested pulse declaration.
        const std::string saved_ret_xp = cur_fn_ret_xp_;
        const bool saved_is_main = cur_fn_is_main_;
        cur_fn_ret_xp_ = n.extra2;
        cur_fn_is_main_ = is_main && !is_async;
        rename_scopes_.emplace_back();
        for (auto& child : n.children)
            if (child && child->kind == NodeKind::FieldDecl) rename_shadow(child->value);
        if (is_async) {
            s << "{\n";
            s << indent(1) << "return std::async(std::launch::async, [=]{\n";
            indent_level_++;
        }
        // Find body block (last child that is a Block)
        const ASTNode* body = nullptr;
        for (auto& child : n.children) {
            if (child && child->kind == NodeKind::Block) body = child.get();
        }
        if (body) {
            std::string bt = emit_block(*body);
            if (is_main) {
                // Capture the process arguments into the xprt
                // runtime before any user statement runs (see
                // emit_pulse_signature for the argc/argv params).
                // emit_block's text starts with "{\n"; the call
                // goes immediately after the opening brace.
                size_t brace = bt.find('{');
                if (brace != std::string::npos)
                    bt.insert(brace + 2, indent(1) + "xprt_args_init(argc, argv);\n");
            }
            // A pulse that returns a value must not fall off its end: in C++
            // that is undefined behaviour (and a -Wreturn-type warning at
            // every compile). It is normally unreachable — the last
            // statement is a `return`, or a probe whose arms all return or
            // panic, which the C++ compiler cannot prove — so end the body
            // with a panic naming the pulse: deterministic if it ever IS
            // reached, and it makes the warning go away.
            if (!n.extra2.empty() && n.extra2 != "void" && !body->children.empty() &&
                body->children.back() && body->children.back()->kind != NodeKind::ReturnStmt) {
                size_t close = bt.rfind('}');
                if (close != std::string::npos)
                    bt.insert(close, indent(1) + "panic(\"reached the end of pulse '" + n.value +
                                     "' without returning a value\");\n");
            }
            s << bt;
        } else {
            s << "{}";
        }
        if (is_async) {
            indent_level_--;
            s << "\n" << indent(1) << "});\n}";
        }
        rename_scopes_.pop_back();
        flux_vars_ = saved_flux_vars;
        cur_fn_ret_xp_ = saved_ret_xp;
        cur_fn_is_main_ = saved_is_main;
        for (auto& sp : saved_params) {
            if (sp.second.first) var_types_[sp.first] = sp.second.second;
            else                 var_types_.erase(sp.first);
        }
        s << "\n";
        return s.str();
    }

    // A member written with `pulse` and without a `self` parameter
    // is an associated function (`Type::f()`), not a method: it has
    // no receiver, so it must not get the `const` qualifier real
    // methods carry (see emit_impl). Mirrors sema's is_assoc.
    // (Associated functions are normally lifted to free functions
    // before codegen; this keeps decl/def in agreement regardless.)
    static bool impl_member_is_assoc(const ASTNode& method) {
        if (method.kind != NodeKind::PulseDecl) return false;
        for (auto& c : method.children)
            if (c && c->kind == NodeKind::FieldDecl && c->value == "self")
                return false;
        return true;
    }

    // ── forge → C++ struct ────────────────────────────────────
    std::string emit_forge(const ASTNode& n) {
        std::ostringstream s;
        s << "struct " << cpp_name(n.value) << " {\n";
        for (auto& field : n.children) {
            if (!field || field->kind != NodeKind::FieldDecl) continue;
            std::string type = field->extra.empty() ? "auto" : cpp_type(field->extra);
            s << "    " << type << " " << field_name(field->value);
            if (!field->children.empty())
                s << " = " << emit_expr(field->children[0]);
            s << ";\n";
        }
        // Declare each impl'd method as a real member here — without
        // this, emit_impl()'s out-of-line `Type::method(...) { ... }`
        // definitions (emitted separately, after every struct) have
        // no in-class declaration to attach to and fail to compile.
        // See impl_methods_'s own comment for how this gap was found.
        std::string qname;
        for (auto& r : realm_stack_) qname += r + "::";
        qname += n.value;
        auto mit = impl_methods_.find(qname);
        if (mit == impl_methods_.end()) mit = impl_methods_.find(n.value);
        if (mit != impl_methods_.end()) {
            for (auto* method : mit->second) {
                std::string ret = method->extra2.empty() ? "void" : cpp_type(method->extra2);
                s << "    " << ret << " " << cpp_name(method->value) << "(";
                bool first = true;
                for (auto& param : method->children) {
                    if (!param || param->kind != NodeKind::FieldDecl) continue;
                    if (param->value == "self") continue; // implicit receiver, not a real C++ parameter
                    if (!first) s << ", ";
                    std::string t = param->extra.empty() ? "auto" : cpp_type(param->extra);
                    s << t << " " << cpp_name(param->value);
                    first = false;
                }
                // `const` so a method is callable on a `ref`
                // receiver (`ref Counter` lowers to
                // `const Counter&`): without it a non-mutating
                // method on a ref leaked a raw C++ const error.
                // Mutating methods still mutate — see the self
                // alias in emit_impl; sema rejects calling one
                // through a ref (XP3003), so the const here is
                // never what stops a mutation.
                s << ")" << (impl_member_is_assoc(*method) ? "" : " const")
                  << ";\n";
            }
        }
        // Structural equality and ordering, field by field in
        // declaration order. std::set/std::map (Set<T>, Map<K, V>
        // with forge elements/keys) and std::vector/std::tuple
        // comparisons over forges require these; without them a
        // Set<Forge> did not compile at all. The comparison is over
        // field VALUES only — never raw struct memory (padding bytes
        // are not part of a value).
        {
            std::vector<std::string> fnames;
            std::vector<std::string> ftypes;
            for (auto& field : n.children) {
                if (!field || field->kind != NodeKind::FieldDecl) continue;
                // std::function has no == or <: a closure-containing
                // field is skipped here, and sema rejects actually
                // comparing / keying such a value (XP2064).
                if (fntype::contains_fn_type(field->extra)) continue;
                fnames.push_back(field_name(field->value));
                ftypes.push_back(cpp_type(field->extra));
            }
            std::string nm = cpp_name(n.value);
            s << "    bool operator==(const " << nm << "& o) const {";
            if (fnames.empty()) s << " return true; }\n";
            else {
                s << " return ";
                for (size_t i = 0; i < fnames.size(); i++) {
                    if (i) s << " && ";
                    s << fnames[i] << " == o." << fnames[i];
                }
                s << "; }\n";
            }
            s << "    bool operator!=(const " << nm << "& o) const { return !(*this == o); }\n";
            s << "    bool operator<(const " << nm << "& o) const {\n";
            for (auto& f : fnames) {
                // `!(a == b)`, not `a != b`: a nested forge/enum field
                // has the == emitted here but no C++17-synthesised !=.
                s << "        if (!(" << f << " == o." << f << ")) return " << f << " < o." << f << ";\n";
            }
            s << "        return false;\n    }\n";
            s << "    bool operator>(const " << nm << "& o) const { return o < *this; }\n";
            s << "    bool operator<=(const " << nm << "& o) const { return !(o < *this); }\n";
            s << "    bool operator>=(const " << nm << "& o) const { return !(*this < o); }\n";
            s << "};\n";
            // Hash for Map/Set keys: field by field, mirroring
            // equality (closure fields skipped, as above).
            s << "inline uint64_t _xp_hash_value(const " << nm << "& v) {\n";
            s << "    uint64_t h = 0x243f6a8885a308d3ULL;\n";
            for (size_t i = 0; i < fnames.size(); i++)
                s << "    h = _xp_hash_combine(h, _xp_hash<" << ftypes[i]
                  << ">{}(v." << fnames[i] << "));\n";
            s << "    return h;\n}\n";
            return s.str();
        }
    }

    // ── enum → tagged-union C++ struct ────────────────────────
    // Same design as the XIL backend's emit_enum_decl (see that
    // function's own comment for why std::variant was chosen over a
    // string-encoded tag+fields struct: zero runtime cost, type-safe,
    // matches how a Rust enum actually compiles) — kept behaviorally
    // identical between the two backends deliberately, since a
    // program using `enum` should produce the same struct shape and
    // the same generated symbol names regardless of --backend.
    std::string emit_enum(const ASTNode& n) {
        std::ostringstream s;
        std::string name = cpp_name(n.value);
        std::vector<const ASTNode*> variants;
        for (auto& v : n.children) {
            if (v && v->kind == NodeKind::EnumVariant) variants.push_back(v.get());
        }
        s << "struct " << name << " {\n";
        s << "    enum class XpTag {";
        for (size_t i = 0; i < variants.size(); i++) {
            if (i) s << ", ";
            s << cpp_name(variants[i]->value);
        }
        s << "};\n";
        s << "    XpTag xp_tag;\n";
        s << "    std::variant<";
        for (size_t i = 0; i < variants.size(); i++) {
            if (i) s << ", ";
            auto& payload = variants[i]->children;
            if (payload.empty()) {
                s << "std::monostate";
            } else if (payload.size() == 1) {
                s << cpp_type(payload[0]->extra);
            } else {
                s << "std::tuple<";
                for (size_t j = 0; j < payload.size(); j++) {
                    if (j) s << ", ";
                    s << cpp_type(payload[j]->extra);
                }
                s << ">";
            }
        }
        s << "> payload;\n";
        for (size_t i = 0; i < variants.size(); i++) {
            auto* v = variants[i];
            std::string vname = cpp_name(v->value);
            s << "    static " << name << " make_" << vname << "(";
            for (size_t j = 0; j < v->children.size(); j++) {
                if (j) s << ", ";
                s << cpp_type(v->children[j]->extra) << " a" << j;
            }
            s << ") {\n";
            s << "        " << name << " r; r.xp_tag = XpTag::" << vname << ";\n";
            s << "        r.payload = " << name << "::payload_t(std::in_place_index<" << i << ">";
            if (v->children.empty()) {
                s << ");\n";
            } else if (v->children.size() == 1) {
                s << ", a0);\n";
            } else {
                s << ", std::make_tuple(";
                for (size_t j = 0; j < v->children.size(); j++) {
                    if (j) s << ", ";
                    s << "a" << j;
                }
                s << "));\n";
            }
            s << "        return r;\n";
            s << "    }\n";
        }
        s << "    using payload_t = decltype(payload);\n";
        // Compile-time facts about this enum, used by generated code for `?`:
        // its shape (1 Result-like, 2 Option-like, 0 other) and each
        // variant's index into `payload` (std::get<idx_Ok>(...)).
        s << "    static constexpr int _xp_kind = " << enum_try_kind(n) << ";\n";
        for (size_t i = 0; i < variants.size(); i++) {
            s << "    static constexpr size_t idx_" << cpp_name(variants[i]->value) << " = " << i << ";\n";
        }
        // Structural equality and ordering: discriminant (tag) first,
        // then the payload. std::variant's own == / < compare the
        // active alternative's VALUE (a multi-field variant's payload
        // is a std::tuple, compared element by element in declaration
        // order), so with equal tags this is exactly field-by-field
        // structural comparison — never raw struct memory (padding is
        // not part of a value) and never pointer identity. std::set /
        // std::map over enum elements/keys (Set<Color>, Map<Color, V>)
        // require these; without them they did not compile at all.
        bool payload_has_fn = false;
        for (auto* v : variants)
            for (auto& pay : v->children)
                if (pay && fntype::contains_fn_type(pay->extra)) payload_has_fn = true;
        if (payload_has_fn) {
            // std::function payloads cannot be compared; sema rejects
            // comparing/keying such enums (XP2064), so tag-only
            // operators exist solely to keep the struct well-formed.
            s << "    bool operator==(const " << name << "& o) const { return xp_tag == o.xp_tag; }\n";
            s << "    bool operator!=(const " << name << "& o) const { return !(*this == o); }\n";
            s << "    bool operator<(const " << name << "& o) const { return xp_tag < o.xp_tag; }\n";
            s << "    bool operator>(const " << name << "& o) const { return o < *this; }\n";
            s << "    bool operator<=(const " << name << "& o) const { return !(o < *this); }\n";
            s << "    bool operator>=(const " << name << "& o) const { return !(*this < o); }\n";
        } else {
            s << "    bool operator==(const " << name << "& o) const { return xp_tag == o.xp_tag && payload == o.payload; }\n";
            s << "    bool operator!=(const " << name << "& o) const { return !(*this == o); }\n";
            s << "    bool operator<(const " << name << "& o) const {\n";
            s << "        if (xp_tag != o.xp_tag) return xp_tag < o.xp_tag;\n";
            s << "        return payload < o.payload;\n    }\n";
            s << "    bool operator>(const " << name << "& o) const { return o < *this; }\n";
            s << "    bool operator<=(const " << name << "& o) const { return !(o < *this); }\n";
            s << "    bool operator>=(const " << name << "& o) const { return !(*this < o); }\n";
        }
        s << "};\n";
        // Hash for Map/Set keys: tag + active payload, mirroring
        // equality. A closure payload hashes by tag only (sema
        // rejects keying such enums; this keeps the overload
        // well-formed).
        s << "inline uint64_t _xp_hash_value(const " << name << "& v) {\n";
        s << "    uint64_t h = _xp_hash_mix((uint64_t)v.xp_tag + 0x9e3779b97f4a7c15ULL);\n";
        s << "    switch (v.payload.index()) {\n";
        for (size_t i = 0; i < variants.size(); i++) {
            auto& payload = variants[i]->children;
            bool has_fn = false;
            for (auto& pay : payload)
                if (pay && fntype::contains_fn_type(pay->extra)) has_fn = true;
            s << "        case " << i << ": ";
            if (payload.empty() || has_fn) {
                s << "break;\n";
            } else if (payload.size() == 1) {
                s << "h = _xp_hash_combine(h, _xp_hash<"
                  << cpp_type(payload[0]->extra)
                  << ">{}(std::get<" << i << ">(v.payload))); break;\n";
            } else {
                s << "h = _xp_hash_combine(h, _xp_hash<std::tuple<";
                for (size_t j = 0; j < payload.size(); j++) {
                    if (j) s << ", ";
                    s << cpp_type(payload[j]->extra);
                }
                s << ">>{}(std::get<" << i << ">(v.payload))); break;\n";
            }
        }
        s << "        default: break;\n    }\n    return h;\n}\n";
        return s.str();
    }

    // ── nexus → abstract C++ struct ───────────────────────────
    std::string emit_nexus(const ASTNode& n) {
        // A nexus is a compile-time contract: bounds are checked by the
        // semantic analyzer and every call on a bounded type parameter is
        // statically dispatched on the concrete type after monomorphization.
        // No C++ type is generated for it. (The abstract struct that used
        // to be emitted here was dead code that could not even compile for
        // `Self`-typed or generic signatures, and read each method's return
        // type from the wrong AST field, so every method came out `void`.)
        return "// nexus " + n.value + " (compile-time contract; statically dispatched)\n";
    }

    // ── extern "ABI" pulse name(params) -> ret  → FFI declaration ──
    // Produces a C++ `extern "ABI" { ret name(params); }` block.
    // No definition is emitted — the symbol is resolved at link
    // time against whatever object/library provides it (a C
    // library, a Rust `cdylib`/`staticlib` exporting functions as
    // `#[no_mangle] extern "C" fn ...`, or any other ABI-compatible
    // binary). The build script / xphage.pkg is responsible for
    // passing the matching `-l<name>` or object file to the linker.
    std::string emit_extern(const ASTNode& n) {
        std::ostringstream s;
        // `str` cannot cross an extern "C" boundary as std::string —
        // it has no defined C ABI (layout is implementation-defined
        // and differs between standard library versions/vendors).
        // The C-ABI-correct mapping is `const char*` for parameters
        // and return values alike; call sites add .c_str() / wrap
        // the result back into std::string (see CallExpr handling).
        if (fntype::contains_fn_type(n.extra2))
            throw std::runtime_error("extern pulse `" + n.value +
                "` returns a closure: closures have no C ABI return "
                "(only a `pulse() -> int` parameter crosses, as a task box)");
        std::string ret = n.extra2 == "str" ? "const char*"
                         : n.extra2.empty()  ? "void"
                         : cpp_type(n.extra2);
        std::string abi = n.extra.empty() ? "C" : n.extra;
        // The C++-visible name is `_xp_extern_<symbol>` and an asm
        // label binds it to the real external symbol (see
        // extern_cpp_name): declaring e.g. `labs`/`getenv` under
        // their real names at XPhage widths conflicts with the
        // libc declarations in the headers generated code includes.
        s << "extern \"" << abi << "\" " << ret << " "
          << extern_cpp_name(n.value) << "(";
        bool first = true;
        for (auto& param : n.children) {
            if (!param) continue;
            if (!first) s << ", ";
            if (fntype::contains_fn_type(param->extra) &&
                !fntype::is_c_callback_type(param->extra))
                throw std::runtime_error("extern pulse `" + n.value +
                    "` takes a closure parameter of type `" + param->extra +
                    "`: only `pulse() -> int` crosses an extern boundary "
                    "(as a task box); wrap other shapes in a plain pulse");
            std::string t = param->extra == "str" ? "const char*"
                           : fntype::is_c_callback_type(param->extra) ? "void*"
                           : param->extra.empty()  ? "auto"
                           : cpp_type(param->extra);
            s << t;
            first = false;
        }
        s << ")" << extern_asm_label(n.value) << ";";
        return s.str();
    }

    // ── realm Name { decl* } → C++ namespace ──────────────────
    // Maps directly to C++ namespaces — name resolution (Name::x)
    // is handled natively by the C++ compiler, no extra work needed.
    std::string emit_realm(const ASTNode& n) {
        std::ostringstream s;
        std::string rname = cpp_name(n.value);
        s << "namespace " << rname << " {\n";
        realm_stack_.push_back(n.value);
        // Forward-declare the realm's forges/enums and flux globals
        // before any pass: a forge field default may name a realm
        // flux (live-global closure capture), and the flux's
        // Flux<T> may name a realm forge. Definitions stay in
        // their passes below (flux without `static`, matching the
        // extern declaration's linkage).
        for (auto& child : n.children) {
            if (!child || child->value.empty()) continue;
            if (child->kind == NodeKind::ForgeDecl ||
                child->kind == NodeKind::EnumDecl)
                s << "struct " << cpp_name(child->value) << ";\n";
        }
        for (auto& child : n.children) {
            if (!child || child->kind != NodeKind::FluxDecl) continue;
            s << emit_flux_extern_decl(*child);
        }
        // Declaration order inside a realm must not decide whether
        // the program compiles: an aggregate flux needs its forge
        // type, a flux initializer may call a realm pulse, and a
        // pulse body may read the flux. Emit in passes — const/atom,
        // types, pulse signatures, flux, then bodies/impls —
        // preserving source order within each pass.
        auto pass_of = [](NodeKind k) {
            switch (k) {
                case NodeKind::ConstDecl: case NodeKind::AtomDecl: return 0;
                case NodeKind::ForgeDecl: case NodeKind::NexusDecl:
                case NodeKind::EnumDecl: case NodeKind::RealmDecl: return 1;
                case NodeKind::FluxDecl: return 3;
                default: return 4;
            }
        };
        for (int pass = 0; pass <= 4; pass++)
        for (auto& child : n.children) {
            if (!child) continue;
            if (pass == 2) {
                // Pulse signatures only (bodies in pass 4).
                if ((child->kind == NodeKind::PulseDecl ||
                     child->kind == NodeKind::AsyncPulseDecl)) {
                    bool has_body = false;
                    for (auto& c : child->children)
                        if (c && c->kind == NodeKind::Block) { has_body = true; break; }
                    if (has_body) s << emit_pulse_signature(*child) << ";\n";
                }
                continue;
            }
            if (pass_of(child->kind) != pass) continue;
            if (!child) continue;
            switch (child->kind) {
                case NodeKind::ForgeDecl:
                case NodeKind::NexusDecl:
                case NodeKind::EnumDecl:
                    s << emit_node(*child) << "\n";
                    break;
                case NodeKind::PulseDecl:
                case NodeKind::AsyncPulseDecl: {
                    bool has_body = false;
                    for (auto& c : child->children)
                        if (c && c->kind == NodeKind::Block) { has_body = true; break; }
                    if (has_body) s << emit_pulse(*child) << "\n";
                    else          s << emit_pulse_signature(*child) << ";\n";
                    break;
                }
                case NodeKind::ConstDecl:
                    s << emit_const_decl(*child) << "\n";
                    break;
                case NodeKind::AtomDecl:
                    s << "static " << emit_var_decl(*child, true) << "\n";
                    break;
                case NodeKind::FluxDecl:
                    global_scope_ = true;
                    s << emit_flux_decl(*child) << "\n";
                    global_scope_ = false;
                    break;
                case NodeKind::ImplDecl:
                    s << emit_impl(*child) << "\n";
                    break;
                case NodeKind::RealmDecl:
                    s << emit_realm(*child) << "\n"; // nested realm
                    break;
                case NodeKind::LinkStmt:
                case NodeKind::UseDecl:
                    break; // metadata only inside realm
                default:
                    // Rare: stray statement directly inside realm body
                    s << emit_stmt(*child) << "\n";
                    break;
            }
        }
        realm_stack_.pop_back();
        s << "} // namespace " << rname << "\n";
        return s.str();
    }

    // ── use Realm::member / use Realm::* → C++ using ──────────
    std::string emit_use(const ASTNode& n) {
        std::string path = n.value;
        bool is_wildcard = (path.size() >= 3 && path.substr(path.size()-3) == "::*");
        std::string core = is_wildcard ? path.substr(0, path.size()-3) : path;

        if (core.find("::") == std::string::npos && !is_wildcard) {
            return "// use " + path + " (no qualified path)";
        }

        // Sanitize each segment so reserved-keyword names (e.g. Util::double)
        // match the renaming applied by cpp_name() elsewhere
        std::vector<std::string> parts;
        size_t pos = 0, prev = 0;
        while ((pos = core.find("::", prev)) != std::string::npos) {
            parts.push_back(core.substr(prev, pos - prev));
            prev = pos + 2;
        }
        parts.push_back(core.substr(prev));
        std::string sanitized;
        for (size_t i = 0; i < parts.size(); i++) {
            if (i > 0) sanitized += "::";
            sanitized += cpp_name(parts[i]);
        }

        if (is_wildcard) return "using namespace " + sanitized + ";";
        return "using " + sanitized + ";";
    }

    // ── impl Nexus for Forge ──────────────────────────────────
    std::string emit_impl(const ASTNode& n) {
        // We generate the methods as forge member functions
        // This requires the forge to already have the struct defined
        std::ostringstream s;
        for (auto& method : n.children) {
            if (!method) continue;
            std::string ret = method->extra2.empty() ? "void" : cpp_type(method->extra2);
            s << ret << " " << cpp_type(n.extra) << "::" << cpp_name(method->value) << "(";
            bool first = true;
            for (auto& param : method->children) {
                if (!param || param->kind != NodeKind::FieldDecl) continue;
                // An explicit `self` first parameter (now parseable —
                // see parse_field_decl's SELF handling) must NOT
                // become a real C++ parameter here: this method is
                // emitted as a genuine out-of-line member function
                // definition (Type::method(...)), where the receiver
                // is C++'s own implicit `this`, not a declared
                // parameter. Skipping it mirrors the identical skip
                // in ir_lower.cpp's ImplDecl case (which handles it
                // differently — injecting its own separate implicit
                // self parameter — because XIL emits plain free
                // functions rather than real C++ member functions;
                // both paths arrive at "exactly one self, however the
                // method was written").
                if (param->value == "self") continue;
                if (!first) s << ", ";
                std::string t = param->extra.empty() ? "auto" : cpp_type(param->extra);
                s << t << " " << cpp_name(param->value);
                first = false;
            }
            // Must match the in-struct declaration in emit_forge:
            // `const` for real methods (callable on a `ref`
            // receiver), never for associated functions.
            s << ")" << (impl_member_is_assoc(*method) ? "" : " const")
              << " ";
            const ASTNode* body = nullptr;
            bool has_self = false;
            for (auto& child : method->children) {
                if (child && child->kind == NodeKind::Block) body = child.get();
                if (child && child->kind == NodeKind::FieldDecl && child->value == "self") has_self = true;
            }
            if (body) {
                std::vector<std::pair<std::string, std::pair<bool, std::string>>> saved_types;
                auto register_type = [&](const std::string& name, const std::string& type) {
                    if (name.empty() || type.empty() || type == "auto") return;
                    auto prev = var_types_.find(name);
                    saved_types.push_back({name, {prev != var_types_.end(),
                        prev != var_types_.end() ? prev->second : std::string()}});
                    var_types_[name] = strip_ownership(type);
                };
                register_type("self", n.extra);
                for (auto& param : method->children)
                    if (param && param->kind == NodeKind::FieldDecl && param->value != "self")
                        register_type(param->value, param->extra);
                rename_scopes_.emplace_back();
                rename_shadow("self");
                for (auto& param : method->children)
                    if (param && param->kind == NodeKind::FieldDecl)
                        rename_shadow(param->value);
                // If the method declared an explicit `self` parameter
                // (skipped above as a real C++ parameter — the
                // receiver is implicit `this` instead), any reference
                // to `self` inside the body needs something to
                // resolve to. Rather than rewrite every Identifier
                // "self" at emission time throughout emit_expr (which
                // would need to know it's inside a method body
                // specifically), inject a `self` alias for the
                // implicit `this` right after the opening brace —
                // self.value then just works as ordinary member
                // access on the alias, same as any other reference
                // type.
                // Methods are emitted here, not through emit_pulse, so the
                // enclosing return type that `?` needs must be set here too.
                const std::string saved_method_ret = cur_fn_ret_xp_;
                const bool saved_method_main = cur_fn_is_main_;
                cur_fn_ret_xp_ = method->extra2;
                cur_fn_is_main_ = false;
                std::string block_text = emit_block(*body);
                rename_scopes_.pop_back();
                for (auto& sp : saved_types) {
                    if (sp.second.first) var_types_[sp.first] = sp.second.second;
                    else var_types_.erase(sp.first);
                }
                cur_fn_ret_xp_ = saved_method_ret;
                cur_fn_is_main_ = saved_method_main;
                // The receiver is `this` for EVERY impl method, however it
                // was written: with an explicit `self` parameter, or — as
                // in the language book — with none.
                has_self = true;
                if (has_self) {
                    size_t brace = block_text.find('{');
                    if (brace != std::string::npos) {
                        // Methods are `const` in C++ so they can be
                        // called on a `ref` receiver (`const T&`),
                        // but XPhage mutability is sema's call, not
                        // C++ const's: a mutating method must still
                        // mutate the real receiver (not a copy), and
                        // calling one through a read-only `ref` is
                        // already XP3003 before codegen. So the
                        // `self` alias strips the C++ const back off;
                        // every self-field store / mutating call in
                        // the body goes through this alias (bare
                        // field names are not in scope in a method).
                        block_text.insert(brace + 1,
                            "\n    auto& self = const_cast<" +
                            cpp_type(n.extra) + "&>(*this);");
                    }
                }
                s << block_text;
            } else {
                s << "{}";
            }
            s << "\n";
        }
        return s.str();
    }

    // ── absorb "event" { body } → EventBus handler ────────────
    std::string emit_absorb(const ASTNode& n) {
        std::ostringstream s;
        s << "// absorb \"" << n.value << "\" registered at init\n";
        s << "static int _absorb_" << sanitize_id(n.value) << "_reg = [](){\n";
        s << "    EventBus::global().on(\"" << escape_str(n.value) << "\", "
          << "[](const std::unordered_map<std::string,std::string>& _evt) ";
        if (!n.children.empty() && n.children[0]) {
            // Emit block body
            s << "{\n";
            indent_level_++;
            for (auto& child : n.children[0]->children) {
                if (!child) continue;
                s << std::string((indent_level_) * 4, ' ') << emit_stmt(*child) << "\n";
            }
            indent_level_--;
            s << "    }";
        } else {
            s << "{}";
        }
        s << ");\n    return 0;\n}();\n";
        return s.str();
    }

    // ── Block { stmts } ──────────────────────────────────────
    std::string emit_block(const ASTNode& n) {
        std::ostringstream s;
        s << "{\n";
        indent_level_++;
        rename_scopes_.emplace_back();
        for (auto& child : n.children) {
            if (!child) continue;
            emit_line_directive(s, *child);
            s << indent() << emit_stmt(*child) << "\n";
        }
        rename_scopes_.pop_back();
        indent_level_--;
        s << indent() << "}";
        return s.str();
    }

    // ── Capsule block (Lysogen Phase 2) ───────────────────────
    // A scoped block whose first declaration is the arena guard:
    // every exit path runs the guard destructor, so the arena
    // is bulk-released exactly at the capsule boundary.
    std::string emit_capsule(const ASTNode& n) {
        std::ostringstream s;
        s << "{\n";
        indent_level_++;
        s << indent() << "_xp_capsule_guard _xp_capsule_"
          << capsule_counter_++ << ";";
        if (!n.value.empty()) s << "  // capsule " << n.value;
        s << "\n";
        if (!n.children.empty() && n.children[0]) {
            rename_scopes_.emplace_back();
            for (auto& child : n.children[0]->children) {
                if (!child) continue;
                emit_line_directive(s, *child);
                s << indent() << emit_stmt(*child) << "\n";
            }
            rename_scopes_.pop_back();
        }
        indent_level_--;
        s << indent() << "}";
        return s.str();
    }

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
    void emit_line_directive(std::ostringstream& s, const ASTNode& n) {
        if (n.span.line == 0 || n.span.file.empty()) return;
        // #line points at the line the directive describes, i.e.
        // the *next* line of output — which is exactly this
        // statement, since the directive is emitted right before it.
        s << "#line " << n.span.line << " \"" << escape_str(n.span.file) << "\"\n";
    }

    // ── Statement dispatch ────────────────────────────────────
    std::string emit_stmt(const ASTNode& n) {
        switch (n.kind) {
            case NodeKind::BeamStmt:    return emit_beam(n);
            case NodeKind::BypassStmt:  return emit_bypass(n);
            case NodeKind::QuantumStmt: return emit_quantum(n);
            case NodeKind::ScanStmt:    return emit_scan(n);
            case NodeKind::ChronosStmt: return emit_chronos(n);
            case NodeKind::EtherStmt:   return "// ether: net call — link with net stdlib";
            case NodeKind::AtomDecl:    return emit_var_decl(n, true);
            case NodeKind::ShadowDecl:  return emit_var_decl(n, false);
            case NodeKind::TupleDestructure: return emit_tuple_destructure(n);
            case NodeKind::ConstDecl:   return emit_const_decl(n);
            case NodeKind::FluxDecl: {
                // A flux declared inside a block is a LOCAL Flux<T>,
                // not the module global its name may share: register
                // an identity rename so is_flux_ref still appends
                // `.value`, while is_live_global treats it as a real
                // (snapshot) closure capture. The initializer is
                // emitted first, so it still reads any outer binding.
                std::string decl = emit_flux_decl(n);
                if (!rename_scopes_.empty() && !n.value.empty()) {
                    rename_scopes_.back()[n.value] = cpp_name(n.value);
                    if (!n.extra.empty())
                        var_types_[n.value] = strip_ownership(n.extra);
                }
                return decl;
            }
            case NodeKind::GlobalDecl:  return "// global " + n.value + " already declared";
            case NodeKind::IfStmt:      return emit_if(n);
            case NodeKind::WhileStmt:   return emit_while(n);
            case NodeKind::ForStmt:     return emit_for(n);
            case NodeKind::ReturnStmt:  return emit_return(n);
            case NodeKind::BreakStmt:   return "break;";
            case NodeKind::ContinueStmt:return "continue;";
            case NodeKind::ProbeStmt:   return emit_probe(n);
            case NodeKind::EmitStmt:    return emit_emit(n);
            case NodeKind::AbsorbStmt:  return emit_absorb(n);
            case NodeKind::VortexStmt:  return emit_vortex(n);
            case NodeKind::YieldStmt:   return emit_yield(n);
            case NodeKind::ExprStmt: {
                if (n.children.empty()) return ";";
                return emit_expr(n.children[0]) + ";";
            }
            case NodeKind::Block:       return emit_block(n);
            case NodeKind::LinkStmt:    return "// ~link \"" + n.value + "\"";
            case NodeKind::PulseDecl:
            case NodeKind::AsyncPulseDecl: return emit_pulse(n);
            case NodeKind::ForgeDecl:   return emit_forge(n);
            case NodeKind::EnumDecl:    return emit_enum(n);
            case NodeKind::NexusDecl:   return emit_nexus(n);
            case NodeKind::ImplDecl:    return emit_impl(n);
            case NodeKind::UseDecl:     return emit_use(n);
            case NodeKind::RealmDecl:   return emit_realm(n);
            case NodeKind::ExternDecl:  return emit_extern(n);
            case NodeKind::UnsafeBlock: return n.children.empty() ? "{}" : emit_block(*n.children[0]);
            case NodeKind::CapsuleBlock: return emit_capsule(n);
            default:
                return "/* unknown stmt kind " + std::to_string((int)n.kind) + " */;";
        }
    }

    // ── Variable declarations ─────────────────────────────────
    std::string emit_var_decl(const ASTNode& n, bool is_const) {
        // atom (is_const == true) maps to XPhage's own
        // "no-reassignment" convention, not to C++ const-correctness
        // — those are different things. A struct value with impl
        // methods that mutate self (e.g. the language book's
        // `from_json` example, which assigns self.title/self.content/
        // self.author) needs a non-const receiver to call such a
        // method on at all; XPhage has no separate "atom of a type
        // whose methods might mutate" restriction the way Rust's
        // `mut` split enforces, so emitting a real C++ `const` here
        // would reject perfectly valid XPhage programs (a `const
        // struct` can't call a non-const member function, C++ error,
        // not an XPhage-level one) rather than just prevent
        // reassignment the way `atom` is actually meant to. Only
        // scalar/string atoms (never spawn-constructed) still get
        // `const` — for those, "no reassignment" and "no mutation"
        // coincide, so the stricter C++ mapping doesn't cost anything
        // real.
        bool spawn_constructed = !n.children.empty() && n.children[0] &&
                                  n.children[0]->kind == NodeKind::SpawnExpr;
        // `const` only when the value is PROVABLY a scalar/string. The old
        // rule exempted just a direct `spawn`; an atom initialized from a call
        // that returns a struct (`atom c = box.rebox(9)`, `atom t = make_todo()`)
        // kept a C++ `const` and then rejected every method call on it. The
        // no-reassignment guarantee does not depend on C++ const at all —
        // the semantic analyzer already rejects it (XP2030).
        auto is_scalar_type = [&](const std::string& t) {
            return t == "int" || t == "float" || t == "bool" || t == "str" || t == "char" ||
                   t == "i8" || t == "i16" || t == "i32" || t == "isize" ||
                   t == "u8" || t == "u16" || t == "u32" || t == "u64" || t == "usize" || t == "f32";
        };
        bool known_scalar = false;
        if (!n.extra.empty()) {
            known_scalar = is_scalar_type(strip_ownership(n.extra));
        } else if (!n.children.empty() && n.children[0] && !spawn_constructed) {
            known_scalar = is_scalar_type(strip_ownership(init_type_of(*n.children[0])));
        }
        std::string type_kw = (is_const && !spawn_constructed && known_scalar) ? "const " : "";
        // A closure binding with no annotation still needs its real
        // std::function type (auto would deduce it too, but the
        // explicit type is what later assignments check against).
        std::string declared = n.extra;
        if (declared.empty() && !n.children.empty() && n.children[0]) {
            std::string it = init_type_of(*n.children[0]);
            if (fntype::is_fn_type(it)) declared = it;
        }
        std::string type = declared.empty() ? "auto" : cpp_type(declared);
        // Emit the initializer BEFORE registering the new local: in
        // `shadow n = n + 1` inside a closure, the initializer reads
        // the captured outer `n`; only afterwards does the local
        // shadow it.
        std::string init;
        if (!n.children.empty() && n.children[0])
            init = " = " + emit_expr(n.children[0]);
        if (!declared.empty()) {
            var_types_[n.value] = strip_ownership(declared);
        } else if (spawn_constructed && n.children[0]) {
            var_types_[n.value] = n.children[0]->value;
        } else if (!n.children.empty() && n.children[0]) {
            std::string it = init_type_of(*n.children[0]);
            if (!it.empty()) var_types_[n.value] = strip_ownership(it);
        }
        rename_shadow(n.value);
        return type_kw + type + " " + cpp_name(n.value) + init + ";";
    }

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
    std::string emit_tuple_destructure(const ASTNode& n) {
        if (n.children.empty()) return "/* empty tuple destructure */";
        size_t init_idx = n.children.size() - 1;
        std::ostringstream s;
        std::string tmp = "_xp_tup_" + std::to_string(reinterpret_cast<uintptr_t>(&n));
        std::string init_type = init_type_of(*n.children[init_idx]);
        s << "auto " << tmp << " = " << emit_expr(n.children[init_idx]) << ";";
        bool is_atom = (n.value == "atom");
        std::vector<std::string> elems;
        {
            std::string t = strip_ownership(init_type);
            if (t.size() >= 2 && t.front() == '(' && t.back() == ')')
                elems = fntype::split_top_level(t.substr(1, t.size() - 2));
        }
        for (size_t i = 0; i < init_idx; i++) {
            if (!n.children[i]) continue;
            s << " " << (is_atom ? "const " : "") << "auto " << cpp_name(n.children[i]->value)
              << " = std::get<" << i << ">(" << tmp << ");";
            if (i < elems.size()) var_types_[n.children[i]->value] = strip_ownership(elems[i]);
            rename_shadow(n.children[i]->value);
        }
        return s.str();
    }

    std::string emit_const_decl(const ASTNode& n) {
        std::string type = n.extra.empty() ? "auto" : cpp_type(n.extra);
        std::string decl = "constexpr " + type + " " + cpp_name(n.value);
        if (!n.children.empty()) decl += " = " + emit_expr(n.children[0]);
        return decl + ";";
    }

    std::string emit_flux_decl(const ASTNode& n) {
        std::string type = n.extra.empty() ? "auto" : cpp_type(n.extra);
        std::string decl = "Flux<" + type + "> " + cpp_name(n.value);
        if (!n.children.empty()) decl += "{" + emit_expr(n.children[0]) + "}";
        return decl + ";";
    }

    // Forward declaration for a module/realm flux global, emitted
    // before the Types section so forge field defaults (and the
    // closures in them, which resolve globals live) can name it
    // while its definition stays deferred. Empty when the flux
    // has no declared type to declare.
    std::string emit_flux_extern_decl(const ASTNode& n) {
        if (n.extra.empty() || n.value.empty()) return "";
        return "extern Flux<" + cpp_type(strip_ownership(n.extra)) + "> " +
               cpp_name(n.value) + ";\n";
    }

    // ── beam → std::cout ─────────────────────────────────────
    std::string emit_beam(const ASTNode& n) {
        if (n.children.empty()) return "std::cout << std::endl;";
        return "std::cout << _xp_show(" + emit_expr(n.children[0]) + ") << std::endl;";
    }

    // ── bypass → std::system ─────────────────────────────────
    std::string emit_bypass(const ASTNode& n) {
        if (n.children.empty()) return "// bypass: no cmd";
        return "std::system(static_cast<std::string>(" + emit_expr(n.children[0]) + ").c_str());";
    }

    // ── quantum → std::thread ────────────────────────────────
    std::string emit_quantum(const ASTNode& n) {
        std::ostringstream s;
        s << "std::thread([&]() ";
        if (!n.children.empty() && n.children[0] && n.children[0]->kind == NodeKind::Block) {
            s << emit_block(*n.children[0]);
        } else if (!n.value.empty()) {
            s << "{ std::cout << \"[quantum] \" << \"" << escape_str(n.value) << "\" << std::endl; }";
        } else {
            s << "{}";
        }
        s << ").detach();";
        return s.str();
    }

    // ── scan → std::cin ───────────────────────────────────────
    std::string emit_scan(const ASTNode& n) {
        if (n.value.empty()) return "// scan: no variable";
        return "std::cin >> " + ident_cpp(n.value) + ";";
    }

    // ── chronos → std::this_thread::sleep_for ────────────────
    std::string emit_chronos(const ASTNode& n) {
        std::string dur = n.children.empty() ? "0" : emit_expr(n.children[0]);
        return "std::this_thread::sleep_for(std::chrono::milliseconds(" + dur + "));";
    }

    // ── if / elif / else ─────────────────────────────────────
    std::string emit_if(const ASTNode& n) {
        if (n.children.size() < 2) return "// malformed if";
        std::ostringstream s;
        s << "if (" << emit_expr(n.children[0]) << ") ";
        s << emit_block(*n.children[1]);
        for (size_t i = 2; i < n.children.size(); i++) {
            auto& child = n.children[i];
            if (!child) continue;
            if (child->kind == NodeKind::ElifStmt) {
                s << " else if (" << emit_expr(child->children[0]) << ") ";
                s << emit_block(*child->children[1]);
            } else if (child->kind == NodeKind::ElseStmt) {
                s << " else ";
                s << emit_block(*child->children[0]);
            }
        }
        return s.str();
    }

    // ── while ────────────────────────────────────────────────
    std::string emit_while(const ASTNode& n) {
        if (n.children.size() < 2) return "// malformed while";
        return "while (" + emit_expr(n.children[0]) + ") " + emit_block(*n.children[1]);
    }

    // ── for var in iterable ───────────────────────────────────
    std::string emit_for(const ASTNode& n) {
        if (n.children.size() < 2) return "// malformed for";
        std::string loop_var = cpp_name(n.value);
        auto& iterable = n.children[0];
        // Iterable first (it may read a captured variable the loop
        // variable shadows), then the loop variable shadows captures
        // for the body. var_types_ likewise, restored afterwards.
        std::string iter_type = resolve_var_type(*iterable);
        auto saved_type = var_types_.find(n.value);
        std::pair<bool, std::string> saved = {
            saved_type != var_types_.end(),
            saved_type != var_types_.end() ? saved_type->second : std::string()};
        std::string head;
        if (iterable && iterable->kind == NodeKind::RangeExpr) {
            std::string start = emit_expr(iterable->children[0]);
            std::string end   = emit_expr(iterable->children[1]);
            auto vt = n.attrs.find("var_ty");
            std::string vtype = vt != n.attrs.end() ? cpp_type(vt->second) : "long long";
            head = "for (" + vtype + " " + loop_var + " = " + start + "; " +
                   loop_var + " < " + end + "; ++" + loop_var + ") ";
            var_types_[n.value] = vt != n.attrs.end() ? vt->second : "int";
        } else {
            // Snapshot semantics, matching XIL/LLVM: the iterable is
            // copied once before iteration, so mutating the original
            // Vec inside the body does not affect the iteration (and
            // cannot invalidate iterators). Elements are copies too;
            // a closure element still shares its environment.
            std::string snap = "_xp_for_snap_" +
                std::to_string(reinterpret_cast<uintptr_t>(&n));
            // recv_expr, not emit_expr: a flux Vec's stored value
            // is `<name>.value`; iterating the Flux<T> wrapper
            // itself has no begin/end.
            head = "{ auto " + snap + " = " + recv_expr(*iterable) +
                   "; for (auto " + loop_var + " : " + snap + ") ";
            auto args = coll_args(iter_type);
            if (iter_type.compare(0, 4, "Vec<") == 0 && args.size() == 1)
                var_types_[n.value] = args[0];
        }
        rename_scopes_.emplace_back();
        rename_shadow(n.value);
        std::string body = emit_block(*n.children[1]);
        rename_scopes_.pop_back();
        if (saved.first) var_types_[n.value] = saved.second;
        else var_types_.erase(n.value);
        if (!(iterable && iterable->kind == NodeKind::RangeExpr))
            return head + body + " }";
        return head + body;
    }

    // ── return ────────────────────────────────────────────────
    std::string emit_return(const ASTNode& n) {
        if (!n.children.empty())
            return "return " + emit_expr(n.children[0]) + ";";
        // Bare `return`: allowed everywhere, with one meaning on
        // every backend. In main it exits 0 (C++ main returns int
        // whatever XPhage declared, so a plain `return;` there was
        // a C++ compile error); in a void pulse it is `return;`;
        // in a value pulse it returns the type's default value
        // (0 / 0.0 / false / "" / empty container), matching the
        // XIL emitter's `return {};` and LLVM's null value for the
        // return type. Spelled through a value-initialised local
        // because neither `return T{};` nor `return T();` is valid
        // C++ for a multi-word type (`long long`, XPhage's int).
        if (cur_fn_is_main_) return "return 0;";
        if (cur_fn_ret_xp_.empty() || cur_fn_ret_xp_ == "void" ||
            cur_fn_ret_xp_ == "auto")
            return "return;";
        return "return []{ " + cpp_type(cur_fn_ret_xp_) +
               " _xp_default{}; return _xp_default; }();";
    }

    // ── probe → if/else chain ────────────────────────────────
    std::string emit_probe(const ASTNode& n) {
        if (n.children.empty()) return "// probe: no subject";
        std::string subj = emit_expr(n.children[0]);
        std::string tmp = "_probe_" + std::to_string(reinterpret_cast<uintptr_t>(&n));
        std::ostringstream s;
        s << "{ auto " << tmp << " = " << subj << ";\n";
        bool first = true;
        for (size_t i = 1; i < n.children.size(); i++) {
            auto& arm = n.children[i];
            if (!arm || arm->kind != NodeKind::ProbeArm) continue;
            // Probe bindings registered in var_types_ for this arm's
            // body emission (restored after it): without this, a
            // binding whose payload is a Vec/Map/Set got a correct
            // C++ `auto` declaration but method calls on it
            // (.len()/.get()/...) were emitted raw, because the
            // method dispatch resolves receivers through var_types_.
            std::vector<std::pair<std::string, std::pair<bool, std::string>>> saved_bindings;
            std::vector<std::string> arm_bindings;
            s << indent();
            if (!first) s << "else ";
            // An enum-qualified pattern ("EnumName.Variant", optionally
            // with a binding for a data-carrying variant — see
            // parse_probe_stmt) needs a tag comparison against the
            // subject's concrete enum representation, not the plain
            // value-equality check a literal/identifier pattern uses.
            // Detected the same way MemberExpr/CallExpr detect
            // variant-construction: checking whether the pattern's
            // prefix (before the first '.') names a known enum.
            size_t dot = arm->value.rfind('.');
            std::string enum_name = (dot == std::string::npos) ? "" : arm->value.substr(0, dot);
            bool is_enum_pattern = !enum_name.empty() && enum_decls_.count(enum_name) > 0;
            if (is_enum_pattern) {
                std::string variant_name = arm->value.substr(dot + 1);
                std::string cpp_enum = cpp_type(enum_name);
                std::string cpp_variant = cpp_name(variant_name);
                s << "if (" << tmp << ".xp_tag == " << cpp_enum << "::XpTag::" << cpp_variant << ") {\n";
                indent_level_++;
                auto bit = arm->attrs.find("bindings");
                if (bit != arm->attrs.end() && !bit->second.empty()) {
                    // Bind every named payload field. A single-field
                    // variant stores its value directly as the variant
                    // alternative; a multi-field variant (`Point(int,
                    // int)`) stores a std::tuple (see emit_enum), so field
                    // j is std::get<j> of that tuple. Previously only the
                    // FIRST name was bound, and to the whole alternative,
                    // so `diverge Msg.Point(x, y)` bound x to the tuple
                    // and never declared y ("'y' was not declared").
                    // Real C++ scoping here (unlike the XIL path's
                    // goto-based control flow) lets each local be
                    // declared directly inside the if block.
                    std::vector<std::string> bnames;
                    {
                        const std::string& joined = bit->second;
                        size_t start = 0;
                        while (start <= joined.size()) {
                            size_t comma = joined.find(',', start);
                            std::string nm = joined.substr(
                                start, comma == std::string::npos ? std::string::npos : comma - start);
                            if (!nm.empty()) bnames.push_back(nm);
                            if (comma == std::string::npos) break;
                            start = comma + 1;
                        }
                    }
                    // Find the variant's index within its enum decl (which
                    // std::variant alternative), and how many payload
                    // fields it declares.
                    auto eit = enum_decls_.find(enum_name);
                    size_t idx = 0;
                    size_t nfields = 0;
                    if (eit != enum_decls_.end()) {
                        size_t k = 0;
                        for (auto& v : eit->second->children) {
                            if (v && v->kind == NodeKind::EnumVariant) {
                                if (v->value == variant_name) { idx = k; nfields = v->children.size(); break; }
                                k++;
                            }
                        }
                    }
                    if (nfields > 1) {
                        for (size_t bj = 0; bj < bnames.size() && bj < nfields; bj++) {
                            s << indent() << "auto " << cpp_name(bnames[bj]) << " = std::get<" << bj
                              << ">(std::get<" << idx << ">(" << tmp << ".payload));\n";
                        }
                    } else if (!bnames.empty()) {
                        s << indent() << "auto " << cpp_name(bnames[0]) << " = std::get<" << idx
                          << ">(" << tmp << ".payload);\n";
                    }
                    arm_bindings = bnames;
                    // Register each binding's payload type (the
                    // variant field's declared type) for the arm
                    // body; restored after the body is emitted.
                    if (eit != enum_decls_.end()) {
                        for (auto& v : eit->second->children) {
                            if (!v || v->kind != NodeKind::EnumVariant || v->value != variant_name) continue;
                            for (size_t bj = 0; bj < bnames.size() && bj < v->children.size(); bj++) {
                                if (!v->children[bj] || v->children[bj]->extra.empty()) continue;
                                auto prev = var_types_.find(bnames[bj]);
                                saved_bindings.push_back({bnames[bj],
                                    {prev != var_types_.end(),
                                     prev != var_types_.end() ? prev->second : std::string()}});
                                var_types_[bnames[bj]] = strip_ownership(v->children[bj]->extra);
                            }
                            break;
                        }
                    }
                }
            } else if (arm->value == "_") {
                s << "{ // wildcard\n";
                indent_level_++;
            } else {
                s << "if (" << tmp << " == ";
                // string vs number
                bool is_str = !arm->value.empty() &&
                    (arm->value.front() == '"' || isalpha(arm->value.front()) || arm->value.front() == '_');
                if (is_str && arm->value != "true" && arm->value != "false")
                    s << "std::string(\"" << escape_str(arm->value) << "\")";
                else
                    s << arm->value;
                s << ") {\n";
                indent_level_++;
            }
            rename_scopes_.emplace_back();
            for (auto& bn : arm_bindings) rename_shadow(bn);
            if (!arm->children.empty()) {
                if (arm->children[0]->kind == NodeKind::Block)
                    s << indent() << emit_block(*arm->children[0]) << "\n";
                else
                    s << indent() << emit_expr(arm->children[0]) << ";\n";
            }
            rename_scopes_.pop_back();
            for (auto& sb : saved_bindings) {
                if (sb.second.first) var_types_[sb.first] = sb.second.second;
                else var_types_.erase(sb.first);
            }
            indent_level_--;
            s << indent() << "}\n";
            first = false;
            // First-match semantics (the IR backends' probe
            // lowering): a wildcard arm matches everything, so
            // arms after it are unreachable. Emitting them as
            // further `else` branches produced invalid C++
            // ("else without a previous if") — found by the
            // Phase 7 formal-core differential test, which
            // generates wildcard arms in any position.
            if (arm->value == "_") break;
        }
        s << indent() << "}";
        return s.str();
    }

    // ── emit → EventBus::global().emit(...) ───────────────────
    std::string emit_emit(const ASTNode& n) {
        std::ostringstream s;
        s << "EventBus::global().emit(\"" << escape_str(n.value) << "\", {";
        bool first = true;
        for (auto& [k, v] : n.attrs) {
            if (!first) s << ", ";
            s << "{\"" << escape_str(k) << "\", " << v << "}";
            first = false;
        }
        s << "});";
        return s.str();
    }

    // ── vortex → try/catch ───────────────────────────────────
    std::string emit_vortex(const ASTNode& n) {
        std::ostringstream s;
        s << "try ";
        if (!n.children.empty()) s << emit_block(*n.children[0]);
        if (n.children.size() > 1) {
            std::string evar = n.value.empty() ? "_ex_" : n.value;
            s << " catch (const std::exception& " << evar << ") ";
            rename_scopes_.emplace_back();
            rename_shadow(evar);
            s << emit_block(*n.children[1]);
            rename_scopes_.pop_back();
        }
        return s.str();
    }

    // ── yield → co_yield (requires coroutine support) ────────
    std::string emit_yield(const ASTNode& n) {
        if (n.children.empty()) return "co_return;";
        return "co_yield " + emit_expr(n.children[0]) + ";";
    }

    // A named pulse used as a closure value. Plain/realm pulses
    // convert from their function pointer; an associated function
    // is a C++ member function, so it gets a forwarding lambda.
    std::string emit_pulse_value(const ASTNode& n) {
        std::string fn_type = n.attrs.at("pulse_value");
        std::string name = n.attrs.count("pulse_name") ? n.attrs.at("pulse_name") : n.value;
        std::vector<std::string> parts;
        size_t pos = 0, prev = 0;
        while ((pos = name.find("::", prev)) != std::string::npos) {
            parts.push_back(name.substr(prev, pos - prev));
            prev = pos + 2;
        }
        parts.push_back(name.substr(prev));
        std::string qualified;
        for (size_t i = 0; i < parts.size(); i++) {
            if (i) qualified += "::";
            qualified += cpp_name(parts[i]);
        }
        bool assoc = n.attrs.count("pulse_kind") && n.attrs.at("pulse_kind") == "assoc";
        if (assoc && parts.size() >= 2) {
            // Assoc functions are hoisted to free functions
            // Type__fn (Realm::Type__fn), not C++ members.
            qualified.clear();
            for (size_t i = 0; i + 2 < parts.size(); i++) {
                if (i) qualified += "::";
                qualified += cpp_name(parts[i]);
            }
            if (!qualified.empty()) qualified += "::";
            qualified += cpp_name(parts[parts.size() - 2]) + "__" +
                         cpp_name(parts.back());
            return cpp_type(fn_type) + "(&" + qualified + ")";
        }
        if (!assoc)
            return cpp_type(fn_type) + "(&" + qualified + ")";
        std::vector<std::string> ps;
        std::string r;
        fntype::split_fn_type(fn_type, ps, r);
        std::string sig, args;
        for (size_t i = 0; i < ps.size(); i++) {
            if (i) { sig += ", "; args += ", "; }
            sig += cpp_type(ps[i]) + " _xp_a" + std::to_string(i);
            args += "_xp_a" + std::to_string(i);
        }
        return cpp_type(fn_type) + "([](" + sig + ") -> " + cpp_type(r) +
               " { return " + qualified + "(" + args + "); })";
    }

    // Call through a closure value, with the empty-closure guard:
    // a default-constructed closure (bare `return`, forge field
    // default) panics with a named message instead of throwing
    // std::bad_function_call. The callee is evaluated once.
    std::string emit_closure_call(const std::string& callee_expr,
                                  const std::vector<std::string>& args) {
        std::string joined;
        for (size_t i = 0; i < args.size(); i++) {
            if (i) joined += ", ";
            joined += args[i];
        }
        return "[&]{ auto&& _xp_f = (" + callee_expr +
               "); if (!_xp_f) panic(\"called an empty closure "
               "(it was never assigned a value)\"); return _xp_f(" + joined + "); }()";
    }

    // ── Expression emission ───────────────────────────────────
    std::string emit_expr(const ASTNodePtr& n) {
        if (!n) return "/* null expr */";
        return emit_expr_node(*n);
    }

    std::string emit_expr_node(const ASTNode& n) {
        switch (n.kind) {
            case NodeKind::CharLit:
                return "static_cast<char32_t>(" + n.value + ")";
            case NodeKind::IntLit: {
                auto t = n.attrs.find("ty");
                if (t == n.attrs.end()) {
                    // An unsuffixed literal is the language's `int`, which is 64-bit.
                    // Emitted bare, C++ gives it type `int` (32-bit), and since
                    // `shadow n = 0` becomes `auto n = 0;` the variable itself was a
                    // 32-bit int that silently wrapped past 2^31 (only on this
                    // backend; XIL and LLVM were already 64-bit). `LL` makes `auto`
                    // deduce long long; a value past i64's max needs `ULL`.
                    unsigned long long uv = std::strtoull(n.value.c_str(), nullptr, 0);
                    bool past_i64 = uv > 9223372036854775807ULL;
                    return n.value + (past_i64 ? "ULL" : "LL");
                }
                // a typed literal is an exact value of its type (ULL: values past i64's max)
                return "static_cast<" + cpp_type(t->second) + ">(" + n.value + "ULL)";
            }
            case NodeKind::FloatLit: {
                auto t = n.attrs.find("ty");
                if (t == n.attrs.end()) return n.value;
                return "static_cast<" + cpp_type(t->second) + ">(" + n.value + ")";
            }
            case NodeKind::BoolLit:   return n.value;
            case NodeKind::NullLit:   return "nullptr";
            case NodeKind::StringLit:
                return xp_cpp_string_literal(n.value);
            case NodeKind::FStringLit:
                return emit_fstring(n.value, &n.children);
            case NodeKind::Identifier:
                if (n.attrs.count("pulse_value")) return emit_pulse_value(n);
                // An extern name used as a value refers to the
                // `_xp_extern_` alias declaration (emit_extern) --
                // unless a local/parameter/global of the same name
                // shadows it (core's pow_int(base, exp) beside
                // libm exp is the case that bit).
                if (extern_str_params_.count(n.value) &&
                    !var_types_.count(n.value) &&
                    !global_types_.count(n.value))
                    return extern_cpp_name(n.value);
                return ident_cpp(n.value);
            case NodeKind::PathExpr: {
                if (n.attrs.count("pulse_value")) return emit_pulse_value(n);
                // Realm::Enum::Variant (fieldless construction).
                {
                    size_t cc = n.value.rfind("::");
                    if (cc != std::string::npos &&
                        enum_decls_.count(n.value.substr(0, cc)))
                        return cpp_type(n.value.substr(0, cc)) + "::make_" +
                               cpp_name(n.value.substr(cc + 2)) + "()";
                }
                // Realm::member — sanitize each segment independently
                // so it matches any C++-reserved-keyword renaming
                // applied to the realm/namespace declaration itself.
                std::vector<std::string> parts;
                size_t pos = 0, prev = 0;
                while ((pos = n.value.find("::", prev)) != std::string::npos) {
                    parts.push_back(n.value.substr(prev, pos - prev));
                    prev = pos + 2;
                }
                parts.push_back(n.value.substr(prev));
                std::string out;
                for (size_t i = 0; i < parts.size(); i++) {
                    if (i > 0) out += "::";
                    out += cpp_name(parts[i]);
                }
                return out;
            }

            case NodeKind::BinaryOp: {
                if (n.children.size() < 2) return "/* bad binop */";
                std::string op = n.value;
                // and/or → &&/||
                if (op == "and") op = "&&";
                if (op == "or")  op = "||";
                if (op == "not") return "!(" + emit_expr(n.children[0]) + ")";
                // Typed (sized) operands: the numeric typer recorded the type both
                // sides share. Arithmetic wraps at that width (narrow types are
                // promoted to int by C++, so the result is cast back); shifts mask
                // the count. Comparisons need nothing beyond the operands' own types.
                {
                    auto ot = n.attrs.find("opty");
                    if (ot != n.attrs.end()) {
                        std::string C = cpp_type(ot->second);
                        std::string l = emit_expr(n.children[0]), r = emit_expr(n.children[1]);
                        if (op == "<<") return "_xp_shl<" + C + ">(" + l + ", " + r + ")";
                        if (op == ">>") return "_xp_shr<" + C + ">(" + l + ", " + r + ")";
                        if (op == "/" || op == "%")
                            return "_xp_" + std::string(op == "/" ? "idiv" : "imod") +
                                   "<" + C + ">(" + l + ", " + r + ")";
                        if (op == "+" || op == "-" || op == "*" ||
                            op == "&" || op == "|" || op == "^")
                            return "static_cast<" + C + ">(" + l + " " + op + " " + r + ")";
                        return "(" + l + " " + op + " " + r + ")";
                    }
                }
                if (op == "/" || op == "%")
                    return "_xp_" + std::string(op == "/" ? "div" : "mod") + "(" +
                           emit_expr(n.children[0]) + ", " + emit_expr(n.children[1]) + ")";
                // Bitwise operators pass through directly
                // << >> ^ & | are valid C++ operators
                return "(" + emit_expr(n.children[0]) + " " + op + " " + emit_expr(n.children[1]) + ")";
            }

            case NodeKind::UnaryOp:
                if (n.children.empty()) return n.value;
                {
                    auto t = n.attrs.find("ty");
                    if (t != n.attrs.end() && (n.value == "-" || n.value == "~"))
                        return "static_cast<" + cpp_type(t->second) + ">(" + n.value +
                               emit_expr(n.children[0]) + ")";
                }
                if (n.value == "~") return "(~" + emit_expr(n.children[0]) + ")";
                return "(" + n.value + emit_expr(n.children[0]) + ")";

            case NodeKind::AssignExpr: {
                if (n.children.size() < 2) return "/* bad assign */";
                std::string op = n.value; // =, +=, -=, *=, /=
                // String append fast path: `s = s + rhs` (pure
                // rhs, same place) emits `s += rhs` so the
                // std::string grows amortized instead of copying
                // whole every iteration. `s += rhs` already emits
                // the C++ compound form below. The purity rule
                // matches the other backends (the general form
                // reads s before evaluating rhs).
                const ASTNode* append_rhs_node = nullptr;
                if (op == "=" && n.children[0] && n.children[1]) {
                    const ASTNode& r = *n.children[1];
                    std::function<bool(const ASTNode&)> pure =
                        [&](const ASTNode& e) -> bool {
                        if (e.kind == NodeKind::CallExpr ||
                            e.kind == NodeKind::AssignExpr ||
                            e.kind == NodeKind::ProcExpr ||
                            e.kind == NodeKind::AwaitExpr)
                            return false;
                        for (auto& c : e.children)
                            if (c && !pure(*c)) return false;
                        return true;
                    };
                    std::function<bool(const ASTNode&, const ASTNode&)> same =
                        [&](const ASTNode& a, const ASTNode& b) -> bool {
                        if (a.kind != b.kind) return false;
                        if (a.kind == NodeKind::Identifier)
                            return a.value == b.value;
                        if (a.kind == NodeKind::MemberExpr)
                            return a.value == b.value &&
                                   a.children.size() == 1 &&
                                   b.children.size() == 1 &&
                                   a.children[0] && b.children[0] &&
                                   same(*a.children[0], *b.children[0]);
                        if (a.kind == NodeKind::IndexExpr)
                            return a.children.size() == 2 &&
                                   b.children.size() == 2 &&
                                   a.children[0] && b.children[0] &&
                                   a.children[1] && b.children[1] &&
                                   same(*a.children[0], *b.children[0]) &&
                                   a.children[1]->kind ==
                                       b.children[1]->kind &&
                                   a.children[1]->value ==
                                       b.children[1]->value &&
                                   (a.children[1]->kind ==
                                        NodeKind::Identifier ||
                                    a.children[1]->kind ==
                                        NodeKind::IntLit);
                        return false;
                    };
                    if (r.kind == NodeKind::BinaryOp && r.value == "+" &&
                        r.children.size() == 2 && r.children[0] &&
                        r.children[1] &&
                        same(*n.children[0], *r.children[0]) &&
                        pure(*r.children[1]) &&
                        (strip_ownership(resolve_var_type(*n.children[0])) ==
                             "str" ||
                         strip_ownership(resolve_var_type(*r.children[1])) ==
                             "str" ||
                         r.children[1]->kind == NodeKind::StringLit))
                        append_rhs_node = r.children[1].get();
                }
                {
                    auto ot = n.attrs.find("opty");
                    if (ot != n.attrs.end() && (op == "<<=" || op == ">>=")) {
                        std::string lhs = emit_expr(n.children[0]);
                        return lhs + " = _xp_" + (op == "<<=" ? "shl" : "shr") + "<" + cpp_type(ot->second) +
                               ">(" + lhs + ", " + emit_expr(n.children[1]) + ")";
                    }
                }
                // `v[i] = x`: the bounds-checked get returns a copy,
                // so index assignment needs its own emission that
                // writes through a reference (receiver/index once).
                if (n.children[0] && n.children[0]->kind == NodeKind::IndexExpr &&
                    n.children[0]->children.size() >= 2) {
                    auto& idx = n.children[0];
                    std::string rvt = resolve_var_type(*idx->children[0]);
                    if (rvt.compare(0, 4, "Vec<") == 0) {
                        std::string recv = recv_expr(*idx->children[0]);
                        std::string at = emit_expr(idx->children[1]);
                        std::string rhs = append_rhs_node
                            ? emit_expr_node(*append_rhs_node)
                            : emit_expr(n.children[1]);
                        std::string store = append_rhs_node
                            ? "_xp_v[(size_t)_xp_i] += _xp_rhs;"
                            : op == "="
                            ? "_xp_v[(size_t)_xp_i] = _xp_rhs;"
                            : (op == "/=" || op == "%=")
                                ? "_xp_v[(size_t)_xp_i] = _xp_" +
                                  std::string(op == "/=" ? "div" : "mod") +
                                  "(_xp_v[(size_t)_xp_i], _xp_rhs);"
                                : "_xp_v[(size_t)_xp_i] " + op + " _xp_rhs;";
                        return "[&]{ auto&& _xp_v = (" + recv +
                               "); auto _xp_i = (long long)(" + at +
                               "); if (_xp_i < 0 || _xp_i >= (long long)_xp_v.size())"
                               " panic(\"Vec.set: index out of range\");"
                               " auto _xp_rhs = (" + rhs + "); " + store +
                               " return _xp_v[(size_t)_xp_i]; }()";
                    }
                }
                if (op == "/=" || op == "%=") {
                    std::string lhs = emit_expr(n.children[0]);
                    return lhs + " = _xp_" + (op == "/=" ? "div" : "mod") + "(" + lhs +
                           ", " + emit_expr(n.children[1]) + ")";
                }
                if (append_rhs_node)
                    return recv_expr(*n.children[0]) + " += " +
                           emit_expr_node(*append_rhs_node);
                // Compound assignment writes the stored value
                // (Flux<T> has no operator+=); a plain whole
                // assignment writes the Flux itself so observers
                // are notified.
                if (op != "=")
                    return recv_expr(*n.children[0]) + " " + op + " " +
                           emit_expr(n.children[1]);
                return emit_expr(n.children[0]) + " " + op + " " + emit_expr(n.children[1]);
            }

            case NodeKind::CallExpr: {
                // A MemberExpr callee (`obj.method(...)`) names a METHOD, so it
                // must not receive the field rename (see colliding_fields_).
                callee_member_ = (!n.children.empty() && n.children[0] &&
                                  n.children[0]->kind == NodeKind::MemberExpr)
                                     ? n.children[0].get() : nullptr;
                // A forge FIELD holding a closure is called through
                // the field (with its possible __f rename), not as a
                // method — unless a real method of that name exists,
                // which wins (sema's rule too).
                if (callee_member_ && !n.children[0]->children.empty() &&
                    n.children[0]->children[0]) {
                    std::string field_type = resolve_var_type(*n.children[0]);
                    std::string obj_type = resolve_var_type(*n.children[0]->children[0]);
                    std::string bare = strip_ownership(obj_type);
                    size_t lt = bare.find('<');
                    if (lt != std::string::npos) bare = bare.substr(0, lt);
                    size_t cc = bare.rfind("::");
                    if (cc != std::string::npos) bare = bare.substr(cc + 2);
                    bool has_method = false;
                    std::string full_recv = strip_ownership(obj_type);
                    { size_t lt2 = full_recv.find('<');
                      if (lt2 != std::string::npos) full_recv = full_recv.substr(0, lt2); }
                    auto mit = impl_methods_.find(full_recv);
                    if (mit == impl_methods_.end()) mit = impl_methods_.find(bare);
                    if (mit != impl_methods_.end())
                        for (auto* m : mit->second)
                            if (m && m->value == n.children[0]->value) has_method = true;
                    if (fntype::is_fn_type(field_type) && !has_method)
                        callee_member_ = nullptr;
                }
                // `EnumName.Variant(args...)` (a data-carrying variant
                // construction, e.g. `Status.Error("msg")`) — the
                // callee is a MemberExpr whose own left side is a bare
                // Identifier matching a known enum name. Checked here
                // (before the generic callee-lowering logic below,
                // which assumes an Identifier callee) since only
                // CallExpr — not MemberExpr alone — knows whether a
                // "(" followed, which is exactly the difference
                // between "construct with these arguments" and
                // "construct with no arguments" (see MemberExpr's own
                // enum check above for the no-argument case).
                if (!n.children.empty() && n.children[0] &&
                    n.children[0]->kind == NodeKind::MemberExpr &&
                    !n.children[0]->children.empty() &&
                    (n.children[0]->children[0]->kind == NodeKind::Identifier ||
                     n.children[0]->children[0]->kind == NodeKind::PathExpr) &&
                    enum_decls_.count(n.children[0]->children[0]->value)) {
                    std::string enum_name = cpp_type(n.children[0]->children[0]->value);
                    std::string variant_name = cpp_name(n.children[0]->value);
                    std::ostringstream args;
                    for (size_t i = 1; i < n.children.size(); i++) {
                        if (i > 1) args << ", ";
                        args << emit_expr(n.children[i]);
                    }
                    return enum_name + "::make_" + variant_name + "(" + args.str() + ")";
                }
                // Realm::Enum::Variant(args...) — path-spelled
                // construction outside the realm.
                if (!n.children.empty() && n.children[0] &&
                    n.children[0]->kind == NodeKind::PathExpr) {
                    size_t cc = n.children[0]->value.rfind("::");
                    if (cc != std::string::npos &&
                        enum_decls_.count(n.children[0]->value.substr(0, cc))) {
                        std::string enum_name =
                            cpp_type(n.children[0]->value.substr(0, cc));
                        std::string variant_name =
                            cpp_name(n.children[0]->value.substr(cc + 2));
                        std::ostringstream args;
                        for (size_t i = 1; i < n.children.size(); i++) {
                            if (i > 1) args << ", ";
                            args << emit_expr(n.children[i]);
                        }
                        return enum_name + "::make_" + variant_name +
                               "(" + args.str() + ")";
                    }
                }
                // obj.method(args...) where obj is a tracked local
                // variable whose declared type is a builtin
                // Vec<T>/Map<K,V>/Set<T> (see var_types_ above). No
                // real "push"/"get"/"set"/"len"/"pop"/... method
                // exists on std::vector/map/set under those names, so
                // this must be mapped to the real STL member before
                // falling through to the generic callee-emission logic
                // below (which would otherwise emit e.g. `v.push(10)`
                // verbatim — syntactically valid-looking C++, but
                // std::vector has no such member). Mirrors the
                // XIL backend's identical mapping in emit_instr's
                // "$coll:" Call handling — kept as a separate,
                // independent implementation (rather than factored
                // into one shared table) since the two backends
                // construct their output as different data shapes
                // (a string expression here vs. an IR Call instruction
                // there) and the mapping itself is small enough that
                // duplicating it is clearer than threading a shared
                // helper through two very differently-shaped emitters.
                if (!n.children.empty() && n.children[0] &&
                    n.children[0]->kind == NodeKind::MemberExpr &&
                    !n.children[0]->children.empty() &&
                    n.children[0]->children[0]) {
                    // resolve_var_type recurses through MemberExpr
                    // chains (obj.field.method()), not just a bare
                    // Identifier — this is what makes `b.items.push(x)`
                    // resolvable, not just `atom v = spawn Vec<int>
                    // {}; v.push(x)`. Unlike the XIL backend, no
                    // pointer/copy concern exists here at all: this
                    // backend is purely expression-based, so
                    // emit_expr(...) on the receiver naturally produces
                    // the real field-access expression (`b.items`) —
                    // `b.items.push_back(x)` operates on the real
                    // field directly, with nothing to copy.
                    std::string vt = resolve_var_type(*n.children[0]->children[0]);
                    if (!vt.empty()) {
                        std::string kind = vt.compare(0, 4, "Vec<") == 0 ? "Vec"
                                          : vt.compare(0, 4, "Map<") == 0 ? "Map"
                                          : vt.compare(0, 4, "Set<") == 0 ? "Set" : "";
                        if (!kind.empty()) {
                            std::string recv = recv_expr(*n.children[0]->children[0]);
                            std::string method = n.children[0]->value;
                            std::ostringstream cargs;
                            for (size_t i = 1; i < n.children.size(); i++) {
                                if (i > 1) cargs << ", ";
                                cargs << emit_expr(n.children[i]);
                            }
                            if (kind == "Vec") {
                                if (method == "push") return recv + ".push_back(" + cargs.str() + ")";
                                if (method == "get" || method == "at")
                                    // Bounds contract, identical on every
                                    // backend: panic with this exact
                                    // message — never std::vector::at's
                                    // std::out_of_range abort (what .at()
                                    // produced here before) and never a
                                    // silent default (what LLVM returned).
                                    // The (long long) cast keeps a negative
                                    // index negative instead of wrapping
                                    // it to a huge size_t.
                                    return "[&]{ auto _xp_i = (long long)(" + emit_expr(n.children[1]) +
                                           "); if (_xp_i < 0 || _xp_i >= (long long)" + recv + ".size())" +
                                           " panic(\"Vec.get: index out of range\");" +
                                           " return " + recv + "[(size_t)_xp_i]; }()";
                                if (method == "set" && n.children.size() == 3)
                                    return "[&]{ auto _xp_i = (long long)(" + emit_expr(n.children[1]) +
                                           "); if (_xp_i < 0 || _xp_i >= (long long)" + recv + ".size())" +
                                           " panic(\"Vec.set: index out of range\");" +
                                           " auto _xp_pv = " + emit_expr(n.children[2]) + ";" +
                                           " " + recv + "[(size_t)_xp_i] = _xp_pv; return _xp_pv; }()";
                                if (method == "len" || method == "size")  return "((long long)" + recv + ".size())";
                                if (method == "pop")
                                    // An empty pop was a segfault here
                                    // (.back() on an empty vector); the
                                    // contract on every backend is now
                                    // this panic message.
                                    return "[&]{ if (" + recv + ".empty()) panic(\"Vec.pop: empty Vec\");" +
                                           " auto _xp_pv = " + recv + ".back(); " +
                                           recv + ".pop_back(); return _xp_pv; }()";
                                if (method == "clear")    return recv + ".clear()";
                                if (method == "reserve" && n.children.size() == 2)
                                    // Capacity only, never length; a
                                    // non-positive request is a no-op
                                    // on every backend (never a huge
                                    // size_t wrap).
                                    return "[&]{ auto _xp_n = (long long)(" + emit_expr(n.children[1]) +
                                           "); if (_xp_n > 0) " + recv + ".reserve((size_t)_xp_n); }()";
                                if (method == "is_empty") return "(" + recv + ".empty())";
                                if (method == "first")
                                    return "[&]{ if (" + recv + ".empty()) panic(\"Vec.first: empty Vec\");" +
                                           " return " + recv + ".front(); }()";
                                if (method == "last")
                                    return "[&]{ if (" + recv + ".empty()) panic(\"Vec.last: empty Vec\");" +
                                           " return " + recv + ".back(); }()";
                                if (method == "remove_at" && n.children.size() == 2)
                                    return "[&]{ auto _xp_i = (long long)(" + emit_expr(n.children[1]) +
                                           "); if (_xp_i < 0 || _xp_i >= (long long)" + recv + ".size())" +
                                           " panic(\"Vec.remove_at: index out of range\");" +
                                           " auto _xp_pv = " + recv + "[(size_t)_xp_i]; " +
                                           recv + ".erase(" + recv + ".begin() + _xp_i); return _xp_pv; }()";
                            } else if (kind == "Map") {
                                auto kv = coll_args(vt);
                                if (kv.size() == 2 && is_float_key(kv[0]))
                                    throw std::runtime_error("Map key type '" + kv[0] +
                                        "' is not supported (keys are int-family, bool, char, or str)");
                                if (method == "set" && n.children.size() == 3)
                                    // Parenthesised key: an f-string key emits
                                    // `[&]{...}()`, and `m[[&]{...}()]` parses
                                    // as a C++ attribute, not a subscript.
                                    return recv + "[(" + emit_expr(n.children[1]) + ")] = " + emit_expr(n.children[2]);
                                // Map.get's contract on every backend: a
                                // missing key is a panic with this exact
                                // message (the runtime panics identically
                                // on LLVM), never std::map::at's
                                // std::out_of_range abort and never a
                                // silent default.
                                // Bind the receiver ONCE: splicing `recv`
                                // twice evaluates it twice, and when it
                                // is a temporary (rows.get(0).get(k))
                                // the iterator and the end() came from
                                // two different temporaries -- dangling
                                // iterator, wrong value, no error.
                                if (method == "get")
                                    return "[&]{ auto&& _xp_m = " + recv + "; auto _xp_it = _xp_m.find(" + cargs.str() +
                                           "); if (_xp_it == _xp_m.end()) panic(\"Map.get: key not present\");" +
                                           " return _xp_it->second; }()";
                                if (method == "get_or" && n.children.size() == 3)
                                    return "[&]{ auto&& _xp_m = " + recv + "; auto _xp_it = _xp_m.find(" + emit_expr(n.children[1]) +
                                           "); return _xp_it == _xp_m.end() ? (" +
                                           emit_expr(n.children[2]) + ") : _xp_it->second; }()";
                                // Parenthesized: this string is spliced
                                // directly into a larger expression by
                                // the caller (e.g. `beam m.has(k)` →
                                // `std::cout << <this> << std::endl`),
                                // and unparenthesized `x.count(k) > 0`
                                // binds looser than `<<` in C++, so
                                // `std::cout << x.count(k) > 0` would
                                // parse as `(std::cout << x.count(k)) >
                                // 0` — a real bug caught by testing.
                                if (method == "has")    return "(" + recv + ".count(" + cargs.str() + ") > 0)";
                                if (method == "remove") return recv + ".erase(" + cargs.str() + ")";
                                if (method == "len" || method == "size")    return "((long long)" + recv + ".size())";
                                if (method == "clear")    return recv + ".clear()";
                                if (method == "is_empty") return "(" + recv + ".empty())";
                                if ((method == "keys" || method == "values") && kv.size() == 2) {
                                    // Enumeration snapshot in
                                    // insertion order (_xp_map dense
                                    // entries), matching every other
                                    // backend; sorted order is the
                                    // explicit collections helpers.
                                    std::string et = cpp_type(method == "keys" ? kv[0] : kv[1]);
                                    std::string part = method == "keys" ? "first" : "second";
                                    return "[&]{ _xp_vec<" + et + "> _xp_vs; _xp_vs.reserve(" +
                                           recv + ".size()); for (const auto& _xp_p : " + recv +
                                           ") _xp_vs.push_back(_xp_p." + part + "); return _xp_vs; }()";
                                }
                            } else if (kind == "Set") {
                                auto sa = coll_args(vt);
                                if (sa.size() == 1 && is_float_key(sa[0]))
                                    throw std::runtime_error("Set element type '" + sa[0] +
                                        "' is not supported (elements are int-family, bool, char, or str)");
                                // .second — see the XIL backend's
                                // identical comment on Set::add just
                                // below in this file.
                                if (method == "add")    return recv + ".insert(" + cargs.str() + ").second";
                                if (method == "has")    return "(" + recv + ".count(" + cargs.str() + ") > 0)";
                                if (method == "remove") return recv + ".erase(" + cargs.str() + ")";
                                if (method == "len" || method == "size")    return "((long long)" + recv + ".size())";
                                if (method == "clear")    return recv + ".clear()";
                                if (method == "is_empty") return "(" + recv + ".empty())";
                                if (method == "to_vec" && sa.size() == 1)
                                    return "_xp_vec<" + cpp_type(sa[0]) + ">(" +
                                           recv + ".begin(), " + recv + ".end())";
                            }
                            // Unrecognized method name for this kind —
                            // fall through to generic emission below
                            // rather than guessing.
                        }
                    }
                }
                // Call through a closure value (variable, field, Vec
                // element, immediate lambda, returned closure).
                if (!n.children.empty() && n.children[0]) {
                    // A real method wins over a same-named closure field.
                    bool member_has_method = false;
                    if (n.children[0]->kind == NodeKind::MemberExpr &&
                        !n.children[0]->children.empty() && n.children[0]->children[0]) {
                        std::string obj_type = resolve_var_type(*n.children[0]->children[0]);
                        std::string bare = strip_ownership(obj_type);
                        size_t lt = bare.find('<');
                        if (lt != std::string::npos) bare = bare.substr(0, lt);
                        size_t cc = bare.rfind("::");
                        if (cc != std::string::npos) bare = bare.substr(cc + 2);
                        std::string full_recv = strip_ownership(obj_type);
                        { size_t lt2 = full_recv.find('<');
                          if (lt2 != std::string::npos) full_recv = full_recv.substr(0, lt2); }
                        auto mit = impl_methods_.find(full_recv);
                        if (mit == impl_methods_.end()) mit = impl_methods_.find(bare);
                        if (mit != impl_methods_.end())
                            for (auto* m : mit->second)
                                if (m && m->value == n.children[0]->value)
                                    member_has_method = true;
                    }
                    std::string callee_type = member_has_method ? ""
                        : resolve_var_type(*n.children[0]);
                    bool ident_closure = n.children[0]->kind == NodeKind::Identifier &&
                        var_types_.count(n.children[0]->value) &&
                        fntype::is_fn_type(var_types_[n.children[0]->value]);
                    if (ident_closure || fntype::is_fn_type(callee_type)) {
                        // A named pulse callee also resolves to a
                        // function type via pulse_value only when used
                        // as a value; a direct call has no such attr.
                        if (!(n.children[0]->kind == NodeKind::Identifier &&
                              !ident_closure)) {
                            std::vector<std::string> args;
                            for (size_t i = 1; i < n.children.size(); i++)
                                args.push_back(emit_expr(n.children[i]));
                            return emit_closure_call(emit_expr(n.children[0]), args);
                        }
                    }
                }
                std::string callee_name;
                bool callee_is_identifier = n.children.size() > 0 && n.children[0] &&
                                             n.children[0]->kind == NodeKind::Identifier;
                if (callee_is_identifier) callee_name = n.children[0]->value;

                // xp_agg_box/unbox/box_free: compiler intrinsics
                // behind EchoAgg<T> (library/task/task.xh). Their
                // declared bodies panic and are never called; the
                // box is a heap copy named by an int handle, unbox
                // copies out (wait-twice independence), box_free
                // destroys the boxed original. T for unbox is the
                // declared return type; for box_free it is the
                // witness argument's tracked type.
                if (callee_is_identifier && n.children.size() >= 2 &&
                    (callee_name.rfind("xp_agg_box__", 0) == 0 ||
                     callee_name.rfind("xp_agg_unbox__", 0) == 0 ||
                     callee_name.rfind("xp_agg_box_free__", 0) == 0)) {
                    std::string arg0 = emit_expr(n.children[1]);
                    if (callee_name.rfind("xp_agg_box_free__", 0) == 0 &&
                        n.children.size() >= 3) {
                        std::string wt = resolve_var_type(*n.children[2]);
                        return "(delete reinterpret_cast<" + cpp_type(wt) +
                               "*>(" + arg0 + "), 0LL)";
                    }
                    if (callee_name.rfind("xp_agg_unbox__", 0) == 0) {
                        auto rit = fn_ret_xp_.find(callee_name);
                        std::string rt = rit != fn_ret_xp_.end() ? rit->second : "";
                        return "(*reinterpret_cast<" + cpp_type(rt) +
                               "*>(" + arg0 + "))";
                    }
                    return "reinterpret_cast<long long>(new auto(" + arg0 + "))";
                }

                // Calling an extern "C" function whose signature uses
                // `str` (mapped to const char* in the declaration —
                // see emit_extern) needs adaptation at the call site:
                // each str-typed argument gets .c_str() appended, and
                // a str-typed return value gets wrapped back into
                // std::string(...) so the result behaves like any
                // other XPhage string afterward (supports += , .size(),
                // comparison, etc. the same as a value that never
                // crossed an FFI boundary).
                auto extern_params_it = extern_str_params_.find(callee_name);
                bool is_extern_call = callee_is_identifier && extern_params_it != extern_str_params_.end();
                bool wrap_return = is_extern_call && extern_str_return_.count(callee_name) > 0;

                if (n.children.empty()) {
                    std::string call = (is_extern_call
                        ? extern_cpp_name(n.value) : n.value) + "()";
                    return wrap_return ? "std::string(" + call + ")" : call;
                }
                std::ostringstream s;
                if (callee_is_identifier) {
                    // The declaration was emitted through cpp_name
                    // (reserved-word / `abs` renaming), so the call
                    // must be too — this used to emit the raw name,
                    // which for `abs` would have called libc++'s
                    // ::abs instead of the renamed xp_abs pulse.
                    // Extern calls use the `_xp_extern_` alias bound
                    // to the real symbol by asm label (emit_extern).
                    s << (is_extern_call ? extern_cpp_name(callee_name)
                                         : ident_cpp(callee_name));
                } else {
                    s << emit_expr(n.children[0]);
                }
                s << "(";
                for (size_t i = 1; i < n.children.size(); i++) {
                    if (i > 1) s << ", ";
                    std::string arg = emit_expr(n.children[i]);
                    size_t param_idx = i - 1;
                    bool needs_cstr = is_extern_call &&
                        param_idx < extern_params_it->second.size() &&
                        extern_params_it->second[param_idx];
                    auto closure_it = extern_closure_params_.find(callee_name);
                    bool needs_box = is_extern_call &&
                        closure_it != extern_closure_params_.end() &&
                        param_idx < closure_it->second.size() &&
                        closure_it->second[param_idx];
                    if (needs_box) s << "_xp_task_box(" << arg << ")";
                    else s << arg << (needs_cstr ? ".c_str()" : "");
                }
                s << ")";
                return wrap_return ? "std::string(" + s.str() + ")" : s.str();
            }

            case NodeKind::IndexExpr: {
                if (n.children.size() < 2) return "/* bad index */";
                // `v[i]` is exactly `v.get(i)` for a Vec receiver,
                // with the same bounds-checked emission — the raw
                // C++ [] this used to emit was an unchecked read
                // (a negative index read arbitrary memory). A
                // receiver of some other known type is a hard error
                // (sema XP2059 normally catches it first); an
                // unresolvable receiver keeps the legacy emission.
                {
                    std::string rvt = resolve_var_type(*n.children[0]);
                    if (rvt.compare(0, 4, "Vec<") == 0) {
                        std::string recv = recv_expr(*n.children[0]);
                        return "[&]{ auto _xp_i = (long long)(" + emit_expr(n.children[1]) +
                               "); if (_xp_i < 0 || _xp_i >= (long long)" + recv + ".size())" +
                               " panic(\"Vec.get: index out of range\");" +
                               " return " + recv + "[(size_t)_xp_i]; }()";
                    }
                    if (!rvt.empty() && rvt != "auto")
                        throw std::runtime_error("[] indexing is only supported on Vec "
                                                 "(use .get(i)); for str use byte_at/char_at/slice");
                }
                return emit_expr(n.children[0]) + "[(" + emit_expr(n.children[1]) + ")]";
            }

            case NodeKind::MemberExpr: {
                if (n.children.empty()) return "." + cpp_name(n.value);
                // `EnumName.Variant` (no payload, e.g. `Status.Ok`) is
                // enum-variant construction, not member/field access —
                // recognized by checking whether the left side is a
                // bare Identifier matching a name in enum_decls_ (see
                // that member's own comment). Previously this always
                // emitted plain C++ member access (`Status.Ok`, which
                // doesn't compile — Status is a type, not a value with
                // an "Ok" member) since enum support didn't exist on
                // this backend at all.
                if ((n.children[0]->kind == NodeKind::Identifier ||
                     n.children[0]->kind == NodeKind::PathExpr) &&
                    enum_decls_.count(n.children[0]->value)) {
                    return cpp_type(n.children[0]->value) + "::make_" + cpp_name(n.value) + "()";
                }
                // Tuple positional access: point.0, point.1 — n.value
                // is a purely-numeric index (see parse_member's
                // NUMBER_INT handling), which needs std::get<N>(obj)
                // rather than obj.field syntax (a std::tuple<...> has
                // no named members at all).
                bool is_index = !n.value.empty() &&
                    std::all_of(n.value.begin(), n.value.end(),
                                [](unsigned char c){ return std::isdigit(c); });
                if (is_index) {
                    return "std::get<" + n.value + ">(" + emit_expr(n.children[0]) + ")";
                }
                if (&n == callee_member_)
                    return recv_expr(*n.children[0]) + "." + cpp_name(n.value);   // a method name
                return recv_expr(*n.children[0]) + "." + field_name(n.value);
            }

            case NodeKind::PipelineExpr: {
                // expr |> func  →  func(expr); a closure target goes
                // through the empty-closure guard like any call.
                if (n.children.size() < 2) return "/* bad pipeline */";
                std::string target_type = resolve_var_type(*n.children[1]);
                bool ident_closure = n.children[1]->kind == NodeKind::Identifier &&
                    var_types_.count(n.children[1]->value) &&
                    fntype::is_fn_type(var_types_[n.children[1]->value]);
                if (ident_closure || fntype::is_fn_type(target_type))
                    return emit_closure_call(emit_expr(n.children[1]),
                                             {emit_expr(n.children[0])});
                return "(" + emit_expr(n.children[1]) + ")(" + emit_expr(n.children[0]) + ")";
            }

            case NodeKind::RangeExpr: {
                // Ranges as vectors in expression context
                if (n.children.size() < 2) return "/* bad range */";
                return "[&]{ _xp_vec<long long> _r_; for(long long _i_=" +
                       emit_expr(n.children[0]) + ";_i_<" + emit_expr(n.children[1]) +
                       ";++_i_) _r_.push_back(_i_); return _r_; }()";
            }

            case NodeKind::LambdaExpr: {
                // Closure value: captures snapshot BY VALUE into a
                // heap environment shared by every copy of the
                // std::function (see sema's capture contract).
                //   std::function<Ret(P...)>(
                //     [_xp_env = make_shared<tuple<C...>>(cap...)]
                //     (P... p) -> Ret { body with cap -> get<i>(*_xp_env) })
                auto ft = n.attrs.find("fn_type");
                if (ft == n.attrs.end())
                    throw std::runtime_error(
                        "closure reached the transpiler without a signature "
                        "(semantic analysis should have annotated or rejected it)");
                std::vector<std::string> param_types;
                std::string ret_type;
                fntype::split_fn_type(ft->second, param_types, ret_type);
                auto all_captures = fntype::parse_captures(
                    n.attrs.count("captures") ? n.attrs.at("captures") : "");
                // Module-level globals are live, not captured (see
                // is_live_global): drop them from the env so the
                // body resolves the name to the global itself —
                // with `.value` dereference for flux via
                // recv_expr/is_flux_ref — instead of a snapshot
                // slot. Their types are registered below so method
                // dispatch inside the body still resolves.
                std::vector<std::pair<std::string, std::string>> captures;
                std::vector<std::pair<std::string, std::string>> live_globals;
                for (auto& c : all_captures) {
                    if (is_live_global(c.first)) live_globals.push_back(c);
                    else captures.push_back(c);
                }
                // Capture values are read in the OUTER context, before
                // the inner rename scope exists.
                std::vector<std::string> capture_values;
                for (auto& c : captures) capture_values.push_back(ident_cpp(c.first));

                std::vector<const ASTNode*> params;
                for (size_t i = 0; i + 1 < n.children.size(); i++)
                    if (n.children[i] && n.children[i]->kind == NodeKind::FieldDecl)
                        params.push_back(n.children[i].get());

                auto saved_var_types = var_types_;
                const std::string saved_ret = cur_fn_ret_xp_;
                const bool saved_main = cur_fn_is_main_;
                cur_fn_ret_xp_ = ret_type;
                cur_fn_is_main_ = false;
                rename_scopes_.emplace_back();
                for (size_t i = 0; i < captures.size(); i++) {
                    rename_scopes_.back()[captures[i].first] =
                        "std::get<" + std::to_string(i) + ">(*_xp_env)";
                    var_types_[captures[i].first] = strip_ownership(captures[i].second);
                }
                for (auto& g : live_globals) {
                    bool found = false;
                    std::string gt = global_type_of(g.first, &found);
                    var_types_[g.first] = strip_ownership(
                        found && !gt.empty() ? gt : g.second);
                }
                for (size_t i = 0; i < params.size(); i++) {
                    rename_shadow(params[i]->value);
                    if (i < param_types.size())
                        var_types_[params[i]->value] = strip_ownership(param_types[i]);
                }
                std::string body_text;
                if (!n.children.empty()) {
                    auto& body = n.children.back();
                    if (body->kind == NodeKind::Block) {
                        body_text = emit_block(*body);
                        // Value-returning closure must not fall off
                        // the end (same guard as emit_pulse).
                        if (ret_type != "void" && !body->children.empty() &&
                            body->children.back() &&
                            body->children.back()->kind != NodeKind::ReturnStmt) {
                            size_t close = body_text.rfind('}');
                            if (close != std::string::npos)
                                body_text.insert(close, indent(1) +
                                    "panic(\"reached the end of a closure without "
                                    "returning a value\");\n");
                        }
                    } else if (ret_type == "void") {
                        body_text = "{ " + emit_expr(body) + "; }";
                    } else {
                        body_text = "{ return " + emit_expr(body) + "; }";
                    }
                } else {
                    body_text = "{}";
                }
                rename_scopes_.pop_back();
                cur_fn_ret_xp_ = saved_ret;
                cur_fn_is_main_ = saved_main;
                var_types_ = saved_var_types;

                std::ostringstream out;
                out << cpp_type(ft->second) << "([_xp_env = std::make_shared<std::tuple<";
                for (size_t i = 0; i < captures.size(); i++) {
                    if (i) out << ", ";
                    // Snapshot semantics: the env owns a copy, so a
                    // captured `ref`/`mut_ref`/`own` binding must not
                    // become a C++ reference member aliasing (or
                    // dangling into) the caller's storage.
                    out << cpp_type(strip_ownership(captures[i].second));
                }
                out << ">>(";
                for (size_t i = 0; i < capture_values.size(); i++) {
                    if (i) out << ", ";
                    out << capture_values[i];
                }
                out << ")](";
                for (size_t i = 0; i < params.size(); i++) {
                    if (i) out << ", ";
                    std::string t = i < param_types.size() ? cpp_type(param_types[i]) : "auto";
                    out << t << " " << cpp_name(params[i]->value);
                }
                out << ") -> " << cpp_type(ret_type) << " " << body_text << ")";
                return out.str();
            }

            case NodeKind::ProcExpr: {
                // proc "cmd" → capture output of system command via popen
                std::string cmd = n.children.empty() ? "" : emit_expr(n.children[0]);
                return "[&]{ std::string _out_; char _buf_[256];"
                       " FILE* _fp_ = popen(static_cast<std::string>(" + cmd + ").c_str(), \"r\");"
                       " if(_fp_){ while(fgets(_buf_,sizeof(_buf_),_fp_)) _out_+=_buf_; pclose(_fp_); }"
                       " if(!_out_.empty()&&_out_.back()=='\\n') _out_.pop_back();"
                       " return _out_; }()";
            }

            case NodeKind::EnvExpr: {
                std::string var = n.value;
                return "[&]{ const char* _e_=std::getenv(\"" + escape_str(var) + "\");"
                       " return _e_ ? std::string(_e_) : std::string(\"\"); }()";
            }

            case NodeKind::GlobExpr: {
                std::string pat = n.children.empty() ? "" : emit_expr(n.children[0]);
                return "[&]{ _xp_vec<std::string> _g_;"
                       " for(auto& p: std::filesystem::recursive_directory_iterator(\".\"))"
                       "   _g_.push_back(p.path().string());"
                       " return _g_; }()";
            }

            case NodeKind::SpawnExpr: {
                // spawn TypeName { field: val } — C++17 lambda init
                // (designated initializers are C++20-only)
                std::ostringstream s;
                std::string sname = cpp_type(n.value); // handles Realm::Type per-segment too
                s << (global_scope_ ? "[]{ " : "[&]{ ") << sname << " _xp_s_{}; ";
                for (auto& child : n.children) {
                    if (!child) continue;
                    std::string fname = child->attrs.count("field")
                                        ? field_name(child->attrs.at("field")) : "_f_";
                    s << "_xp_s_." << fname << "=" << emit_expr_node(*child) << "; ";
                }
                s << "return _xp_s_; }()";
                return s.str();
            }

            case NodeKind::TupleExpr: {
                // (e0, e1, ...) — a tuple literal/construction.
                std::ostringstream s;
                s << "std::make_tuple(";
                for (size_t i = 0; i < n.children.size(); i++) {
                    if (i) s << ", ";
                    if (n.children[i]) s << emit_expr_node(*n.children[i]);
                }
                s << ")";
                return s.str();
            }

            case NodeKind::CastExpr: {
                if (n.children.empty()) return "/* cast */";
                {
                    auto from = n.attrs.find("from");
                    const std::string& to = n.extra;
                    // integer -> char: anything that is not a Unicode scalar value is U+FFFD
                    if (to == "char" && (from == n.attrs.end() || from->second != "char"))
                        return "_xp_to_char(static_cast<uint64_t>(" + emit_expr(n.children[0]) + "))";
                    bool to_int = to == "int" || to == "i8" || to == "i16" || to == "i32" || to == "isize" ||
                                  to == "u8" || to == "u16" || to == "u32" || to == "u64" || to == "usize";
                    if (to_int && from != n.attrs.end() && (from->second == "float" || from->second == "f32"))
                        return "_xp_f2i<" + cpp_type(to) + ">(" + emit_expr(n.children[0]) + ")";
                    // Raw-pointer casts: static_cast cannot convert
                    // pointer<->integer or between unrelated pointers.
                    bool to_ptr = !to.empty() && to[0] == '*';
                    bool from_ptr = from != n.attrs.end() && !from->second.empty() && from->second[0] == '*';
                    if (to_ptr || from_ptr)
                        return "reinterpret_cast<" + cpp_type(to) + ">(" + emit_expr(n.children[0]) + ")";
                }
                return "static_cast<" + cpp_type(n.extra) + ">(" + emit_expr(n.children[0]) + ")";
            }

            case NodeKind::TypeofExpr: {
                if (n.children.empty()) return "decltype(void)";
                return "decltype(" + emit_expr(n.children[0]) + ")";
            }

            case NodeKind::SizeofExpr:
                return "sizeof(" + cpp_type(n.extra) + ")";

            case NodeKind::AwaitExpr: {
                if (n.children.empty()) return "/* await */";
                return emit_expr(n.children[0]) + ".get()";
            }

            case NodeKind::PropagateExpr: {
                // `expr?` — unwrap the success value, or RETURN the failure
                // from the enclosing pulse at once (book §5.6).
                //
                // Emitted as a GNU statement-expression `({ ... })` because
                // the early `return` must leave the ENCLOSING function while
                // the whole thing still sits inside an ordinary expression
                // (`atom x = f()? + g()?`, `h(f()?)`, `a && f()?`). Hoisting
                // it into separate statements would evaluate operands
                // unconditionally and break short-circuiting; a lambda would
                // make `return` leave the lambda instead. GCC and Clang (the
                // only compilers this backend targets) both accept it under
                // -std=c++17.
                //
                // The failure is rebuilt in the FUNCTION's return type, so the
                // error payload is carried through unchanged; the
                // static_asserts turn the two ways this can go wrong (operand
                // is not the same kind of enum as the function's return type,
                // or the error types differ) into readable messages instead
                // of a template error. Semantic analysis already rejects the
                // statically-visible cases with proper diagnostics.
                if (n.children.empty()) return "/* ? */";
                std::string operand = emit_expr(n.children[0]);
                auto rit = enum_decls_.find(cur_fn_ret_xp_);
                int kind = rit != enum_decls_.end() ? enum_try_kind(*rit->second) : 0;
                if (kind == 0) {
                    throw std::runtime_error(
                        "`?` used in a pulse whose return type `" + cur_fn_ret_xp_ +
                        "` is not a Result-like or Option-like enum");
                }
                const std::string id  = std::to_string(xq_counter_++);
                const std::string q   = "_xq" + id;
                const std::string T   = "_XQ" + id;
                const std::string RET = cpp_type(cur_fn_ret_xp_);
                std::ostringstream o;
                o << "({ auto " << q << " = " << operand << "; "
                  << "using " << T << " = std::decay_t<decltype(" << q << ")>; "
                  << "static_assert(" << T << "::_xp_kind == " << kind << ", \"`?` needs an operand of the same kind as this pulse's return type ("
                  << (kind == 1 ? "a Result: Ok/Err" : "an Option: Some/None") << ")\"); ";
                if (kind == 1) {
                    o << "static_assert(std::is_same_v<std::variant_alternative_t<" << T << "::idx_Err, " << T << "::payload_t>, "
                      << "std::variant_alternative_t<" << RET << "::idx_Err, " << RET << "::payload_t>>, "
                      << "\"`?` cannot convert the error type: the operand's error type differs from this pulse's\"); "
                      << "if (" << q << ".xp_tag == " << T << "::XpTag::Err) return " << RET
                      << "::make_Err(std::get<" << T << "::idx_Err>(" << q << ".payload)); "
                      << "std::get<" << T << "::idx_Ok>(std::move(" << q << ".payload)); })";
                } else {
                    o << "if (" << q << ".xp_tag == " << T << "::XpTag::None) return " << RET << "::make_None(); "
                      << "std::get<" << T << "::idx_Some>(std::move(" << q << ".payload)); })";
                }
                return o.str();
            }

            case NodeKind::WeaveExpr: {
                // weave() is a modifier chain — in standalone expression context just return string
                return "\"/* weave modifier */\"";
            }

            default:
                return "/* expr kind=" + std::to_string((int)n.kind) + " */";
        }
    }

    std::string sanitize_id(const std::string& s) {
        std::string out;
        for (char c : s) {
            out += (isalnum(c) ? c : '_');
        }
        return out;
    }
};

// ============================================================
// Public API
// ============================================================
std::string boilerplate_header() {
    return "// Generated by XPhage Transpiler v" + std::string(xphage::VERSION) + "\n"
           + "// https://github.com/xphage-lang/XPhage\n";
}

TranspilerResult transpile_ast(const Program& ast,
                                const std::string& output_cpp,
                                const TranspilerConfig& cfg) {
    TranspilerResult res;
    try {
        ASTTranspiler t(cfg);
        std::string code = t.emit(ast);

        std::ofstream out(output_cpp);
        if (!out.is_open()) {
            res.error = "Cannot write: " + output_cpp;
            return res;
        }
        out << code;
        out.close();

        // Count lines
        res.lines_emitted = std::count(code.begin(), code.end(), '\n');
        res.output_path = output_cpp;
        res.success     = true;
        if (cfg.verbose)
            std::cout << "[transpiler] Emitted " << res.lines_emitted
                      << " lines → " << output_cpp << "\n";
    } catch (const std::exception& e) {
        res.error = std::string("Transpiler exception: ") + e.what();
    }
    return res;
}

// Legacy token-based transpile (kept for compat)
TranspilerResult transpile_tokens(const std::vector<Token>& tokens,
                                   const std::string& output_cpp,
                                   const TranspilerConfig& cfg) {
    // We don't have an AST here — just emit a shell
    TranspilerResult res;
    std::ofstream out(output_cpp);
    if (!out.is_open()) { res.error = "Cannot write: " + output_cpp; return res; }
    out << boilerplate_header();
    out << "#include <iostream>\n#include <string>\n\n";
    out << "// Note: use transpile_ast() for full Phase 1-3 output\n";
    out << "int main() { return 0; }\n";
    out.close();
    res.success     = true;
    res.output_path = output_cpp;
    return res;
}

} // namespace xphage::codegen_transpiler

// ============================================================
// Legacy XPhageTranspiler bridge
// ============================================================
#include "xphage/runtime.hpp"

void XPhageTranspiler::transpile_to_cpp(const std::vector<Token>& tokens,
                                         const std::string& output_cpp) {
    xphage::codegen_transpiler::TranspilerConfig cfg;
    cfg.verbose = true;
    xphage::codegen_transpiler::transpile_tokens(tokens, output_cpp, cfg);
}


// ── transpile_ir: real XIL/IR → C++ backend ────────────────────
//
// This replaces the earlier stub, which never read the IR at all
// and just emitted `int main(){return 0;}`. The design below follows
// the architecture worked out during v3.5.0 XIL stabilization (see
// XPhage_v3_5_0_XIL_Deep_Engineering_Log.md):
//
//   1. Two-phase C++ emission per function: a pre-declaration pass
//      that infers a concrete C++ type for every destination
//      register BEFORE any code is emitted, followed by an
//      instruction-emission pass that performs plain assignments
//      instead of repeatedly (re)declaring variables. This is what
//      makes `goto`-based control flow (labels/branches lowered from
//      if/while/for) legal in C++ — a jump can never cross a real
//      variable initializer, because declarations are hoisted to the
//      top of the function and only ever assigned afterward.
//
//   2. A type-inference chain consulted in this order for every
//      register: Alloca's own declared type -> its initializing
//      Store's value type -> a Call's return type (including
//      preserved struct type_name) -> a GEP's field type (via the
//      struct's field registry) -> the global symbol table (for %-
//      prefixed global references) -> fallback to a template `auto`
//      parameter only as a last resort. Skipping straight to `auto`
//      was the root cause of nearly every bug in the log (untyped
//      locals silently freezing to int, PI printing as "3", struct
//      call results losing their type, etc).
//
//   3. Signature-only stdlib declarations (is_signature_only) are
//      never emitted as extern "C" — only genuine is_extern decls
//      are, avoiding the abs()/<cstdlib> collision documented in
//      the log.
namespace xphage::codegen_transpiler {

using namespace xphage::ir;

namespace {

// ── Name/type helpers (mirrors ASTTranspiler's cpp_name/cpp_type
// conventions closely enough to produce compatible output, but
// operates on already-lowered IR types instead of AST type strings) ──

std::string xil_cpp_name(const std::string& name) {
    // IR values are frequently carried around with a leading '%'
    // (SSA-style register/global references). A C++ identifier can
    // never start with '%', so normalize it away wherever a name is
    // about to be *declared* or *referenced as an identifier* (as
    // opposed to used as a Call.extra callee, which is handled at
    // the lowering level — see ir_lower.cpp's CallExpr case).
    std::string n = name;
    if (!n.empty() && n[0] == '%') n = n.substr(1);
    // A realm-qualified name (e.g. "Geometry::Vector2",
    // "App::Models::User", "Geometry::length_sq") cannot be declared
    // as a fresh struct/function name with "::" embedded — that
    // syntax is only legal for out-of-line *definitions* of an
    // already-declared namespace/class member, not for introducing a
    // brand-new one. Rather than restructure every emission site
    // (struct decls, forward decls, globals, function bodies) to open
    // and close real nested `namespace Geometry { ... }` blocks
    // consistently, flatten the path into a single valid identifier
    // by replacing "::" with "_" — applied uniformly at every
    // declaration site AND every reference site (calls, spawn, field
    // types), so "Geometry::length_sq(v)" and the function declared
    // for realm member "length_sq" inside "Geometry" always agree on
    // the same mangled name "Geometry_length_sq". This preserves full
    // realm-qualification semantics (distinct realms can't collide)
    // without needing real C++ namespace scoping.
    if (n.find("::") != std::string::npos) {
        std::string mangled;
        mangled.reserve(n.size());
        for (size_t i = 0; i < n.size(); i++) {
            if (n[i] == ':' && i + 1 < n.size() && n[i+1] == ':') { mangled += '_'; i++; }
            else mangled += n[i];
        }
        n = mangled;
    }
    // Reserved-word collisions are rare for XPhage identifiers, but
    // guard the handful of C++ keywords that are common English
    // words a user might plausibly pick as a variable name. `abs`
    // is here for the same reason as in ASTTranspiler::cpp_reserved:
    // the stdlib math pulse `abs(float)` emitted as a global
    // `double abs(double)` collides with macOS libc++'s std::abs
    // noexcept spec; the generated symbol becomes xp_abs while the
    // XPhage-level call stays `abs(...)`. Extern calls bypass this
    // (see the Call emission) and keep the real C symbol.
    static const std::unordered_map<std::string, std::string> reserved = {
        {"class","xp_class"}, {"struct","xp_struct"}, {"new","xp_new"},
        {"delete","xp_delete"}, {"template","xp_template"}, {"this","xp_this"},
        {"namespace","xp_namespace"}, {"union","xp_union"}, {"friend","xp_friend"},
        {"abs","xp_abs"},
    };
    auto it = reserved.find(n);
    return it != reserved.end() ? it->second : n;
}

std::string xil_cpp_type(IRType t, const std::string& type_name = "");

// Maps a bare element-type string ("int", "str", or anything
// recursive like a tuple "(T, U)" or another "Vec<...>") to its C++
// equivalent. Shared by both the tuple-element mapping and the
// Vec/Map/Set element mapping below, rather than tripling the same
// int/float/bool/str dispatch in three places.

// "ref Vec<int>" / "mut_ref Vec<int>" / "own Vec<int>" -> "Vec<int>". The qualifier
// says how a parameter is passed, not what it is, so anything that classifies a
// value by its type (is it a Vec, a Map, a Set?) must look through it.
static std::string xil_strip_ownership(std::string t) {
    for (;;) {
        if (t.compare(0, 4, "own ") == 0)          t = t.substr(4);
        else if (t.compare(0, 4, "ref ") == 0)     t = t.substr(4);
        else if (t.compare(0, 8, "mut_ref ") == 0) t = t.substr(8);
        else break;
    }
    return t;
}

// Sized numeric type names -> exact-width C++ types ("" when `n` is not one).
static std::string xil_sized_cpp(const std::string& n) {
    if (n == "i8")    return "int8_t";
    if (n == "i16")   return "int16_t";
    if (n == "i32")   return "int32_t";
    if (n == "isize") return "int64_t";
    if (n == "u8")    return "uint8_t";
    if (n == "u16")   return "uint16_t";
    if (n == "u32")   return "uint32_t";
    if (n == "u64" || n == "usize") return "uint64_t";
    if (n == "f32")   return "float";
    if (n == "char")  return "char32_t";
    return "";
}
static bool xil_is_float_name(const std::string& n) { return n == "float" || n == "f32" || n == "double"; }
static bool xil_is_int_name(const std::string& n) {
    return n == "int" || (!xil_sized_cpp(n).empty() && n != "f32");
}
// "<digits>@<type>" -> a typed C++ literal expression
static bool xil_typed_literal(const std::string& v, std::string& out) {
    size_t at = v.find('@');
    if (at == std::string::npos || at == 0) return false;
    std::string cpp = xil_sized_cpp(v.substr(at + 1));
    if (cpp.empty()) return false;
    std::string val = v.substr(0, at);
    bool is_f = v.substr(at + 1) == "f32" || val.find('.') != std::string::npos ||
                val.find('e') != std::string::npos;
    out = "static_cast<" + cpp + ">(" + val + (is_f ? "" : "ULL") + ")";
    return true;
}

std::string xil_cpp_type_from_string(const std::string& e);

// `pulse(int, str) -> bool` -> `std::function<bool(long long, std::string)>`
std::string xil_fn_cpp_type(const std::string& fn_type) {
    std::vector<std::string> ps;
    std::string r;
    if (!fntype::split_fn_type(fn_type, ps, r))
        throw std::runtime_error("malformed closure type '" + fn_type + "'");
    std::string out = "std::function<" + xil_cpp_type_from_string(r) + "(";
    for (size_t i = 0; i < ps.size(); i++) {
        if (i) out += ", ";
        // Borrow qualifiers are part of the closure ABI: a
        // `pulse(mut_ref int) -> void` value must bind to the
        // caller's storage, exactly like a named pulse parameter.
        if (ps[i].compare(0, 8, "mut_ref ") == 0)
            out += xil_cpp_type_from_string(ps[i].substr(8)) + "&";
        else if (ps[i].compare(0, 4, "ref ") == 0)
            out += "const " + xil_cpp_type_from_string(ps[i].substr(4)) + "&";
        else
            out += xil_cpp_type_from_string(ps[i]);
    }
    return out + ")>";
}

// Closure environment: "$env:int;Vec<str>" (capture types in order)
// -> the shared heap tuple every copy of the closure points at.
std::string xil_env_cpp_type(const std::string& type_name) {
    std::string out = "std::shared_ptr<std::tuple<";
    std::string rest = type_name.substr(5);  // after "$env:"
    size_t start = 0;
    bool first = true;
    while (start < rest.size()) {
        size_t semi = rest.find(';', start);
        std::string t = rest.substr(
            start, semi == std::string::npos ? std::string::npos
                                             : semi - start);
        if (!first) out += ", ";
        out += xil_cpp_type_from_string(t);
        first = false;
        if (semi == std::string::npos) break;
        start = semi + 1;
    }
    return out + ">>";
}

std::string xil_cpp_type_from_string(const std::string& e) {
    std::string s = fntype::strip_qualifiers(e);
    // Raw pointer (FFI): *mut T -> T*, *const T -> const T*, recursively
    // so *mut *mut void is void**. Without this the XIL path spliced the
    // XPhage spelling into generated C++ and extern pointer signatures
    // did not compile at all on --backend=xil.
    if (s.compare(0, 5, "*mut ") == 0)
        return xil_cpp_type_from_string(s.substr(5)) + "*";
    if (s.compare(0, 7, "*const ") == 0)
        return "const " + xil_cpp_type_from_string(s.substr(7)) + "*";
    if (s == "void") return "void";
    if (s.compare(0, 5, "$env:") == 0) return xil_env_cpp_type(s);
    if (fntype::is_fn_type(s)) return xil_fn_cpp_type(s);
    if (auto sc = xil_sized_cpp(s); !sc.empty()) return sc;
    IRType et = s == "int" ? IRType::I64 : s == "float" ? IRType::F64
              : s == "bool" ? IRType::Bool : s == "str" ? IRType::String
              : IRType::Struct;
    return xil_cpp_type(et, et == IRType::Struct ? s : "");
}

// Best-effort mapping from an IRType (+ optional concrete struct
// name) to a C++ type string. Prefer the concrete type_name whenever
// it's populated (IRType::Struct is otherwise lossy — see log §8).
std::string xil_cpp_type(IRType t, const std::string& type_name) {
    // Borrow qualifiers win over the bare IRType: `mut_ref int`
    // arrives as I64 + type_name and must become `long long&`,
    // not `long long` (which silently copied).
    if (type_name.compare(0, 8, "mut_ref ") == 0)
        return xil_cpp_type_from_string(type_name.substr(8)) + "&";
    if (type_name.compare(0, 4, "ref ") == 0)
        return "const " + xil_cpp_type_from_string(type_name.substr(4)) + "&";
    switch (t) {
        case IRType::Void:   return "void";
        case IRType::I64:    return "long long";
        case IRType::F64:    return "double";
        case IRType::Bool:   return "bool";
        case IRType::String: return "std::string";
        // type_name may carry a realm-qualified path (e.g.
        // "Geometry::Vector2") — mangle it through xil_cpp_name the
        // same way struct declarations and call targets are, so a
        // type reference and its declaration always agree on the
        // same flattened identifier ("Geometry_Vector2").
        case IRType::Ptr:
            if (type_name.compare(0, 5, "$env:") == 0)
                return xil_env_cpp_type(type_name);
            return type_name.empty() ? "void*" : (xil_cpp_name(type_name) + "*");
        case IRType::Array:  return "_xp_vec<std::string>";
        case IRType::Struct: {
            if (type_name.empty()) return "/*struct*/ auto";
            // Ownership qualifiers are part of the type string (`ref Vec<str>`,
            // `mut_ref Vec<int>`). They say how the value is PASSED, so they map to
            // C++ reference forms of the underlying type instead of reaching the
            // output as a bare `ref` identifier (which did not compile): `ref` is a
            // const reference, `mut_ref` a mutable reference, `own` a plain value.
            if (type_name.compare(0, 4, "ref ") == 0)
                return "const " + xil_cpp_type_from_string(type_name.substr(4)) + "&";
            if (type_name.compare(0, 8, "mut_ref ") == 0)
                return xil_cpp_type_from_string(type_name.substr(8)) + "&";
            if (type_name.compare(0, 4, "own ") == 0)
                return xil_cpp_type(t, type_name.substr(4));
            if (type_name.compare(0, 5, "*mut ") == 0)
                return xil_cpp_type_from_string(type_name.substr(5)) + "*";
            if (type_name.compare(0, 7, "*const ") == 0)
                return "const " + xil_cpp_type_from_string(type_name.substr(7)) + "*";
            if (auto sc = xil_sized_cpp(type_name); !sc.empty()) return sc;
            if (fntype::is_fn_type(type_name)) return xil_fn_cpp_type(type_name);
            // Builtin Vec<T>/Map<K,V>/Set<T> collection: the mangled
            // name monomorphize.cpp produces for these ("Vec__int",
            // "Map__int__str", ...) is what a specialization site
            // carries, but here (a still-generic-shaped reference —
            // e.g. a bare field/param type string before mangling
            // applies, or a direct "Vec<int>" spelling) we recognize
            // the un-mangled "Base<Args>" spelling directly: check
            // whether type_name's base (before the first '<') is
            // Vec/Map/Set, and if so build std::vector<...>/
            // std::set<...>/std::map<K, V> directly via the same
            // bracket-depth-aware comma splitting used for tuples and
            // for generic-type-argument parsing elsewhere in this
            // codebase — instead of falling through to
            // xil_cpp_name(type_name), which would produce a flat,
            // meaningless identifier for a builtin collection.
            {
                size_t lt = type_name.find('<');
                if (lt != std::string::npos && type_name.back() == '>') {
                    std::string base = type_name.substr(0, lt);
                    if (base == "Vec" || base == "Map" || base == "Set") {
                        std::string inner = type_name.substr(lt + 1, type_name.size() - lt - 2);
                        // split_top_level, not a naive depth count:
                        // the '>' of `->` in Map<pulse(int) -> int, str>
                        // is not a closing bracket.
                        std::vector<std::string> elems =
                            fntype::split_top_level(inner);
                        if (base == "Vec" && elems.size() == 1) {
                            return "_xp_vec<" + xil_cpp_type_from_string(elems[0]) + ">";
                        }
                        if (base == "Set" && elems.size() == 1) {
                            return "_xp_set<" + xil_cpp_type_from_string(elems[0]) + ">";
                        }
                        if (base == "Map" && elems.size() == 2) {
                            return "_xp_map<" + xil_cpp_type_from_string(elems[0]) + ", " +
                                   xil_cpp_type_from_string(elems[1]) + ">";
                        }
                        // Arity mismatch — fall through to the generic
                        // xil_cpp_name(type_name) path below rather than
                        // guessing; downstream will surface a clearer error.
                    }
                }
            }
            // Tuple type: "(T, U, ...)" — map_type() classifies this
            // as IRType::Struct (it's non-empty and matches none of
            // the scalar cases), with the flat "(T, U)" string
            // preserved verbatim as type_name — see map_type's own
            // handling. Recognized and mapped to std::tuple<...> the
            // same way the AST transpiler's cpp_type() does (kept
            // deliberately in sync — see that function's own tuple
            // handling for the full comment on the bracket-depth-
            // aware comma split).
            if (type_name.front() == '(' && type_name.back() == ')') {
                std::string inner = type_name.substr(1, type_name.size() - 2);
                std::vector<std::string> elems =
                    fntype::split_top_level(inner);
                std::string out = "std::tuple<";
                for (size_t i = 0; i < elems.size(); i++) {
                    if (i) out += ", ";
                    out += xil_cpp_type_from_string(elems[i]);
                }
                out += ">";
                return out;
            }
            return xil_cpp_name(type_name);
        }
        case IRType::Func:
            if (type_name.empty())
                throw std::runtime_error(
                    "closure value without a function type reached XIL "
                    "emission (semantic analysis should have rejected it)");
            return xil_fn_cpp_type(type_name);
        default:              return ""; // Auto / unresolved — caller decides fallback
    }
}

bool is_percent_ref(const std::string& v) { return !v.empty() && v[0] == '%'; }

// Strip a leading '%' from a value reference for use as a bare C++
// identifier (register name or global name).
std::string strip_pct(const std::string& v) {
    return is_percent_ref(v) ? v.substr(1) : v;
}

// Is this operand a literal (number/string/bool/null) rather than a
// register/global reference? Used by the pre-declaration pass to
// decide whether a Store's source can inform a destination's type.
bool looks_like_string_literal(const std::string& v) {
    // A bare quoted literal (still produced by a couple of
    // lower-priority paths) OR the std::string("...") wrapped form
    // ir_lower.cpp's StringLit/f-string lowering now emits (see that
    // file for why bare `const char[]` literals were a problem for
    // extern "C" call argument wrapping) — both must be recognized
    // here, or type inference would silently stop treating actual
    // string literal operands as strings.
    if (v.size() >= 2 && v.front() == '"' && v.back() == '"') return true;
    static const std::string prefix = "std::string(\"";
    return v.size() > prefix.size() + 1 &&
           v.compare(0, prefix.size(), prefix) == 0 && v.back() == ')';
}
bool looks_like_bool_literal(const std::string& v) {
    return v == "true" || v == "false";
}
bool looks_like_float_literal(const std::string& v) {
    return v.find('.') != std::string::npos || v.find('e') != std::string::npos
        || v.find('E') != std::string::npos;
}

// A single function's worth of context needed by both emission
// phases: the struct/global registries (shared module-wide) plus the
// per-function register type map built by the pre-declaration pass.
struct StructRegistry {
    // type name -> (field name -> IRParam)
    std::unordered_map<std::string, std::unordered_map<std::string, IRParam>> fields;
    // type name -> declaration order (for struct emission)
    std::unordered_map<std::string, std::vector<std::string>> order;
};

struct EnumRegistry {
    // enum name -> the full IREnumDecl, so both the inference pass
    // (resolving a Spawn/EnumMatch's concrete C++ type) and the
    // emission pass (picking the right variant index / payload type
    // for std::get<N>/std::in_place_index<N>) have everything they
    // need in one lookup.
    std::unordered_map<std::string, IREnumDecl> decls;
    // "EnumName::VariantName" -> index of that variant within its
    // enum's variants vector, matching the Tag enum class /
    // std::variant alternative order emit_enum_decl() generates —
    // both Spawn (construction) and EnumMatch (pattern comparison)
    // need this index.
    std::unordered_map<std::string, size_t> variant_index;
};

struct GlobalRegistry {
    // name (without '%') -> (IRType, type_name)
    std::unordered_map<std::string, std::pair<IRType, std::string>> types;
    // Names declared `flux`: storage is Flux<T>, so a value read /
    // method receiver / field base is `<name>.value`; only a plain
    // whole assignment writes the Flux itself (observer notify).
    std::unordered_set<std::string> flux;
};

struct FunctionRegistry {
    // name -> (ret type, ret type_name)
    std::unordered_map<std::string, std::pair<IRType, std::string>> rets;
    std::unordered_map<std::string, bool> is_signature_only;
    // name -> true for a genuine extern "C"/FFI declaration. Needed
    // at Call emission time so a call to an extern function (a) uses
    // the real, unmangled symbol name (never xil_cpp_name's "::"
    // flattening or keyword rewriting — see the extern forward-decl
    // comment for why) and (b) gets .c_str()/std::string(...)
    // wrapping around any `str`-typed argument/return, matching the
    // const char* ABI the declaration was emitted with.
    std::unordered_map<std::string, bool> is_extern;
    // name -> which parameter positions are str-typed (need .c_str()
    // at the call site).
    std::unordered_map<std::string, std::vector<bool>> extern_str_params;
    // name -> which parameter positions are `pulse() -> int` task
    // closures (boxed with _xp_task_box at the call site).
    std::unordered_map<std::string, std::vector<bool>> extern_closure_params;
    // name -> per-parameter borrow kind: 0 value, 1 ref, 2 mut_ref.
    // A ref/mut_ref argument that is a field access must bind to
    // the real field, not the GEP scratch register holding a copy
    // of it (mutations through the copy were silently lost).
    std::unordered_map<std::string, std::vector<int>> ref_params;
    // name -> parameter type_names (xp_agg_* intrinsic T lookup).
    std::unordered_map<std::string, std::vector<std::string>> param_type_names;
    // Names of impl methods, whose first parameter is the implicit
    // `self` receiver pointer (`T*` — see ir_lower.cpp's ImplDecl
    // lowering). Call emission needs this to tell a receiver
    // argument apart from an ordinary first argument.
    std::unordered_set<std::string> method_self;
};

// A register's inferred C++ type, discovered during the
// pre-declaration pass and consulted during emission.
struct RegType {
    std::string cpp_type = "auto";
    bool        resolved = false; // false => had to fall back to auto
};

class XILFunctionEmitter {
public:
    XILFunctionEmitter(const IRFunction& fn,
                        const StructRegistry& structs,
                        const GlobalRegistry& globals,
                        const FunctionRegistry& funcs,
                        const EnumRegistry& enums)
        : fn_(fn), structs_(structs), globals_(globals), funcs_(funcs), enums_(enums) {}

    std::string emit() {
        {
            std::unordered_set<std::string> reserved;
            for (auto& prm : fn_.params) reserved.insert(prm.name);
            for (auto& cap : fntype::parse_captures(fn_.captures))
                reserved.insert(cap.first);
            auto consider = [&](const std::string& nm) {
                bool generated = nm.size() > 1 && nm[0] == 'r' &&
                    std::all_of(nm.begin() + 1, nm.end(),
                                [](unsigned char c){ return std::isdigit(c); });
                if (nm.compare(0, 3, "_q_") == 0) generated = true;
                if (generated && reserved.count(nm) &&
                    !reg_rename_.count(nm)) {
                    std::string renamed = nm + "_reg";
                    while (reserved.count(renamed)) renamed += "_";
                    reg_rename_[nm] = renamed;
                }
            };
            for (auto& blk : fn_.blocks)
                for (auto& ins : blk.instrs) {
                    if (!ins.dest.empty()) consider(strip_pct(ins.dest));
                    for (auto& op : ins.operands)
                        if (is_percent_ref(op)) consider(strip_pct(op));
                }
        }
        infer_all_register_types();

        std::ostringstream s;
        std::string ret = xil_cpp_type(fn_.ret_type, fn_.ret_type_name);
        if (ret.empty()) ret = "void";
        // C++'s ::main must return int regardless of what XPhage's
        // `main` pulse declares as its return type (XPhage source
        // typically doesn't even declare one, so this fell through to
        // "void" or Auto's empty-string fallback and produced
        // `long long main()`/`void main()` — both illegal for the
        // real entry point). Every other function keeps its inferred
        // return type untouched.
        if (fn_.name == "main") ret = "int";
        s << (fn_.is_async ? "/*async*/ " : "") << ret << " "
          << xil_cpp_name(fn_.name) << "(";
        if (fn_.name == "main") {
            // The entry point receives the process arguments so the
            // prologue below can capture them into the xprt runtime
            // for os_argc/os_arg/os_args. The IR main carries no
            // parameters of its own; argc/argv are the C entry-point
            // parameters, not language-level ones.
            s << "int argc, char** argv";
        } else {
            bool first = true;
            for (auto& p : fn_.params) {
                if (!first) s << ", ";
                std::string pt = xil_cpp_type(p.type, p.type_name);
                if (pt.empty()) pt = "auto&&"; // last-resort: forwarding, never freezes to int
                s << pt << " " << xil_cpp_name(p.name);
                first = false;
            }
        }
        s << ") {\n";
        if (fn_.name == "main") {
            // Capture the process arguments before any user code
            // (and before the hoisted register declarations below,
            // which are uninitialised and safe to jump over).
            s << "    xprt_args_init(argc, argv);\n";
        }

        // Phase 2a: hoist all register declarations to the top of
        // the function body, in first-seen order, each given its
        // pre-declaration-pass type. A goto (from a lowered
        // if/while/for/probe) can jump over this block freely since
        // nothing here has an initializer yet — only a bare
        // default-constructed declaration.
        //
        // A register whose type inference never resolved anything
        // (still the RegType{} default "auto", unresolved) AND that
        // is never read as an operand anywhere in the function is a
        // pure discard — e.g. the destination of a Call whose result
        // is never used, such as a bare `do_something()` statement or
        // (see ir_lower.cpp's CallExpr "$coll:" lowering) `v.push(x)`/
        // `v.set(i, x)`, both of which allocate a dest register
        // unconditionally per this file's general Call-lowering
        // convention even though nothing downstream ever reads it.
        // `auto x{};` is invalid C++ (direct-list-init of auto needs
        // exactly one element), so — since nothing reads it anyway —
        // skip declaring it at all rather than guessing a type that
        // was never inferable in the first place. A register that IS
        // read somewhere still gets its (possibly-"auto", best-effort)
        // declaration as before; this only prunes genuinely-dead ones.
        std::unordered_set<std::string>& used_as_operand = used_as_operand_;
        for (auto& blk : fn_.blocks) {
            for (auto& ins : blk.instrs) {
                for (auto& op : ins.operands) used_as_operand.insert(strip_pct(op));
            }
        }
        for (auto& reg : declare_order_) {
            // Function parameters already have a declaration (as a
            // parameter); don't shadow them with a second local.
            if (is_param(reg)) continue;
            // A module-level global (flux or otherwise) with this
            // exact name already exists at file scope — declaring a
            // same-named local here would shadow it, silently
            // disconnecting every read/write in this function from
            // the real global (see is_global's comment for the
            // concrete bug this caused with `flux` state inside
            // absorb handlers).
            if (is_global(reg) && !is_capture(reg)) continue;
            if (is_capture(reg)) continue;  // bound to env slot below
            auto& rt = reg_types_[reg];
            if (!rt.resolved && !used_as_operand.count(reg)) continue;
            // A register is value storage: a `ref T` return type
            // must not declare it `const T&` (unassignable, and
            // the binding copies under value semantics anyway).
            std::string storage_type = rt.cpp_type;
            if (is_ref_reg(reg)) {
                // Pointer storage for a ref/mut_ref register
                // (see is_ref_reg): `const T&` -> `const T*`.
                storage_type.pop_back();
                while (!storage_type.empty() && storage_type.back() == ' ')
                    storage_type.pop_back();
                storage_type += "*";
            }
            s << "    " << storage_type << " " << cpp_reg(reg) << "{};\n";
        }
        // Lifted closure body: bind each capture name as a
        // reference to its environment slot, so reads, writes,
        // compound assignment and method calls on a captured value
        // all operate on the shared environment — and a capture
        // shadows a same-named global, as it should. Declared
        // before the first label; no goto targets a point before
        // this, so no jump crosses a reference initialization.
        if (!fn_.captures.empty() && !fn_.params.empty()) {
            auto caps = fntype::parse_captures(fn_.captures);
            for (size_t i = 0; i < caps.size(); i++) {
                s << "    auto& " << xil_cpp_name(caps[i].first)
                  << " = std::get<" << i << ">(*"
                  << xil_cpp_name(fn_.params[0].name) << ");\n";
            }
        }

        // Phase 2b: emit every instruction as a plain statement
        // (assignment instead of declaration for anything with a
        // dest register).
        for (auto& blk : fn_.blocks) {
            s << blk.label << ":;\n"; // ';' — a label can't be the
                                       // last thing before a '}' or
                                       // immediately before a
                                       // declaration in C++.
            for (auto& ins : blk.instrs) {
                emit_instr(ins, s);
            }
        }

        // Same guard as the AST path: a value-returning pulse must not fall
        // off its end (undefined behaviour plus a -Wreturn-type warning in
        // every build). Normally unreachable — every path returns or panics —
        // but the C++ compiler cannot prove that across the goto-style
        // blocks. C++'s own `main` is exempt: falling off its end is
        // defined (it returns 0).
        bool ends_with_ret = false;
        if (!fn_.blocks.empty() && !fn_.blocks.back().instrs.empty())
            ends_with_ret = fn_.blocks.back().instrs.back().op == IROpcode::Ret;
        if (ret != "void" && fn_.name != "main" && !ends_with_ret) {
            s << "    panic(\"reached the end of pulse '" << fn_.name
              << "' without returning a value\");\n";
        }
        s << "}\n\n";
        return s.str();
    }

private:
    const IRFunction&       fn_;
    const StructRegistry&   structs_;
    const GlobalRegistry&   globals_;
    const FunctionRegistry& funcs_;
    const EnumRegistry&     enums_;

    std::unordered_map<std::string, RegType> reg_types_;
    std::vector<std::string>                 declare_order_;
    // Registers actually read as an operand somewhere in the function
    // — computed once in emit() and reused by emit_instr() to decide
    // whether a Call's dest register was actually declared (see
    // emit()'s forward-declare pruning) before emitting an assignment
    // to it; an unresolved AND unused dest is never declared, so
    // assigning to it would be a use of an undeclared identifier.
    std::unordered_set<std::string>          used_as_operand_;
    std::unordered_map<std::string, std::string> reg_struct_name_; // reg -> concrete struct type name, when known
    // A register produced by a GEP instruction doesn't hold a real
    // value of its own in this emitter — GEP always yields a
    // "pointer"-shaped reference in the IR's design (mirroring
    // LLVM's getelementptr), used both to *read* a field (the common
    // case) and to serve as a Store *destination* for writing one
    // (e.g. inside a lowered SpawnExpr, which does
    // `GEP field_reg, {obj}, "fieldname"` then
    // `Store {val, field_reg}` to initialize each field). Recording
    // (obj_expr, field_name) here for every GEP-produced register
    // lets Store detect "my destination operand is actually a field
    // reference" and emit `obj.field = val` directly, instead of
    // Store's normal `dest_reg = val` (which — before this fix —
    // silently overwrote the *temporary that held the last read*,
    // never touching the real struct at all: every SpawnExpr field
    // silently failed to initialize).
    std::unordered_map<std::string, std::pair<std::string,std::string>> gep_lvalue_; // reg -> (object_expr, field)
    // Load-produced registers: the register holds a snapshot copy
    // of *operand (bare `self` inside a method loads the receiver;
    // *p loads the pointee), but as a PLACE it still names
    // *operand. A ref/mut_ref argument or a Store destination
    // naming such a register must bind/write *operand itself, not
    // the snapshot — otherwise inc(self) mutated a throwaway copy.
    std::unordered_map<std::string, std::string> deref_lvalue_; // reg -> pointer operand
    // Generated registers (%r3, %_q_val0) whose C++ spelling would
    // collide with a parameter/capture of the same source name
    // (a captured variable literally named `r3`): renamed at every
    // declaration/reference site through cpp_reg().
    std::unordered_map<std::string, std::string> reg_rename_;
    std::string cpp_reg(const std::string& name) const {
        auto it = reg_rename_.find(name);
        return it != reg_rename_.end() ? it->second : xil_cpp_name(name);
    }
    bool is_capture(const std::string& reg) const {
        for (auto& cap : fntype::parse_captures(fn_.captures))
            if (cap.first == reg) return true;
        return false;
    }

    bool is_param(const std::string& reg) const {
        for (auto& p : fn_.params) if (p.name == reg) return true;
        return false;
    }

    // A non-parameter register whose inferred type is a reference
    // (`const T&` / `T&` — the result of a ref/mut_ref-returning
    // call, or a binding initialised from one) is stored as a
    // POINTER (`const T*` / `T*`): hoisted declarations cannot
    // initialise a C++ reference, and value storage would copy
    // the referent — returning that copy as a ref dangles, and
    // mutations through a mut_ref binding would be lost. Uses
    // dereference (ref()), assignments take the address.
    bool is_ref_reg(const std::string& reg) const {
        if (is_param(reg) || is_capture(reg) || is_global(reg)) return false;
        auto it = reg_types_.find(reg);
        return it != reg_types_.end() && !it->second.cpp_type.empty() &&
               it->second.cpp_type.back() == '&';
    }

    // A register name that collides with a module-level global (most
    // commonly a `flux` variable, since flux globals and ordinary
    // local registers share the same IR-level naming — both are just
    // "%name") must NOT get a local hoisted declaration. Without this
    // check, `absorb "purchase" { event_count = event_count + 1 }`
    // silently declared a brand-new local `long long event_count{}`
    // inside the handler function that shadowed the real
    // `Flux<long long> event_count` global — the handler updated its
    // own throwaway local instead of the real reactive state, and
    // `main()`'s subsequent read of the global saw it unchanged.
    bool is_global(const std::string& reg) const {
        return globals_.types.find(reg) != globals_.types.end();
    }

    void note_register(const std::string& dest) {
        if (dest.empty()) return;
        std::string name = strip_pct(dest);
        if (reg_types_.find(name) == reg_types_.end()) {
            reg_types_[name] = RegType{};
            declare_order_.push_back(name);
        }
    }

    void set_reg_type(const std::string& dest, const std::string& cpp_type,
                       const std::string& struct_name = "") {
        if (dest.empty()) return;
        std::string name = strip_pct(dest);
        note_register(name);
        // Once resolved to something concrete, don't let a later,
        // weaker guess (e.g. a fallback auto) downgrade it.
        if (!reg_types_[name].resolved && !cpp_type.empty()) {
            reg_types_[name].cpp_type = cpp_type;
            reg_types_[name].resolved = true;
            if (!struct_name.empty()) reg_struct_name_[name] = struct_name;
        }
    }

    // Look up the field registry for a struct type, walking through
    // a value's already-known type when possible.
    const IRParam* find_field(const std::string& struct_type, const std::string& field) const {
        auto it = structs_.fields.find(struct_type);
        if (it == structs_.fields.end()) return nullptr;
        auto fit = it->second.find(field);
        if (fit == it->second.end()) return nullptr;
        return &fit->second;
    }

    // Infer the C++ type (and, for structs, the concrete type name)
    // of an arbitrary operand — a register reference, a global
    // reference, or a literal. This is the heart of the type-
    // inference chain from log §22: Alloca -> Store initializer ->
    // Call return type -> GEP field type -> global registry ->
    // literal shape -> fallback auto.
    std::pair<std::string,std::string> infer_operand_type(const std::string& v) {
        if (v.empty()) return {"", ""};
        if (is_percent_ref(v)) {
            std::string name = strip_pct(v);
            // Already-resolved local register?
            auto rit = reg_types_.find(name);
            if (rit != reg_types_.end() && rit->second.resolved) {
                std::string sn;
                auto sit = reg_struct_name_.find(name);
                if (sit != reg_struct_name_.end()) sn = sit->second;
                return {rit->second.cpp_type, sn};
            }
            // Global? (globals also use '%' references at use-sites —
            // log §16: a prior version only checked non-'%' operands
            // here and silently mis-typed every global reference.)
            auto git = globals_.types.find(name);
            if (git != globals_.types.end()) {
                std::string ct = xil_cpp_type(git->second.first, git->second.second);
                return {ct.empty() ? "auto" : ct, git->second.second};
            }
            return {"", ""}; // unresolved (e.g. forward reference) — caller falls back
        }
        {
            size_t at = v.find('@');
            if (at != std::string::npos && at > 0) {
                std::string cpp = xil_sized_cpp(v.substr(at + 1));
                if (!cpp.empty()) return {cpp, ""};
            }
        }
        if (looks_like_string_literal(v)) return {"std::string", ""};
        if (looks_like_bool_literal(v))   return {"bool", ""};
        if (looks_like_float_literal(v))  return {"double", ""};
        // Bare numeric literal defaults to integer.
        bool all_digits = !v.empty() &&
            std::all_of(v.begin(), v.end(), [](unsigned char c){
                return std::isdigit(c) || c == '-' || c == '+';
            });
        if (all_digits) return {"long long", ""};
        return {"", ""};
    }

    // Phase 1: walk every instruction once, without emitting
    // anything, to build reg_types_ before any C++ text is written.
    void infer_all_register_types() {
        // Seed with parameter types so param references resolve
        // immediately (and so GEP on `self`/params works).
        for (auto& p : fn_.params) {
            reg_types_[p.name] = RegType{ xil_cpp_type(p.type, p.type_name).empty()
                                             ? "auto" : xil_cpp_type(p.type, p.type_name),
                                           true };
            // A pointer-typed param with a concrete receiver type
            // name (the implicit `self` parameter every impl method
            // gets — see ir_lower.cpp's ImplDecl lowering, which
            // gives self IRType::Ptr + type_name = the receiver
            // type) still needs a reg_struct_name_ entry the same way
            // a Struct-typed param does — this is what lets a later
            // `self.field` GEP resolve which field "field" even is
            // (find_field looks up reg_struct_name_, not the param's
            // raw IRType). Previously only IRType::Struct params got
            // this, so any GEP on self inside a method body silently
            // failed to resolve at all — the exact bug that made
            // `self.value` (and therefore every impl method
            // touching self's own fields) never work through XIL.
            if ((p.type == IRType::Struct || p.type == IRType::Ptr ||
                 p.type == IRType::Func) && !p.type_name.empty() &&
                p.type_name.compare(0, 5, "$env:") != 0)
                // `mut_ref Rng` / `ref Rng` / `own Rng`: the qualifier is how the value is
                // passed; field access and method dispatch need the struct itself.
                reg_struct_name_[p.name] = xil_strip_ownership(p.type_name);
        }
        // Lifted closure body: captures are bound to environment
        // slots (references, declared in emit()). Seed their types
        // so field/method/collection dispatch on a captured value
        // resolves exactly as it would on a local.
        for (auto& cap : fntype::parse_captures(fn_.captures)) {
            reg_types_[cap.first] =
                RegType{xil_cpp_type_from_string(cap.second), true};
            reg_struct_name_[cap.first] = cap.second;
        }

        // Multiple passes: a Store can reference a register defined
        // later in program order than where its type first becomes
        // knowable (rare, but cheap to guard against) — and GEP
        // field-type resolution can itself depend on another
        // register's struct type having been resolved first. Fixed-
        // point iterate a small, bounded number of times rather than
        // assuming a single linear pass always converges.
        for (int pass = 0; pass < 3; pass++) {
            for (auto& blk : fn_.blocks) {
                for (auto& ins : blk.instrs) {
                    infer_instr(ins);
                }
            }
        }
    }

    void infer_instr(const IRInstr& ins) {
        switch (ins.op) {
            case IROpcode::Alloca: {
                // extra carries either an explicit XPhage type
                // string, "flux:<type>", or "struct:<TypeName>" (from
                // SpawnExpr lowering — see ir_lower.cpp).
                note_register(ins.dest);
                std::string extra = ins.extra;
                std::string flux_prefix = "flux:";
                std::string struct_prefix = "struct:";
                if (extra.compare(0, struct_prefix.size(), struct_prefix) == 0) {
                    std::string sname = extra.substr(struct_prefix.size());
                    // sname may be realm-qualified (e.g.
                    // "Geometry::Vector2") — must be mangled through
                    // xil_cpp_name the same way the struct's own
                    // declaration is, or the hoisted local declaration
                    // ends up using literal "::" in a fresh type name
                    // ("Geometry::Vector2 v{};"), which is not valid
                    // C++ syntax (only legal for referring to an
                    // *already*-declared nested member, and even then
                    // not for a variable declaration's type).
                    //
                    // sname may ALSO be a builtin-collection instance
                    // ("Vec<int>", "Map<int, str>", ...) — monomorphize.cpp
                    // deliberately leaves these bracket-structured rather
                    // than flat-mangled (see its own comment on why), so
                    // xil_cpp_type's IRType::Struct case is what actually
                    // recognizes and maps them to std::vector<...>/
                    // std::map<...>/std::set<...>; xil_cpp_name alone would
                    // just pass "Vec<int>" through as a literal (invalid)
                    // C++ type name, exactly like it does for an ordinary
                    // struct name. Route through xil_cpp_type so both
                    // shapes are handled correctly from this one call site.
                    set_reg_type(ins.dest, sname.empty() ? "auto" : xil_cpp_type(IRType::Struct, sname), sname);
                    return;
                }
                if (extra.compare(0, flux_prefix.size(), flux_prefix) == 0) {
                    extra = extra.substr(flux_prefix.size());
                }
                if (fntype::is_fn_type(extra)) {
                    set_reg_type(ins.dest, xil_fn_cpp_type(extra),
                                 fntype::canonical(extra));
                    return;
                }
                if (!extra.empty() && extra != "auto") {
                    IRType t = extra == "int" || extra == "long long" ? IRType::I64
                             : extra == "float" || extra == "double"  ? IRType::F64
                             : extra == "bool"                        ? IRType::Bool
                             : extra == "str" || extra == "string"    ? IRType::String
                             : IRType::Struct;
                    std::string ct = xil_cpp_type(t, t == IRType::Struct ? extra : "");
                    set_reg_type(ins.dest, ct, t == IRType::Struct ? extra : "");
                }
                // Untyped Alloca (bare `atom name = ...`, no explicit
                // type): defer to whatever its initializing Store
                // teaches us (handled in the Store case below via a
                // second/third pass) rather than defaulting to int —
                // this was log §6's exact bug.
                return;
            }
            case IROpcode::Store: {
                // operands: {value, destination}; extra: context tag
                if (ins.operands.size() < 2) return;
                const std::string& val = ins.operands[0];
                const std::string& dst = ins.operands[1];
                if (!is_percent_ref(dst)) return;
                std::string dname = strip_pct(dst);
                // Only teach an *untyped* destination from its
                // initializer — an explicitly-typed Alloca (int, str,
                // etc.) must not be overridden by e.g. a later
                // reassignment of a different shape.
                auto it = reg_types_.find(dname);
                bool already_resolved = (it != reg_types_.end() && it->second.resolved);
                if (already_resolved) return;
                auto [ct, sn] = infer_operand_type(val);
                if (!ct.empty()) set_reg_type(dst, ct, sn);
                return;
            }
            case IROpcode::Call: {
                note_register(ins.dest);
                std::string callee = strip_pct(ins.extra);
                {
                    static const std::unordered_map<std::string, std::string> kStrIntrinsics = {
                        {"xp_str_len", "long long"}, {"xp_str_byte_at", "uint8_t"},
                        {"xp_str_char_at", "char32_t"}, {"xp_str_char_len_at", "long long"},
                        {"xp_str_slice", "std::string"}};
                    auto ki = kStrIntrinsics.find(callee);
                    if (ki != kStrIntrinsics.end()) { set_reg_type(ins.dest, ki->second); return; }
                }
                if (callee == "$str_append_at" ||
                    callee == "$str_append_at_ptr") {
                    set_reg_type(ins.dest, "std::string", "str");
                    return;
                }
                if (callee == "$cast") {
                    std::string t = xil_sized_cpp(ins.ty);
                    if (t.empty()) t = ins.ty == "int" ? "long long" : ins.ty == "float" ? "double"
                                      : ins.ty == "bool" ? "bool" : xil_cpp_type_from_string(ins.ty);
                    set_reg_type(ins.dest, t);
                    return;
                }
                bool is_coll_ptr = callee.compare(0, 9, "$collptr:") == 0;
                if (callee.compare(0, 6, "$coll:") == 0 || is_coll_ptr) {
                    // Type of a Vec/Map/Set method call's result —
                    // needed so a chained use (e.g. `v.get(i)` passed
                    // straight into another call) has a known C++ type
                    // to work with. Mirrors the method-to-STL-op
                    // mapping in the emission-pass Call case below;
                    // kept independent (rather than factored into one
                    // shared table) since inference only needs the
                    // *type* of each op's result, not its C++ spelling.
                    // "$collptr:" (receiver is a GEPAddr pointer, see
                    // ir_lower.cpp) behaves identically here to
                    // "$coll:" — infer_operand_type's struct-name
                    // result already reflects the pointee's type
                    // (GEPAddr's own inference case sets it that way),
                    // regardless of the pointer's own "T*" cpp_type —
                    // only the emission side needs to know about the
                    // pointer, to dereference it.
                    std::string method = callee.substr(is_coll_ptr ? 9 : 6);
                    if (ins.operands.empty()) return;
                    auto [recv_ct, recv_struct_raw] = infer_operand_type(ins.operands[0]);
                    const std::string recv_struct = xil_strip_ownership(recv_struct_raw);
                    if (recv_struct.compare(0, 4, "Vec<") == 0) {
                        std::string elem = recv_struct.substr(4, recv_struct.size() - 5);
                        if (method == "get" || method == "at" || method == "get_unchecked" || method == "at_unchecked" || method == "pop" || method == "remove_at" || method == "first" || method == "last") {
                            set_reg_type(ins.dest, xil_cpp_type_from_string(elem), elem);
                        } else if ((method == "len" || method == "size")) {
                            set_reg_type(ins.dest, "long long");
                        } else if (method == "is_empty") {
                            set_reg_type(ins.dest, "bool");
                        } else if (method == "set") {
                            // set returns the stored value (an
                            // assignment expression in emission), so a
                            // bound result needs the element type.
                            set_reg_type(ins.dest, xil_cpp_type_from_string(elem), elem);
                        }
                    } else if (recv_struct.compare(0, 4, "Map<") == 0) {
                        std::string inner = recv_struct.substr(4, recv_struct.size() - 5);
                        std::vector<std::string> kv =
                            fntype::split_top_level(inner);
                        if ((method == "get" || method == "get_or" || method == "set") && kv.size() == 2) {
                            set_reg_type(ins.dest, xil_cpp_type_from_string(kv[1]), kv[1]);
                        } else if (method == "has" || method == "is_empty") {
                            set_reg_type(ins.dest, "bool");
                        } else if ((method == "len" || method == "size" || method == "remove")) {
                            // remove MUST be typed: without a case here
                            // its dest register was declared `auto r{};`
                            // and every program beaming a Map/Set
                            // remove() result failed to compile.
                            set_reg_type(ins.dest, "long long");
                        } else if (method == "keys" && kv.size() == 2) {
                            set_reg_type(ins.dest, "_xp_vec<" + xil_cpp_type_from_string(kv[0]) + ">",
                                         "Vec<" + kv[0] + ">");
                        } else if (method == "values" && kv.size() == 2) {
                            set_reg_type(ins.dest, "_xp_vec<" + xil_cpp_type_from_string(kv[1]) + ">",
                                         "Vec<" + kv[1] + ">");
                        }
                    } else if (recv_struct.compare(0, 4, "Set<") == 0) {
                        std::string elem = recv_struct.substr(4, recv_struct.size() - 5);
                        if (method == "has" || method == "is_empty") set_reg_type(ins.dest, "bool");
                        else if ((method == "len" || method == "size" || method == "remove"))
                            set_reg_type(ins.dest, "long long");
                        else if (method == "add") set_reg_type(ins.dest, "bool");
                        else if (method == "to_vec")
                            set_reg_type(ins.dest, "_xp_vec<" + xil_cpp_type_from_string(elem) + ">",
                                         "Vec<" + elem + ">");
                    }
                    return;
                }
                auto fit = funcs_.rets.find(callee);
                if (fit != funcs_.rets.end()) {
                    std::string ct = xil_cpp_type(fit->second.first, fit->second.second);
                    if (!ct.empty() && ct != "void")
                        set_reg_type(ins.dest, ct, fit->second.second);
                } else if (callee == "fstring_format") {
                    set_reg_type(ins.dest, "std::string");
                } else if (callee == "iter_has_next") {
                    set_reg_type(ins.dest, "bool");
                } else if (callee == "xp_to_string") {
                    set_reg_type(ins.dest, "std::string");
                }
                return;
            }
            case IROpcode::GEP: {
                // operands: {object}; extra: field name, OR a
                // purely-numeric tuple positional index ("0", "1")
                note_register(ins.dest);
                if (ins.operands.empty()) return;
                std::string obj = ins.operands[0];
                // Record the lvalue mapping unconditionally (even
                // before the object's struct type is resolvable) so a
                // Store that targets this register can always find
                // its way back to `obj.field`, regardless of which
                // inference pass first resolves the type.
                if (!ins.dest.empty())
                    gep_lvalue_[strip_pct(ins.dest)] = {obj, ins.extra};
                auto [obj_ct, obj_struct] = infer_operand_type(obj);
                bool is_index = !ins.extra.empty() &&
                    std::all_of(ins.extra.begin(), ins.extra.end(),
                                [](unsigned char c){ return std::isdigit(c); });
                if (is_index) {
                    // Tuple positional access — obj_struct carries the
                    // raw "(T, U, ...)" type string for a
                    // tuple-typed value (map_type classifies a tuple
                    // as IRType::Struct with this string preserved
                    // verbatim as type_name, same as everywhere else
                    // a composite type is threaded through this
                    // file). Parse out the Nth element's type
                    // directly, the same bracket-depth-aware split
                    // xil_cpp_type's own tuple handling uses.
                    if (obj_struct.size() >= 2 && obj_struct.front() == '(' && obj_struct.back() == ')') {
                        std::string inner = obj_struct.substr(1, obj_struct.size() - 2);
                        std::vector<std::string> elems =
                            fntype::split_top_level(inner);
                        size_t idx = static_cast<size_t>(std::stoul(ins.extra));
                        if (idx < elems.size()) {
                            std::string e = elems[idx];
                            while (!e.empty() && e.front() == ' ') e.erase(0, 1);
                            IRType et = e == "int" ? IRType::I64 : e == "float" ? IRType::F64
                                      : e == "bool" ? IRType::Bool : e == "str" ? IRType::String
                                      : IRType::Struct;
                            std::string ct = xil_cpp_type(et, et == IRType::Struct ? e : "");
                            if (!ct.empty()) set_reg_type(ins.dest, ct, et == IRType::Struct ? e : "");
                        }
                    }
                    return;
                }
                (void)obj_ct;
                if (obj_struct.empty()) return; // object's struct type not known yet
                const IRParam* field = find_field(obj_struct, ins.extra);
                if (!field) return;
                std::string ct = xil_cpp_type(field->type, field->type_name);
                if (!ct.empty()) set_reg_type(ins.dest, ct, field->type_name);
                return;
            }
            case IROpcode::GEPAddr: {
                // Pointer-to-field-type, without ever materializing
                // the field's own value into a separate register —
                // see GEPAddr's own comment in ir.hpp. Field-type
                // resolution mirrors GEP's own case just above;
                // wrapping the result type in "*" mirrors AddrOf's own
                // case just below.
                note_register(ins.dest);
                if (ins.operands.empty()) return;
                auto [obj_ct2, obj_struct2] = infer_operand_type(ins.operands[0]);
                (void)obj_ct2;
                if (obj_struct2.empty()) return;
                // Tuple positional index (`pair.0.len()`,
                // `pair.0[0]`): pointer to the Nth element type,
                // mirroring GEP's is_index case above. Without it
                // the register stayed untyped (`auto r{};`) and the
                // collection call on it was emitted raw.
                bool is_index2 = !ins.extra.empty() &&
                    std::all_of(ins.extra.begin(), ins.extra.end(),
                                [](unsigned char c){ return std::isdigit(c); });
                if (is_index2) {
                    if (obj_struct2.size() >= 2 && obj_struct2.front() == '(' &&
                        obj_struct2.back() == ')') {
                        auto elems = fntype::split_top_level(
                            obj_struct2.substr(1, obj_struct2.size() - 2));
                        size_t idx = static_cast<size_t>(std::stoul(ins.extra));
                        if (idx < elems.size()) {
                            std::string e = elems[idx];
                            while (!e.empty() && e.front() == ' ') e.erase(0, 1);
                            IRType et = e == "int" ? IRType::I64 : e == "float" ? IRType::F64
                                      : e == "bool" ? IRType::Bool : e == "str" ? IRType::String
                                      : IRType::Struct;
                            std::string ct = xil_cpp_type(et, et == IRType::Struct ? e : "");
                            if (!ct.empty())
                                set_reg_type(ins.dest, ct + "*",
                                             et == IRType::Struct ? e : "");
                        }
                    }
                    return;
                }
                const IRParam* field2 = find_field(obj_struct2, ins.extra);
                if (!field2) return;
                std::string ct2 = xil_cpp_type(field2->type, field2->type_name);
                // A field of a `ref` parameter is const in C++:
                // &p.field has type const Field*. Declaring the
                // register Field* made every read-only collection
                // method through a ref forge field (p.v.get(i))
                // fail C++ compilation. Mutating methods there are
                // XP3003 in sema, so the const pointer is only ever
                // read through.
                std::string base_name = strip_pct(ins.operands[0]);
                for (auto& prm : fn_.params) {
                    if (prm.name == base_name &&
                        prm.type_name.compare(0, 4, "ref ") == 0) {
                        ct2 = "const " + ct2;
                        break;
                    }
                }
                if (!ct2.empty()) set_reg_type(ins.dest, ct2 + "*", field2->type_name);
                return;
            }
            case IROpcode::AddrOf: {
                // Pointer-to-T from a T-typed value register — used
                // by method-call lowering to build the implicit self
                // argument. The struct name (3rd set_reg_type arg)
                // matters here too: a later self->field access inside
                // the callee (via GEP, once resolved as Ptr-typed)
                // needs it, the same as any other struct-typed
                // register.
                note_register(ins.dest);
                if (ins.operands.empty()) return;
                auto [ct, sn] = infer_operand_type(ins.operands[0]);
                if (!ct.empty()) {
                    // A `ref T` / `mut_ref T` operand's C++ type is a
                    // reference (`const T&` / `T&`), so its address is
                    // `const T*` / `T*` — appending "*" to the
                    // reference spelling declared the invalid
                    // `const T&*` (non-mutating method on a `ref`
                    // receiver). Convert the reference to a pointer
                    // instead, keeping the const a `ref` carries.
                    std::string pt = ct;
                    if (pt.back() == '&') {
                        pt.pop_back();
                        while (!pt.empty() && pt.back() == ' ')
                            pt.pop_back();
                    }
                    set_reg_type(ins.dest, pt + "*", sn);
                }
                return;
            }
            case IROpcode::Spawn: {
                // extra distinguishes what kind of construction this
                // is: "tuple" (a TupleExpr — element types inferred
                // from each operand), or "EnumName::VariantName" (see
                // ir_lower.cpp's CallExpr/MemberExpr enum-construction
                // lowering) — the register's real C++ type is the
                // *enum* (Status), not the qualified variant path
                // itself.
                note_register(ins.dest);
                if (ins.extra == "tuple") {
                    std::string tup = "std::tuple<";
                    // The XPhage tuple type string "(T, U, ...)"
                    // must ride along as the register's struct
                    // name: a later positional GEP (`(h, 7).0`)
                    // reads the element type out of it (see the
                    // GEP index case).  Without it the element
                    // register never resolved and was declared
                    // `auto rN{};` — invalid C++ that only the
                    // XIL leg of CI caught (tuple-literal
                    // element access, region_closure_tuple_elem).
                    std::string xp_tup = "(";
                    bool all_known = true;
                    for (size_t i = 0; i < ins.operands.size(); i++) {
                        if (i) { tup += ", "; xp_tup += ", "; }
                        auto [ct, sn] = infer_operand_type(ins.operands[i]);
                        if (ct.empty()) { all_known = false; break; }
                        tup += ct;
                        // Element XPhage type: the struct/type
                        // name when known, else the scalar
                        // spelling the GEP index case maps back.
                        xp_tup += !sn.empty() ? sn
                            : ct == "long long"   ? "int"
                            : ct == "double"      ? "float"
                            : ct == "bool"        ? "bool"
                            : ct == "std::string" ? "str"
                            : ct;
                    }
                    tup += ">";
                    xp_tup += ")";
                    if (all_known) set_reg_type(ins.dest, tup, xp_tup);
                    return;
                }
                // Realm-qualified enum extra is
                // "Geometry::Shape::Square": enum name is all
                // but the last segment.
                size_t sep = ins.extra.rfind("::");
                std::string enum_name = (sep == std::string::npos) ? ins.extra
                                                                     : ins.extra.substr(0, sep);
                if (enums_.decls.count(enum_name)) {
                    set_reg_type(ins.dest, xil_cpp_name(enum_name), enum_name);
                }
                return;
            }
            case IROpcode::Add: case IROpcode::Sub: case IROpcode::Mul:
            case IROpcode::Div: case IROpcode::Mod: {
                note_register(ins.dest);
                if (ins.operands.size() < 2) return;
                if (!ins.ty.empty() && !xil_sized_cpp(ins.ty).empty()) {
                    set_reg_type(ins.dest, xil_sized_cpp(ins.ty));
                    return;
                }
                auto [lt, ls] = infer_operand_type(ins.operands[0]);
                auto [rt, rs] = infer_operand_type(ins.operands[1]);
                (void)ls; (void)rs;
                // Arithmetic on any float operand promotes to double;
                // otherwise integer; string '+' (concatenation) stays
                // std::string.
                if (lt == "std::string" || rt == "std::string") set_reg_type(ins.dest, "std::string");
                else if (lt == "double" || rt == "double")      set_reg_type(ins.dest, "double");
                else if (!lt.empty() || !rt.empty())            set_reg_type(ins.dest, "long long");
                return;
            }
            case IROpcode::Eq: case IROpcode::Ne: case IROpcode::Lt:
            case IROpcode::Le: case IROpcode::Gt: case IROpcode::Ge:
            case IROpcode::And: case IROpcode::Or:
                note_register(ins.dest);
                set_reg_type(ins.dest, "bool");
                return;
            case IROpcode::Not: {
                // Logical "!x" is always bool; bitwise "~x" (tagged
                // via extra=="bitwise" — see ir_lower.cpp's UnaryOp
                // case) preserves its operand's numeric type instead
                // — ~5 on an int should stay an int, not collapse to
                // bool the way a bare "not" case would have. This
                // split only matters once ~ is distinguishable from !
                // at all, which it wasn't before the UnaryOp fix.
                note_register(ins.dest);
                if (!ins.ty.empty() && !xil_sized_cpp(ins.ty).empty()) {
                    set_reg_type(ins.dest, xil_sized_cpp(ins.ty));
                    return;
                }
                if (ins.extra == "bitwise" && !ins.operands.empty()) {
                    auto [ct, sn] = infer_operand_type(ins.operands[0]);
                    if (!ct.empty()) { set_reg_type(ins.dest, ct, sn); return; }
                }
                set_reg_type(ins.dest, "bool");
                return;
            }
            case IROpcode::Await:
                note_register(ins.dest);
                return; // resolved opportunistically like any other register; no
                        // special-case type available without future<T> tracking
            case IROpcode::Absorb:
                // EventBus::on() returns void (see the inline
                // EventBus class in the prelude) — Absorb's dest
                // register is never actually a meaningful value, it
                // exists only because every IR instruction with a
                // side effect happens to be modeled with a dest slot
                // in this IR. Emission (below) does not assign
                // through it; the type only needs to be something
                // legal to default-construct so the hoisted
                // declaration compiles, even though it's unused.
                note_register(ins.dest);
                set_reg_type(ins.dest, "bool");
                return;
            case IROpcode::EnumMatch: {
                // Tag-comparison result, always bool.
                note_register(ins.dest);
                set_reg_type(ins.dest, "bool");
                // If this pattern binds a payload value (e.g. `msg` in
                // `diverge Status.Error(msg) -> ...`), the binding
                // needs its own hoisted declaration — like every other
                // local — because a goto from an *earlier* arm's "no
                // match, skip to end" branch can jump past this arm
                // entirely, and C++ forbids a goto crossing a
                // variable's initialization. Declaring the binding
                // inline at the point of use (the first version of
                // this code) compiled fine for a single-arm probe but
                // broke the moment a second, later arm's fallthrough
                // goto needed to jump over it. Registering it here so
                // it's hoisted uninitialized (like every other
                // register) fixes this the same way it's already
                // fixed for everything else.
                if (ins.operands.size() > 1 && !ins.operands[1].empty()) {
                    size_t sep = ins.extra.find('.');
                    std::string enum_name = (sep == std::string::npos) ? "" : ins.extra.substr(0, sep);
                    std::string variant_name = (sep == std::string::npos) ? ins.extra : ins.extra.substr(sep + 1);
                    auto vit = enums_.variant_index.find(enum_name + "::" + variant_name);
                    auto eit = enums_.decls.find(enum_name);
                    if (vit != enums_.variant_index.end() && eit != enums_.decls.end()) {
                        auto& variant = eit->second.variants[vit->second];
                        // Which payload field this binding takes: the
                        // optional third operand ir_lower's ProbeStmt
                        // lowering emits (absent — field 0 — for the
                        // single-binding EnumMatch `?` emits).
                        size_t field_idx = 0;
                        if (ins.operands.size() > 2 && !ins.operands[2].empty() &&
                            std::isdigit((unsigned char)ins.operands[2][0]))
                            field_idx = (size_t)std::stoul(ins.operands[2]);
                        if (field_idx < variant.payload.size()) {
                            std::string ct = xil_cpp_type(variant.payload[field_idx].type, variant.payload[field_idx].type_name);
                            // Must also pass type_name (the third
                            // arg) when the payload is itself a
                            // struct — e.g. Option<User>.Some's
                            // payload is a real `User` value, and a
                            // later `user.name` field access (GEP)
                            // needs reg_struct_name_["user"] = "User"
                            // to resolve which field "name" even is.
                            // Omitting this (the original version of
                            // this line) left the binding with a
                            // correct *type* (User) but no struct
                            // registry entry, so the GEP on it later
                            // silently fell back to unresolved auto —
                            // this didn't surface with Status's str/
                            // int payloads earlier since neither of
                            // those is IRType::Struct, only Option<T>
                            // instantiated with a struct type argument
                            // (User) exercised this path at all.
                            set_reg_type(ins.operands[1], ct.empty() ? "auto" : ct,
                                         variant.payload[field_idx].type_name);
                        }
                    }
                }
                return;
            }
            case IROpcode::MakeClosure: {
                // extra = "<lifted fn>\n<fn type>\n<captures>"
                note_register(ins.dest);
                size_t nl1 = ins.extra.find('\n');
                size_t nl2 = nl1 == std::string::npos
                                 ? std::string::npos
                                 : ins.extra.find('\n', nl1 + 1);
                if (nl1 != std::string::npos) {
                    std::string fn_type = ins.extra.substr(
                        nl1 + 1, nl2 == std::string::npos
                                     ? std::string::npos
                                     : nl2 - nl1 - 1);
                    set_reg_type(ins.dest, xil_fn_cpp_type(fn_type),
                                 fntype::canonical(fn_type));
                }
                return;
            }
            case IROpcode::CallClosure: {
                // extra = the closure's function type
                note_register(ins.dest);
                std::vector<std::string> ps;
                std::string r;
                if (fntype::split_fn_type(ins.extra, ps, r) && r != "void")
                    set_reg_type(ins.dest, xil_cpp_type_from_string(r),
                                 fntype::strip_qualifiers(r));
                return;
            }
            case IROpcode::Load: {
                // *ptr — capturing `self` snapshots the receiver.
                // A raw-pointer operand (*mut int) loads its pointee
                // type instead of the pointer type itself.
                note_register(ins.dest);
                if (!ins.dest.empty() && !ins.operands.empty())
                    deref_lvalue_[strip_pct(ins.dest)] = ins.operands[0];
                if (!ins.operands.empty()) {
                    auto [ct, sn] = infer_operand_type(ins.operands[0]);
                    (void)ct;
                    std::string pointee = sn;
                    if (sn.compare(0, 5, "*mut ") == 0) pointee = sn.substr(5);
                    else if (sn.compare(0, 7, "*const ") == 0) pointee = sn.substr(7);
                    if (!pointee.empty())
                        set_reg_type(ins.dest,
                                     xil_cpp_type_from_string(pointee), pointee);
                }
                return;
            }
            default:
                note_register(ins.dest);
                return;
        }
    }

    // ── Phase 2: instruction -> C++ statement ──────────────────
    std::string ref(const std::string& v, bool flux_value = true) {
        // Render an operand for use inside an expression: strip the
        // '%' SSA marker for registers/globals, pass literals through
        // unchanged. A flux global's value lives in `.value` (its
        // storage is Flux<T>); reading/mutating through the Flux
        // wrapper itself has no push/field/index members. The one
        // exception is a plain whole assignment, which writes the
        // Flux so observers are notified (flux_value=false there).
        if (is_percent_ref(v)) {
            std::string name = strip_pct(v);
            if (is_ref_reg(name)) return "(*" + cpp_reg(name) + ")";
            if (flux_value && globals_.flux.count(name) &&
                !is_param(name) && !is_capture(name))
                return cpp_reg(name) + ".value";
            return cpp_reg(name);
        }
        std::string typed;
        if (xil_typed_literal(v, typed)) return typed;
        // A bare integer literal needs a suffix, mirroring the AST
        // emitter's IntLit rule: without one, a value past i64's max
        // (e.g. the 9223372036854775808 in `0 - 9223372036854775808`,
        // the lowered form of the minimum int) is an unsigned constant
        // in C++ and g++ WARNS about it -- and the warning text lands
        // in the program's output, since the driver merges the C++
        // compiler's stderr into it.
        if (!v.empty()) {
            size_t i = (v[0] == '-' || v[0] == '+') ? 1 : 0;
            bool digits = i < v.size();
            for (size_t k = i; k < v.size() && digits; k++)
                digits = std::isdigit((unsigned char)v[k]) != 0;
            if (digits) {
                unsigned long long uv = std::strtoull(v.c_str() + i, nullptr, 10);
                return v + (uv > 9223372036854775807ULL ? "ULL" : "LL");
            }
        }
        return v;
    }

    // The real lvalue expression for an operand produced by GEP
    // (a field access), recursing through nested field accesses:
    // a.b.v, not the scratch register that read a copy of it.
    // Returns "" when the operand is not a field access.
    std::string lvalue_expr(const std::string& v, int depth = 0) {
        if (depth > 32 || !is_percent_ref(v)) return "";
        auto dit = deref_lvalue_.find(strip_pct(v));
        if (dit != deref_lvalue_.end()) {
            std::string inner = lvalue_expr(dit->second, depth + 1);
            if (inner.empty()) inner = ref(dit->second);
            return "*" + inner;
        }
        auto it = gep_lvalue_.find(strip_pct(v));
        if (it == gep_lvalue_.end()) return "";
        std::string obj = it->second.first;
        std::string field = it->second.second;
        std::string obj_expr = lvalue_expr(obj, depth + 1);
        bool obj_is_ptr = false;
        if (obj_expr.empty()) {
            obj_expr = ref(obj);
            std::string obj_name = strip_pct(obj);
            auto rit = reg_types_.find(obj_name);
            if (rit != reg_types_.end() && !rit->second.cpp_type.empty() &&
                rit->second.cpp_type.back() == '*')
                obj_is_ptr = true;
            else if (is_param(obj_name)) {
                for (auto& prm : fn_.params)
                    if (prm.name == obj_name && prm.type == IRType::Ptr)
                        obj_is_ptr = true;
            }
        }
        bool numeric = !field.empty() &&
            std::all_of(field.begin(), field.end(),
                        [](unsigned char c){ return std::isdigit(c); });
        if (numeric) return "std::get<" + field + ">(" + obj_expr + ")";
        return obj_expr + (obj_is_ptr ? "->" : ".") + xil_cpp_name(field);
    }

    // Argument rendering for a ref/mut_ref parameter: bind to the
    // real field when the argument is a field access.
    std::string ref_arg(const std::string& v, bool borrowed) {
        if (borrowed) {
            std::string lv = lvalue_expr(v);
            if (!lv.empty()) return lv;
        }
        return ref(v);
    }

    void emit_instr(const IRInstr& ins, std::ostringstream& s) {
        auto d = [&]() -> std::string { return cpp_reg(strip_pct(ins.dest)); };
        // True if ins.dest actually got a hoisted declaration in
        // emit()'s forward-declare pass — i.e. it's resolved to a
        // real type, or (unresolved) still read as an operand
        // somewhere. False means the register was pruned as a pure
        // discard (see emit()'s comment) and assigning to d() would
        // be a use of an undeclared identifier.
        auto dest_declared = [&]() -> bool {
            if (ins.dest.empty()) return false;
            std::string name = strip_pct(ins.dest);
            auto it = reg_types_.find(name);
            if (it == reg_types_.end()) return false;
            return it->second.resolved || used_as_operand_.count(name) > 0;
        };
        switch (ins.op) {
            case IROpcode::Alloca:
                // Declaration already hoisted in phase 2a; nothing to
                // emit here unless there's no initializing Store at
                // all, which is fine — it's already default-{}-init'd.
                return;

            case IROpcode::Store: {
                if (ins.operands.size() < 2) return;
                // `x op= v`: ir_lower records the operator in `extra`; the emitter used
                // to ignore it, so `x += 5` stored 5 (a silent wrong answer). A typed
                // shift goes through the masking helper; every other compound operator
                // is the C++ one (which also narrows to a sized left-hand side).
                static const std::unordered_set<std::string> kCompound = {
                    "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "<<=", ">>="};
                auto assign_text = [&](const std::string& lhs, const std::string& rhs) -> std::string {
                    // String append fast path (ir_lower): in-place
                    // += on the std::string, amortized growth.
                    if (ins.extra == "str_append") return lhs + " += " + rhs;
                    if (!kCompound.count(ins.extra)) return lhs + " = " + rhs;
                    std::string sized = xil_sized_cpp(ins.ty);
                    if (!sized.empty() && (ins.extra == "<<=" || ins.extra == ">>="))
                        return lhs + " = _xp_" + (ins.extra == "<<=" ? "shl" : "shr") + "<" + sized + ">(" + lhs + ", " + rhs + ")";
                    return lhs + " " + ins.extra + " " + rhs;
                };
                std::string dst = ins.operands[1];
                // If the Store's destination is actually a
                // GEP-produced field reference (see gep_lvalue_
                // above), write through to the real struct member
                // (`obj.field = val`) instead of assigning to the
                // scratch register the GEP's read happened to use —
                // that scratch register is not the struct at all.
                std::string dst_name = is_percent_ref(dst) ? strip_pct(dst) : dst;
                // `self = value` lowers the destination to the
                // %self pointer place, and `*p = value` to the
                // Load register naming *p: both write through the
                // pointer, never into a snapshot register.
                {
                    std::string through;
                    auto dit = deref_lvalue_.find(dst_name);
                    if (dit != deref_lvalue_.end())
                        through = "*" + ref(dit->second);
                    else if (dst_name == "self" && is_param(dst_name)) {
                        for (auto& prm : fn_.params)
                            if (prm.name == dst_name && prm.type == IRType::Ptr)
                                through = "*self";
                    }
                    if (!through.empty()) {
                        s << "    " << assign_text(through,
                                                   ref(ins.operands[0])) << ";\n";
                        return;
                    }
                }
                auto git = gep_lvalue_.find(dst_name);
                if (git != gep_lvalue_.end()) {
                    // lvalue_expr recurses through nested field
                    // accesses (w.inner.n, self.inner.items): the
                    // one-level spelling wrote into the scratch
                    // copy the inner GEP read, silently losing
                    // every nested field store on this backend.
                    std::string lhs_text = lvalue_expr(dst);
                    s << "    " << assign_text(lhs_text,
                                         ref(ins.operands[0])) << ";\n";
                    return;
                }
                if (is_ref_reg(dst_name)) {
                    // Ref/mut_ref binding: a ref-typed source
                    // rebinds the pointer; a value source assigns
                    // through it (compound always through).
                    std::string src_name = is_percent_ref(ins.operands[0])
                        ? strip_pct(ins.operands[0]) : "";
                    bool src_is_ref = is_ref_reg(src_name) ||
                        (is_param(src_name) && [&] {
                            for (auto& prm : fn_.params)
                                if (prm.name == src_name)
                                    return prm.type_name.compare(0, 4, "ref ") == 0 ||
                                           prm.type_name.compare(0, 8, "mut_ref ") == 0;
                            return false;
                        }());
                    if (src_is_ref && !kCompound.count(ins.extra) &&
                        ins.extra != "str_append")
                        s << "    " << cpp_reg(dst_name) << " = &"
                          << ref(ins.operands[0]) << ";\n";
                    else
                        s << "    " << assign_text(ref(dst),
                                                   ref(ins.operands[0])) << ";\n";
                    return;
                }
                {
                    bool plain_whole = !kCompound.count(ins.extra) &&
                                       ins.extra != "str_append" &&
                                       ins.extra != "global_init";
                    s << "    " << assign_text(ref(dst, !plain_whole),
                                               ref(ins.operands[0])) << ";\n";
                }
                return;
            }

            case IROpcode::AddrOf: {
                if (ins.operands.empty()) return;
                s << "    " << d() << " = &" << ref_arg(ins.operands[0], true)
                  << ";\n";
                return;
            }

            case IROpcode::Call: {
                std::string callee = strip_pct(ins.extra);
                if (callee == "$cast") {
                    if (ins.operands.empty()) return;
                    std::string to = xil_sized_cpp(ins.ty);
                    if (to.empty()) to = ins.ty == "int" ? "long long" : ins.ty == "float" ? "double"
                                        : ins.ty == "bool" ? "bool" : xil_cpp_type_from_string(ins.ty);
                    if (ins.ty == "char" && ins.from_ty != "char")
                        s << "    " << d() << " = _xp_to_char(static_cast<uint64_t>(" << ref(ins.operands[0]) << "));\n";
                    else
                    // float -> integer truncates toward zero and saturates (NaN -> 0)
                    if (xil_is_int_name(ins.ty) && xil_is_float_name(ins.from_ty))
                        s << "    " << d() << " = _xp_f2i<" << to << ">(" << ref(ins.operands[0]) << ");\n";
                    else if ((!ins.ty.empty() && ins.ty[0] == '*') ||
                             (!ins.from_ty.empty() && ins.from_ty[0] == '*'))
                        // Raw-pointer cast (see the AST emission).
                        s << "    " << d() << " = reinterpret_cast<" << to << ">(" << ref(ins.operands[0]) << ");\n";
                    else
                        s << "    " << d() << " = static_cast<" << to << ">(" << ref(ins.operands[0]) << ");\n";
                    return;
                }
                // obj.method(args...) on a builtin Vec<T>/Map<K,V>/
                // Set<T> — tagged by ir_lower.cpp's CallExpr lowering
                // with a "$coll:" extra prefix (see its own comment),
                // or "$collptr:" when the receiver came from GEPAddr
                // (a struct-field receiver, e.g. `b.items.push(x)` —
                // see ir_lower.cpp's own comment on why this needs a
                // pointer rather than lower_expr's usual value-copy).
                // operands[0] is the receiver itself for "$coll:" (not
                // &receiver — unlike a real impl method call below,
                // STL container methods are called directly on the
                // object), or a pointer to it for "$collptr:" (needing
                // "->"/"(*recv)." dereference — see recv construction
                // below), the rest are the call's real arguments.
                // Handled as its own branch, before the generic
                // extern/math/free-function dispatch below, since this
                // needs genuine C++ member-call syntax (obj.method(...))
                // rather than a free function call — a shape none of
                // the branches below produce.
                if (callee == "$str_append_at" ||
                    callee == "$str_append_at_ptr") {
                    // v[i] += rhs / v[i] = v[i] + rhs: append in
                    // place on the element (bounds-checked with
                    // the Vec.set panic contract).
                    if (ins.operands.size() != 3) return;
                    std::string recv = callee == "$str_append_at_ptr"
                        ? ("(*" + ref(ins.operands[0]) + ")")
                        : ref(ins.operands[0]);
                    std::string call_expr =
                        "[&]{ auto _xp_i = (long long)(" + ref(ins.operands[1]) +
                        "); if (_xp_i < 0 || _xp_i >= (long long)" + recv +
                        ".size()) panic(\"Vec.set: index out of range\"); " +
                        recv + "[(size_t)_xp_i] += " + ref(ins.operands[2]) +
                        "; return " + recv + "[(size_t)_xp_i]; }()";
                    if (dest_declared())
                        s << "    " << d() << " = " << call_expr << ";\n";
                    else
                        s << "    " << call_expr << ";\n";
                    return;
                }
                bool is_coll_ptr = callee.compare(0, 9, "$collptr:") == 0;
                if (callee.compare(0, 6, "$coll:") == 0 || is_coll_ptr) {
                    std::string method = callee.substr(is_coll_ptr ? 9 : 6);
                    if (ins.operands.empty()) { return; }
                    std::string recv = is_coll_ptr ? ("(*" + ref(ins.operands[0]) + ")")
                                                    : ref(ins.operands[0]);
                    std::ostringstream cargs;
                    for (size_t i = 1; i < ins.operands.size(); i++) {
                        if (i > 1) cargs << ", ";
                        cargs << ref(ins.operands[i]);
                    }
                    // Resolve which collection kind (Vec/Map/Set) the
                    // receiver actually is, so push/get/set/etc. map to
                    // the right STL member — the method name alone
                    // isn't enough (e.g. "len" is shared by all three,
                    // but "push" only makes sense for Vec).
                    auto [recv_ct, recv_struct_raw] = infer_operand_type(ins.operands[0]);
                    const std::string recv_struct = xil_strip_ownership(recv_struct_raw);
                    std::string kind = recv_struct.compare(0, 4, "Vec<") == 0 ? "Vec"
                                      : recv_struct.compare(0, 4, "Map<") == 0 ? "Map"
                                      : recv_struct.compare(0, 4, "Set<") == 0 ? "Set" : "";
                    std::string call_expr;
                    // Key/element types of the receiver, for the
                    // enumeration snapshots and the float-key check.
                    std::vector<std::string> recv_args;
                    if (kind == "Map" || kind == "Set") {
                        std::string inner = recv_struct.substr(4, recv_struct.size() - 5);
                        recv_args = fntype::split_top_level(inner);
                        if (!recv_args.empty() &&
                            (recv_args[0] == "float" || recv_args[0] == "double" || recv_args[0] == "f32"))
                            throw std::runtime_error(std::string(kind == "Map" ? "Map key type '" : "Set element type '") +
                                recv_args[0] + "' is not supported (keys are int-family, bool, char, or str)");
                    }
                    if (kind == "Vec") {
                        if (method == "push")      {
                            // push_back returns void — statement form,
                            // not a value-producing call_expr (mirrors
                            // the pre-existing discarded-call-result
                            // bug elsewhere in this emitter — see the
                            // used_as_operand pruning in emit()'s
                            // forward-declare pass — by simply never
                            // routing push's dest register through d()
                            // at all).
                            s << "    " << recv << ".push_back(" << cargs.str() << ");\n";
                            return;
                        }
                        else if (method == "get" || method == "at")  {
                            // Same bounds contract as the AST backend:
                            // panic("Vec.get: index out of range"),
                            // never std::vector::at's abort.
                            call_expr = "[&]{ auto _xp_i = (long long)(" + ref(ins.operands[1]) +
                                        "); if (_xp_i < 0 || _xp_i >= (long long)" + recv + ".size())" +
                                        " panic(\"Vec.get: index out of range\");" +
                                        " return " + recv + "[(size_t)_xp_i]; }()";
                        }
                        else if (method == "get_unchecked" ||
                                 method == "at_unchecked") {
                            // Lysogen Phase 5: the middle-end proof
                            // pass proved 0 <= index < len here;
                            // the check is eliminated, not skipped
                            // on faith.
                            call_expr = recv + "[(size_t)(long long)(" +
                                        ref(ins.operands[1]) + ")]";
                        }
                        else if (method == "set")  {
                            // v.set(i, x) evaluates to the stored
                            // value (an assignment expression), like
                            // the AST backend — so it can be a
                            // call_expr, not a statement. Bounds-checked
                            // with the shared panic message, as there.
                            call_expr = "[&]{ auto _xp_i = (long long)(" + ref(ins.operands[1]) +
                                        "); if (_xp_i < 0 || _xp_i >= (long long)" + recv + ".size())" +
                                        " panic(\"Vec.set: index out of range\");" +
                                        " auto _xp_pv = " + ref(ins.operands[2]) + ";" +
                                        " " + recv + "[(size_t)_xp_i] = _xp_pv; return _xp_pv; }()";
                        }
                        else if ((method == "len" || method == "size"))  call_expr = recv + ".size()";
                        else if (method == "pop")  {
                            // std::vector::pop_back() returns void, but
                            // XPhage's pop() returns the removed
                            // element — wrap in an inline lambda that
                            // reads back() before popping. An empty pop
                            // panics with the shared message (it was a
                            // segfault here before).
                            call_expr = "[&]{ if (" + recv + ".empty()) panic(\"Vec.pop: empty Vec\");" +
                                        " auto _xp_pv = " + recv + ".back(); " +
                                        recv + ".pop_back(); return _xp_pv; }()";
                        }
                        else if (method == "clear") {
                            s << "    " << recv << ".clear();\n";
                            return;
                        }
                        else if (method == "reserve") {
                            // Capacity only; non-positive is a
                            // no-op (same contract as AST/native).
                            s << "    { auto _xp_n = (long long)("
                              << ref(ins.operands[1])
                              << "); if (_xp_n > 0) " << recv
                              << ".reserve((size_t)_xp_n); }\n";
                            return;
                        }
                        else if (method == "is_empty") call_expr = "(" + recv + ".empty())";
                        else if (method == "first")
                            call_expr = "[&]{ if (" + recv + ".empty()) panic(\"Vec.first: empty Vec\");" +
                                        " return " + recv + ".front(); }()";
                        else if (method == "last")
                            call_expr = "[&]{ if (" + recv + ".empty()) panic(\"Vec.last: empty Vec\");" +
                                        " return " + recv + ".back(); }()";
                        else if (method == "remove_at") {
                            call_expr = "[&]{ auto _xp_i = (long long)(" + ref(ins.operands[1]) +
                                        "); if (_xp_i < 0 || _xp_i >= (long long)" + recv + ".size())" +
                                        " panic(\"Vec.remove_at: index out of range\");" +
                                        " auto _xp_pv = " + recv + "[(size_t)_xp_i]; " +
                                        recv + ".erase(" + recv + ".begin() + _xp_i); return _xp_pv; }()";
                        }
                        else call_expr = recv + "." + method + "(" + cargs.str() + ")";
                    } else if (kind == "Map") {
                        if (method == "set") {
                            // Assignment expression — evaluates to
                            // the stored value, like the AST backend.
                            call_expr = "(" + recv + "[" + ref(ins.operands[1]) + "] = " +
                                        ref(ins.operands[2]) + ")";
                        }
                        // Map.get's contract on every backend: a
                        // missing key panics with this exact message
                        // (the LLVM runtime panics identically),
                        // never std::map::at's abort, never a
                        // silent default.
                        // Receiver bound once (see the AST emission:
                        // a spliced-twice temporary receiver gave a
                        // dangling iterator and a wrong value).
                        else if (method == "get")
                            call_expr = "[&]{ auto&& _xp_m = " + recv + "; auto _xp_it = _xp_m.find(" + cargs.str() +
                                        "); if (_xp_it == _xp_m.end()) panic(\"Map.get: key not present\");" +
                                        " return _xp_it->second; }()";
                        else if (method == "get_or")
                            call_expr = "[&]{ auto&& _xp_m = " + recv + "; auto _xp_it = _xp_m.find(" + ref(ins.operands[1]) +
                                        "); return _xp_it == _xp_m.end() ? (" +
                                        ref(ins.operands[2]) + ") : _xp_it->second; }()";
                        else if (method == "has")      call_expr = "(" + recv + ".count(" + cargs.str() + ") > 0)";
                        else if (method == "remove")   call_expr = recv + ".erase(" + cargs.str() + ")";
                        else if ((method == "len" || method == "size"))      call_expr = recv + ".size()";
                        else if (method == "clear") {
                            s << "    " << recv << ".clear();\n";
                            return;
                        }
                        else if (method == "is_empty") call_expr = "(" + recv + ".empty())";
                        else if ((method == "keys" || method == "values") && recv_args.size() == 2) {
                            // Enumeration snapshot in insertion
                            // order (see the AST emission).
                            std::string et = xil_cpp_type_from_string(method == "keys" ? recv_args[0] : recv_args[1]);
                            std::string part = method == "keys" ? "first" : "second";
                            call_expr = "[&]{ _xp_vec<" + et + "> _xp_vs; _xp_vs.reserve(" +
                                        recv + ".size()); for (const auto& _xp_p : " + recv +
                                        ") _xp_vs.push_back(_xp_p." + part + "); return _xp_vs; }()";
                        }
                        else call_expr = recv + "." + method + "(" + cargs.str() + ")";
                    } else if (kind == "Set") {
                        // std::set::insert returns std::pair<iterator,
                        // bool> — need .second for XPhage's add(), which
                        // returns just the "was newly inserted" bool
                        // (caught by testing: assigning the pair
                        // directly to a bool-typed register failed to
                        // compile).
                        if (method == "add")           call_expr = recv + ".insert(" + cargs.str() + ").second";
                        else if (method == "has")      call_expr = "(" + recv + ".count(" + cargs.str() + ") > 0)";
                        else if (method == "remove")   call_expr = recv + ".erase(" + cargs.str() + ")";
                        else if ((method == "len" || method == "size"))      call_expr = recv + ".size()";
                        else if (method == "clear") {
                            s << "    " << recv << ".clear();\n";
                            return;
                        }
                        else if (method == "is_empty") call_expr = "(" + recv + ".empty())";
                        else if (method == "to_vec" && recv_args.size() == 1)
                            call_expr = "_xp_vec<" + xil_cpp_type_from_string(recv_args[0]) + ">(" +
                                        recv + ".begin(), " + recv + ".end())";
                        else call_expr = recv + "." + method + "(" + cargs.str() + ")";
                    } else {
                        // Unresolved receiver kind (shouldn't happen —
                        // ir_lower.cpp only emits "$coll:" when the
                        // tracked var_types entry already matched
                        // Vec</Map</Set<) — fall back to a plain member
                        // call rather than silently dropping the
                        // instruction.
                        call_expr = recv + "." + method + "(" + cargs.str() + ")";
                    }
                    if (dest_declared())
                        s << "    " << d() << " = "
                          << (is_ref_reg(strip_pct(ins.dest))
                                  ? "&(" + call_expr + ")" : call_expr)
                          << ";\n";
                    else                 s << "    " << call_expr << ";\n";
                    return;
                }
                bool is_extern_call = funcs_.is_extern.count(callee) && funcs_.is_extern.at(callee);
                std::ostringstream args;
                if (is_extern_call) {
                    // extern "C" call: append .c_str() to every
                    // str-typed argument, matching the const char*
                    // parameter type the declaration was emitted
                    // with (see the forward-decl loop in
                    // transpile_ir). Positions beyond the recorded
                    // param list (e.g. a signature mismatch) are left
                    // unwrapped rather than guessed at.
                    auto& str_params = funcs_.extern_str_params.count(callee)
                                      ? funcs_.extern_str_params.at(callee)
                                      : std::vector<bool>{};
                    auto& closure_params =
                        funcs_.extern_closure_params.count(callee)
                            ? funcs_.extern_closure_params.at(callee)
                            : std::vector<bool>{};
                    for (size_t i = 0; i < ins.operands.size(); i++) {
                        if (i) args << ", ";
                        bool box = i < closure_params.size() && closure_params[i];
                        if (box) args << "_xp_task_box(";
                        args << ref(ins.operands[i]);
                        if (box) args << ")";
                        else if (i < str_params.size() && str_params[i])
                            args << ".c_str()";
                    }
                } else {
                    auto rp_it = funcs_.ref_params.find(callee);
                    for (size_t i = 0; i < ins.operands.size(); i++) {
                        if (i) args << ", ";
                        bool borrowed = rp_it != funcs_.ref_params.end() &&
                            i < rp_it->second.size() && rp_it->second[i] != 0;
                        std::string arg = ref_arg(ins.operands[i], borrowed);
                        // A method call on a `ref` receiver addresses
                        // it as `const T*` (AddrOf/GEPAddr keep the
                        // const), but every impl method's implicit
                        // self parameter is `T*` so a mutating method
                        // can write through it. XPhage mutability is
                        // sema's call, not C++ const's: calling a
                        // mutating method through a read-only `ref`
                        // is already XP3003 before codegen, so a
                        // const receiver here only ever reaches a
                        // non-mutating method — strip the C++ const
                        // back off, exactly as the AST backend's
                        // const method + const_cast self alias does.
                        if (i == 0 && funcs_.method_self.count(callee)) {
                            auto [act, asn] =
                                infer_operand_type(ins.operands[i]);
                            (void)asn;
                            if (act.compare(0, 6, "const ") == 0 &&
                                !act.empty() && act.back() == '*')
                                arg = "const_cast<" + act.substr(6) +
                                      ">(" + arg + ")";
                        }
                        args << arg;
                    }
                }
                std::string call_expr;
                if (callee.rfind("xp_agg_box__", 0) == 0 ||
                    callee.rfind("xp_agg_unbox__", 0) == 0 ||
                    callee.rfind("xp_agg_box_free__", 0) == 0) {
                    // EchoAgg<T> intrinsics (see AST backend): heap
                    // copy named by an int handle; unbox copies out;
                    // box_free destroys the boxed original. T from
                    // the callee's recorded signature.
                    auto strip_ref = [](std::string t) {
                        if (t.compare(0, 8, "mut_ref ") == 0) return t.substr(8);
                        if (t.compare(0, 4, "ref ") == 0) return t.substr(4);
                        return t;
                    };
                    std::string arg0 = ins.operands.empty()
                        ? "0" : ref(ins.operands[0]);
                    if (callee.rfind("xp_agg_box_free__", 0) == 0) {
                        std::string wt;
                        auto pit = funcs_.param_type_names.find(callee);
                        if (pit != funcs_.param_type_names.end() &&
                            pit->second.size() >= 2)
                            wt = strip_ref(pit->second[1]);
                        call_expr = "(delete reinterpret_cast<" +
                            xil_cpp_type(IRType::Struct, wt) + "*>(" +
                            arg0 + "), 0LL)";
                    } else if (callee.rfind("xp_agg_unbox__", 0) == 0) {
                        std::string rt;
                        auto rit = funcs_.rets.find(callee);
                        if (rit != funcs_.rets.end()) rt = rit->second.second;
                        call_expr = "(*reinterpret_cast<" +
                            xil_cpp_type(IRType::Struct, rt) + "*>(" +
                            arg0 + "))";
                    } else {
                        call_expr =
                            "reinterpret_cast<long long>(new auto(" +
                            arg0 + "))";
                    }
                } else if (callee == "fstring_format") {
                    // ins.operands[0] is the raw (unquoted, unescaped)
                    // f-string source text — a real interpolation
                    // pass belongs in the lexer/parser; XIL emission
                    // just forwards it as a runtime call so behavior
                    // matches the AST transpiler's f-string handling
                    // rather than silently truncating it.
                    call_expr = "xp_fstring_format(" + args.str() + ")";
                } else if (callee == "iter_has_next") {
                    call_expr = "xp_iter_has_next(" + args.str() + ")";
                } else if (is_extern_call) {
                    // Deliberately NOT xil_cpp_name(callee) — an
                    // extern symbol's name must match the external
                    // library's real exported symbol exactly (no "::"
                    // flattening, no C++-keyword rewriting). A
                    // str-typed return value is wrapped back into
                    // std::string so it behaves like any other
                    // XPhage string value at the call site (supports
                    // concatenation, xp_to_string, etc.) rather than
                    // leaking a raw const char* into code that
                    // expects std::string semantics.
                    bool wrap_return = funcs_.rets.count(callee) &&
                                        funcs_.rets.at(callee).first == IRType::String;
                    call_expr = extern_cpp_name(callee) + "(" + args.str() + ")";
                    if (wrap_return) call_expr = "std::string(" + call_expr + ")";
                } else {
                    call_expr = xil_cpp_name(callee) + "(" + args.str() + ")";
                }
                if (dest_declared())
                    s << "    " << d() << " = "
                      << (is_ref_reg(strip_pct(ins.dest))
                              ? "&(" + call_expr + ")" : call_expr)
                      << ";\n";
                else                 s << "    " << call_expr << ";\n";
                return;
            }

            case IROpcode::GEP: {
                if (ins.operands.empty()) return;
                // A purely-numeric extra ("0", "1", ...) is a tuple
                // positional index (point.0, point.1 — see
                // parse_member's NUMBER_INT handling), which needs
                // std::get<N>(obj) rather than ordinary obj.field
                // member-access syntax (a tuple has no named members
                // at all in the generated std::tuple<...> — there is
                // no "0" field to dot into).
                bool is_index = !ins.extra.empty() &&
                    std::all_of(ins.extra.begin(), ins.extra.end(),
                                [](unsigned char c){ return std::isdigit(c); });
                if (is_index) {
                    std::string lv = lvalue_expr(ins.operands[0]);
                    s << "    " << d() << " = std::get<" << ins.extra << ">("
                      << (lv.empty() ? ref(ins.operands[0]) : lv) << ");\n";
                    return;
                }
                {
                    // Nested field read (w.inner.n): read through
                    // the real place, not the inner GEP's copy —
                    // the copy is stale after any nested store.
                    std::string lv = lvalue_expr(ins.operands[0]);
                    if (!lv.empty()) {
                        s << "    " << d() << " = " << lv << "."
                          << xil_cpp_name(ins.extra) << ";\n";
                        return;
                    }
                }
                // A pointer-typed object (the implicit `self`
                // parameter inside a method body is the concrete
                // case — see ImplDecl's lowering, which gives self
                // IRType::Ptr — but this also covers any other
                // pointer-typed GEP target) needs `->` instead of
                // `.`. Detected via the operand's own already-
                // resolved C++ type string ending in '*', since the
                // register-type map is the one place this backend
                // already tracks "is this a pointer" reliably.
                std::string obj_ref = ref(ins.operands[0]);
                std::string obj_name = strip_pct(ins.operands[0]);
                bool is_ptr = false;
                auto rit = reg_types_.find(obj_name);
                if (rit != reg_types_.end() && !rit->second.cpp_type.empty() &&
                    rit->second.cpp_type.back() == '*') {
                    is_ptr = true;
                } else if (is_param(obj_name)) {
                    for (auto& p : fn_.params) {
                        if (p.name == obj_name && p.type == IRType::Ptr) { is_ptr = true; break; }
                    }
                }
                s << "    " << d() << " = " << obj_ref << (is_ptr ? "->" : ".")
                  << xil_cpp_name(ins.extra) << ";\n";
                return;
            }

            case IROpcode::GEPAddr: {
                if (ins.operands.empty()) return;
                // Identical is_ptr detection to GEP just above — see
                // its own comment. The only difference from GEP is
                // the leading "&" and not assigning through an
                // intermediate value copy: d() here is a pointer
                // register (see infer_instr's matching GEPAddr case),
                // and this takes the address of the real field
                // directly (&obj.field / &obj->field) rather than
                // reading the field's value into a copy first — see
                // GEPAddr's own comment in ir.hpp for the bug this
                // fixes (a mutating method call through a field
                // receiver silently mutating a throwaway copy).
                {
                    // Nested field address (w.inner.items.push):
                    // &w.inner.items, not &copy.items. A numeric
                    // extra is a tuple index: &std::get<N>(place),
                    // never &place.N (no such member exists).
                    bool is_index = !ins.extra.empty() &&
                        std::all_of(ins.extra.begin(), ins.extra.end(),
                                    [](unsigned char c){ return std::isdigit(c); });
                    std::string lv = lvalue_expr(ins.operands[0]);
                    if (!lv.empty()) {
                        if (is_index)
                            s << "    " << d() << " = &std::get<" << ins.extra
                              << ">(" << lv << ");\n";
                        else
                            s << "    " << d() << " = &" << lv << "."
                              << xil_cpp_name(ins.extra) << ";\n";
                        return;
                    }
                    if (is_index) {
                        std::string obj_ref = ref(ins.operands[0]);
                        std::string obj_name = strip_pct(ins.operands[0]);
                        auto rit = reg_types_.find(obj_name);
                        bool is_ptr = rit != reg_types_.end() &&
                            !rit->second.cpp_type.empty() &&
                            rit->second.cpp_type.back() == '*';
                        s << "    " << d() << " = &std::get<" << ins.extra
                          << ">(" << (is_ptr ? "*" + obj_ref : obj_ref)
                          << ");\n";
                        return;
                    }
                }
                std::string obj_ref = ref(ins.operands[0]);
                std::string obj_name = strip_pct(ins.operands[0]);
                bool is_ptr = false;
                auto rit2 = reg_types_.find(obj_name);
                if (rit2 != reg_types_.end() && !rit2->second.cpp_type.empty() &&
                    rit2->second.cpp_type.back() == '*') {
                    is_ptr = true;
                } else if (is_param(obj_name)) {
                    for (auto& p : fn_.params) {
                        if (p.name == obj_name && p.type == IRType::Ptr) { is_ptr = true; break; }
                    }
                }
                s << "    " << d() << " = &" << obj_ref << (is_ptr ? "->" : ".")
                  << xil_cpp_name(ins.extra) << ";\n";
                return;
            }

            case IROpcode::Add: case IROpcode::Sub: case IROpcode::Mul:
            case IROpcode::Div: case IROpcode::Mod:
            case IROpcode::Eq: case IROpcode::Ne: case IROpcode::Lt:
            case IROpcode::Le: case IROpcode::Gt: case IROpcode::Ge:
            case IROpcode::And: case IROpcode::Or: {
                if (ins.operands.size() < 2) return;
                static const std::unordered_map<std::string,std::string> opstr = {
                    {"+","+"}, {"-","-"}, {"*","*"}, {"/","/"}, {"%","%"},
                    // bitwise and shifts: these fell through to the default "+" before
                    {"&","&"}, {"|","|"}, {"^","^"}, {"<<","<<"}, {">>",">>"},
                    {"==","=="}, {"!=","!="}, {"<","<"}, {"<=","<="},
                    {">",">"}, {">=",">="},
                    {"&&","&&"}, {"and","&&"}, {"||","||"}, {"or","||"},
                };
                std::string op = "+";
                auto it = opstr.find(ins.extra);
                if (it != opstr.end()) op = it->second;
                std::string sized = xil_sized_cpp(ins.ty);
                if (!sized.empty()) {
                    // wraps at the type's width; shifts mask their count
                    if (op == "<<" || op == ">>")
                        s << "    " << d() << " = _xp_" << (op == "<<" ? "shl" : "shr") << "<" << sized << ">("
                          << ref(ins.operands[0]) << ", " << ref(ins.operands[1]) << ");\n";
                    else if (op == "/" || op == "%")
                        s << "    " << d() << " = _xp_" << (op == "/" ? "idiv" : "imod")
                          << "<" << sized << ">(" << ref(ins.operands[0]) << ", "
                          << ref(ins.operands[1]) << ");\n";
                    else
                        s << "    " << d() << " = static_cast<" << sized << ">(" << ref(ins.operands[0])
                          << " " << op << " " << ref(ins.operands[1]) << ");\n";
                    return;
                }
                if (op == "<<" || op == ">>") {
                    s << "    " << d() << " = " << ref(ins.operands[0]) << " " << op << " "
                      << ref(ins.operands[1]) << ";\n";
                    return;
                }
                if (op == "/" || op == "%") {
                    s << "    " << d() << " = _xp_" << (op == "/" ? "div" : "mod") << "("
                      << ref(ins.operands[0]) << ", " << ref(ins.operands[1]) << ");\n";
                    return;
                }
                s << "    " << d() << " = " << ref(ins.operands[0]) << " " << op
                  << " " << ref(ins.operands[1]) << ";\n";
                return;
            }

            case IROpcode::Not: {
                if (ins.operands.empty()) return;
                // "bitwise" (from a source-level `~x`) uses C++'s
                // bitwise-complement operator; everything else
                // (logical `!x`) uses logical negation, as before.
                std::string op = (ins.extra == "bitwise") ? "~" : "!";
                std::string sized = xil_sized_cpp(ins.ty);
                if (!sized.empty() && ins.extra == "bitwise") {
                    s << "    " << d() << " = static_cast<" << sized << ">(~" << ref(ins.operands[0]) << ");\n";
                    return;
                }
                s << "    " << d() << " = " << op << "(" << ref(ins.operands[0]) << ");\n";
                return;
            }

            case IROpcode::Br: {
                if (ins.extra == "break") { s << "    break;\n"; return; }
                if (ins.extra == "continue") { s << "    continue;\n"; return; }
                if (!ins.operands.empty()) s << "    goto " << ins.operands[0] << ";\n";
                return;
            }

            case IROpcode::BrCond: {
                if (ins.operands.size() < 3) return;
                s << "    if (" << ref(ins.operands[0]) << ") goto " << ins.operands[1]
                  << "; else goto " << ins.operands[2] << ";\n";
                return;
            }

            case IROpcode::Ret: {
                if (ins.operands.empty() || ins.operands[0] == "void") {
                    // Bare `return`: main exits 0 (its C++ signature
                    // is forced to int); a void pulse — IRType::Void
                    // for `-> void`, IRType::Auto for no declared
                    // return type, both emitted as C++ void — is a
                    // plain `return;` (Auto used to fall into the
                    // `return {};` arm and fail C++ compilation);
                    // a value pulse returns the default value.
                    if (fn_.name == "main") s << "    return 0;\n";
                    else if (fn_.ret_type == IRType::Void ||
                             fn_.ret_type == IRType::Auto) s << "    return;\n";
                    else s << "    return {};\n";
                } else if (ins.operands[0] == "0" && fn_.name == "main") {
                    s << "    return 0;\n";
                } else {
                    // Returning a ref/mut_ref: return the real
                    // place (h.items), not the GEP scratch register
                    // that holds a copy — `return r0;` returned a
                    // reference to a local and segfaulted.
                    bool ref_ret =
                        fn_.ret_type_name.compare(0, 4, "ref ") == 0 ||
                        fn_.ret_type_name.compare(0, 8, "mut_ref ") == 0;
                    s << "    return "
                      << (ref_ret ? ref_arg(ins.operands[0], true)
                                  : ref(ins.operands[0]))
                      << ";\n";
                }
                return;
            }

            case IROpcode::Beam: {
                std::string v = ins.operands.empty() ? "\"\"" : ref(ins.operands[0]);
                s << "    std::cout << _xp_show(" << v << ") << std::endl;\n";
                return;
            }

            case IROpcode::Bypass: {
                std::string v = ins.operands.empty() ? "\"\"" : ref(ins.operands[0]);
                s << "    std::system((" << v << ").c_str());\n";
                return;
            }

            case IROpcode::Emit: {
                std::string ev = ins.operands.empty() ? "\"\"" : ref(ins.operands[0]);
                s << "    EventBus::global().emit(" << ev << ");\n";
                return;
            }

            case IROpcode::Absorb: {
                std::string ev = ins.operands.empty() ? "\"\"" : ref(ins.operands[0]);
                // ins.extra carries the name of the handler function
                // ir_lower.cpp lowered the absorb body into (see the
                // AbsorbStmt case there). Previously this always
                // registered an empty no-op lambda regardless of
                // extra, silently discarding every absorb body — the
                // handler function must actually be invoked from
                // inside the lambda EventBus::on expects, since
                // EventBus's Handler signature takes a
                // std::unordered_map<std::string,std::string> payload
                // parameter that the generated handler_name() function
                // (always zero-arg, since payload capture isn't wired
                // up yet — see the language book's emit-with-data
                // examples for the feature this doesn't cover) doesn't
                // accept.
                std::string handler = ins.extra.empty() ? "" : xil_cpp_name(ins.extra);
                // EventBus::on() returns void — do not assign it to
                // d() (that register exists only for IR-shape
                // uniformity, see the inference-phase comment above).
                if (!handler.empty()) {
                    s << "    EventBus::global().on(" << ev
                      << ", [](const std::unordered_map<std::string,std::string>&){ "
                      << handler << "(); });\n";
                } else {
                    s << "    EventBus::global().on(" << ev
                      << ", [](const std::unordered_map<std::string,std::string>&){});\n";
                }
                return;
            }

            case IROpcode::Quantum: {
                s << "    // quantum block start (thread_spawn)\n";
                return;
            }

            case IROpcode::Spawn: {
                // extra == "tuple": construct via std::make_tuple.
                if (ins.extra == "tuple") {
                    std::ostringstream args;
                    for (size_t i = 0; i < ins.operands.size(); i++) {
                        if (i) args << ", ";
                        args << ref(ins.operands[i]);
                    }
                    s << "    " << d() << " = std::make_tuple(" << args.str() << ");\n";
                    return;
                }
                // Otherwise extra is "EnumName::VariantName" (see
                // ir_lower.cpp's CallExpr/MemberExpr enum-construction
                // lowering). Constructs via the static factory
                // emit_enum_decl() generated
                // (EnumName::make_VariantName(args...)) — deliberately
                // not xil_cpp_name(extra) as a single qualified callee
                // the way an ordinary function call would be, since
                // "EnumName::VariantName" needs to become
                // "EnumName::make_VariantName", not a flattened
                // "EnumName_VariantName" identifier.
                // Realm-qualified enum: extra is
                // "Geometry::Shape::Square" — the variant is the
                // last segment, the enum name everything before it.
                size_t sep = ins.extra.rfind("::");
                if (sep == std::string::npos) return;
                std::string enum_name   = xil_cpp_name(ins.extra.substr(0, sep));
                std::string variant_name = xil_cpp_name(ins.extra.substr(sep + 2));
                std::ostringstream args;
                for (size_t i = 0; i < ins.operands.size(); i++) {
                    if (i) args << ", ";
                    args << ref(ins.operands[i]);
                }
                s << "    " << d() << " = " << enum_name << "::make_" << variant_name
                  << "(" << args.str() << ");\n";
                return;
            }

            case IROpcode::EnumMatch: {
                // operands: {subject, binding_name_or_empty}
                // extra: "EnumName.VariantName" — dot-separated,
                // matching parse_probe_stmt's pattern text exactly
                // (arm->value is built as `name + "." + variant`, not
                // "::" — unlike Spawn's ir_lower.cpp construction
                // side, which does use "::"). Splitting on "::" here
                // (the original version of this code) silently found
                // no separator at all, so enum_name ended up empty
                // and variant_name ended up holding the *entire*
                // "Status.Ok" string — producing malformed C++ like
                // `::XpTag::Status.Ok`. EnumRegistry::variant_index is
                // keyed with "::" (to match Spawn/construction), so
                // the lookup key is rebuilt with "::" after parsing
                // the "." form apart.
                if (ins.operands.empty()) return;
                std::string subj = ref(ins.operands[0]);
                std::string binding = ins.operands.size() > 1 ? ins.operands[1] : "";
                size_t sep = ins.extra.find('.');
                std::string enum_name   = (sep == std::string::npos) ? "" : ins.extra.substr(0, sep);
                std::string variant_name = (sep == std::string::npos) ? ins.extra : ins.extra.substr(sep + 1);
                std::string cpp_enum   = xil_cpp_name(enum_name);
                std::string cpp_variant = xil_cpp_name(variant_name);
                std::string lookup_key = enum_name + "::" + variant_name;
                s << "    " << d() << " = (" << subj << ".xp_tag == " << cpp_enum
                  << "::XpTag::" << cpp_variant << ");\n";
                // A binding name means this variant is data-carrying
                // and the pattern wants its payload bound to a new
                // local — e.g. `diverge Status.Error(msg) -> ...`
                // binds msg. The extraction (std::get<N>) is only
                // safe to run once the tag comparison above has
                // already confirmed the variant matches, so it's
                // guarded by the same condition rather than
                // unconditionally executed — an unconditional
                // std::get on the wrong active alternative would
                // throw std::bad_variant_access at runtime.
                if (!binding.empty() && enums_.decls.count(enum_name)) {
                    auto vit = enums_.variant_index.find(lookup_key);
                    if (vit != enums_.variant_index.end()) {
                        size_t idx = vit->second;
                        // Plain, guarded assignment now, not `auto
                        // binding = cond ? ... : ...` — the binding's
                        // declaration is hoisted separately (see the
                        // inference-phase EnumMatch case), same as
                        // every other register, specifically so a
                        // goto from an earlier non-matching arm can
                        // legally jump over this statement to reach
                        // probe_end. The `if` guard (rather than an
                        // unconditional assignment) still matters: it
                        // is undefined behavior to std::get<N> an
                        // inactive std::variant alternative, and this
                        // instruction executes *before* control
                        // branches on the match result — it doesn't
                        // know yet whether the tag actually matched.
                        // std::get<N>(lvalue_variant) returns a
                        // reference (T&); wrapping in
                        // std::decay_t<...>(...) forces a copy so the
                        // assignment target (a plain T local, not a
                        // reference) is compatible.
                        // Payload field index for this binding (third
                        // operand; absent means field 0 — the `?` case).
                        size_t field_idx = 0;
                        if (ins.operands.size() > 2 && !ins.operands[2].empty() &&
                            std::isdigit((unsigned char)ins.operands[2][0]))
                            field_idx = (size_t)std::stoul(ins.operands[2]);
                        // A multi-field variant stores its fields as
                        // ONE std::tuple alternative (see
                        // emit_enum_decl), so field F is
                        // std::get<F>(std::get<idx>(payload)); a
                        // single-field variant stores the value
                        // directly as the alternative. The old code
                        // always emitted the single-field form, so a
                        // multi-field binding was assigned the whole
                        // tuple (a compile error for e.g. a str field,
                        // and silently the wrong value where the tuple
                        // happened to convert).
                        size_t payload_n = 1;
                        auto eit2 = enums_.decls.find(enum_name);
                        if (eit2 != enums_.decls.end() && idx < eit2->second.variants.size())
                            payload_n = eit2->second.variants[idx].payload.size();
                        std::string extract = "std::get<" + std::to_string(idx) + ">(" + subj + ".payload)";
                        if (payload_n > 1)
                            extract = "std::get<" + std::to_string(field_idx) + ">(" + extract + ")";
                        s << "    if (" << d() << ") " << cpp_reg(binding)
                          << " = std::decay_t<decltype(" << extract << ")>(" << extract << ");\n";
                    }
                }
                return;
            }

            case IROpcode::Chronos: {
                std::string ms = ins.operands.empty() ? "0" : ref(ins.operands[0]);
                s << "    std::this_thread::sleep_for(std::chrono::milliseconds(" << ms << "));\n";
                return;
            }

            case IROpcode::Await: {
                if (!ins.operands.empty())
                    s << "    " << d() << " = (" << ref(ins.operands[0]) << ").get();\n";
                return;
            }

            case IROpcode::Yield: {
                if (!ins.operands.empty()) s << "    co_yield " << ref(ins.operands[0]) << ";\n";
                return;
            }

            case IROpcode::Proc: {
                std::string v = ins.operands.empty() ? "\"\"" : ref(ins.operands[0]);
                s << "    " << d() << " = std::system((" << v << ").c_str());\n";
                return;
            }

            case IROpcode::Env: {
                s << "    " << d() << " = std::getenv(\"" << ins.extra
                  << "\") ? std::string(std::getenv(\"" << ins.extra << "\")) : std::string();\n";
                return;
            }

            case IROpcode::MakeClosure: {
                // extra = "<lifted fn>\n<fn type>\n<captures>";
                // operands = capture snapshot values. The closure
                // value is a std::function capturing the shared
                // environment by value — copies share the env.
                size_t nl1 = ins.extra.find('\n');
                size_t nl2 = nl1 == std::string::npos
                                 ? std::string::npos
                                 : ins.extra.find('\n', nl1 + 1);
                if (nl1 == std::string::npos) return;
                std::string lifted = ins.extra.substr(0, nl1);
                std::string fn_type = ins.extra.substr(
                    nl1 + 1, nl2 == std::string::npos
                                 ? std::string::npos
                                 : nl2 - nl1 - 1);
                std::string caps_enc = nl2 == std::string::npos
                                           ? "" : ins.extra.substr(nl2 + 1);
                auto caps = fntype::parse_captures(caps_enc);
                std::vector<std::string> ps;
                std::string r;
                fntype::split_fn_type(fn_type, ps, r);
                std::ostringstream expr;
                expr << xil_fn_cpp_type(fn_type)
                     << "([_xp_env = std::make_shared<std::tuple<";
                for (size_t i = 0; i < caps.size(); i++) {
                    if (i) expr << ", ";
                    expr << xil_cpp_type_from_string(caps[i].second);
                }
                expr << ">>(";
                for (size_t i = 0; i < ins.operands.size(); i++) {
                    if (i) expr << ", ";
                    expr << ref(ins.operands[i]);
                }
                expr << ")](";
                for (size_t i = 0; i < ps.size(); i++) {
                    if (i) expr << ", ";
                    // Borrowed closure parameters stay references
                    // through the wrapper lambda, or the lifted
                    // body would mutate the wrapper's copy.
                    if (ps[i].compare(0, 8, "mut_ref ") == 0)
                        expr << xil_cpp_type_from_string(ps[i].substr(8)) << "&";
                    else if (ps[i].compare(0, 4, "ref ") == 0)
                        expr << "const " << xil_cpp_type_from_string(ps[i].substr(4)) << "&";
                    else
                        expr << xil_cpp_type_from_string(ps[i]);
                    expr << " _xp_a" << i;
                }
                expr << ") -> " << xil_cpp_type_from_string(r) << " { ";
                if (r != "void") expr << "return ";
                expr << xil_cpp_name(lifted) << "(_xp_env";
                for (size_t i = 0; i < ps.size(); i++)
                    expr << ", _xp_a" << i;
                expr << "); })";
                if (dest_declared())
                    s << "    " << d() << " = " << expr.str() << ";\n";
                else
                    s << "    " << expr.str() << ";\n";
                return;
            }

            case IROpcode::CallClosure: {
                // operands = [callee, args...]; extra = fn type.
                // Same empty-closure guard/message as the AST path.
                if (ins.operands.empty()) return;
                std::vector<std::string> ps;
                std::string r;
                fntype::split_fn_type(ins.extra, ps, r);
                std::ostringstream expr;
                expr << "[&]{ auto&& _xp_f = (" << ref(ins.operands[0])
                     << "); if (!_xp_f) panic(\"called an empty closure "
                        "(it was never assigned a value)\"); ";
                if (r != "void") expr << "return ";
                expr << "_xp_f(";
                for (size_t i = 1; i < ins.operands.size(); i++) {
                    if (i > 1) expr << ", ";
                    bool borrowed = i - 1 < ps.size() &&
                        (ps[i - 1].compare(0, 4, "ref ") == 0 ||
                         ps[i - 1].compare(0, 8, "mut_ref ") == 0);
                    expr << ref_arg(ins.operands[i], borrowed);
                }
                expr << "); }()";
                if (r != "void" && dest_declared())
                    s << "    " << d() << " = " << expr.str() << ";\n";
                else
                    s << "    " << expr.str() << ";\n";
                return;
            }

            case IROpcode::Load: {
                if (ins.operands.empty()) return;
                if (dest_declared())
                    s << "    " << d() << " = *" << ref(ins.operands[0])
                      << ";\n";
                return;
            }

            case IROpcode::CapsuleEnter:
                s << "    xprt_capsule_enter();";
                if (!ins.extra.empty()) s << "  // capsule " << ins.extra;
                s << "\n";
                return;
            case IROpcode::CapsuleExit:
                s << "    xprt_capsule_exit();\n";
                return;
            case IROpcode::Nop:
            case IROpcode::Unreachable:
            default:
                return;
        }
    }
};

// Build the module-wide struct/global/function registries used by
// every function's type-inference pass.
StructRegistry build_struct_registry(const IRModule& mod) {
    StructRegistry reg;
    for (auto& td : mod.types) {
        if (td.is_abstract) continue; // nexus — no fields to register
        for (auto& f : td.fields) {
            reg.fields[td.name][f.name] = f;
            reg.order[td.name].push_back(f.name);
        }
    }
    return reg;
}

EnumRegistry build_enum_registry(const IRModule& mod) {
    EnumRegistry reg;
    for (auto& ed : mod.enums) {
        reg.decls[ed.name] = ed;
        for (size_t i = 0; i < ed.variants.size(); i++) {
            reg.variant_index[ed.name + "::" + ed.variants[i].name] = i;
        }
    }
    return reg;
}

GlobalRegistry build_global_registry(const IRModule& mod) {
    GlobalRegistry reg;
    for (auto& g : mod.globals) {
        reg.types[g.name] = {g.type, g.type_name};
        if (g.is_flux) reg.flux.insert(g.name);
    }
    return reg;
}

FunctionRegistry build_function_registry(const IRModule& mod) {
    FunctionRegistry reg;
    for (auto& fn : mod.functions) {
        reg.rets[fn.name] = {fn.ret_type, fn.ret_type_name};
        reg.is_signature_only[fn.name] = fn.is_signature_only;
        reg.is_extern[fn.name] = fn.is_extern;
        {
            std::vector<int> rp;
            for (auto& prm : fn.params) {
                if (prm.type_name.compare(0, 8, "mut_ref ") == 0) rp.push_back(2);
                else if (prm.type_name.compare(0, 4, "ref ") == 0) rp.push_back(1);
                else rp.push_back(0);
            }
            reg.ref_params[fn.name] = std::move(rp);
            std::vector<std::string> ptn;
            for (auto& prm : fn.params) ptn.push_back(prm.type_name);
            reg.param_type_names[fn.name] = std::move(ptn);
        }
        // Impl methods are named "Type::method" and carry the
        // implicit receiver as a leading `self` pointer parameter.
        if (fn.name.find("::") != std::string::npos &&
            !fn.params.empty() && fn.params[0].name == "self" &&
            fn.params[0].type == IRType::Ptr)
            reg.method_self.insert(fn.name);
        if (fn.is_extern) {
            std::vector<bool> str_params;
            for (auto& p : fn.params) str_params.push_back(p.type == IRType::String);
            reg.extern_str_params[fn.name] = std::move(str_params);
            std::vector<bool> closure_params;
            for (auto& p : fn.params)
                closure_params.push_back(
                    fntype::is_c_callback_type(p.type_name));
            reg.extern_closure_params[fn.name] = std::move(closure_params);
        }
    }
    return reg;
}

std::string emit_struct_decl(const IRTypeDecl& td) {
    std::ostringstream s;
    if (td.is_abstract) {
        // nexus: a compile-time contract — no C++ type (see the AST
        // backend's emit_nexus for the full rationale).
        return "// nexus " + td.name + " (compile-time contract; statically dispatched)\n\n";
    }
    s << "struct " << xil_cpp_name(td.name) << " {\n";
    for (auto& f : td.fields) {
        std::string ft = xil_cpp_type(f.type, f.type_name);
        if (ft.empty()) ft = "std::string"; // safest concrete default for an
                                             // unresolved struct field
        s << "    " << ft << " " << xil_cpp_name(f.name) << "{};\n";
    }
    // Structural equality/ordering, field by field in declaration
    // order — the same operators the AST backend's emit_forge emits
    // (see its comment): required by std::set/std::map over forge
    // elements/keys; compares field values only, never raw memory.
    {
        // Closure fields have no equality/ordering (sema rejects
        // comparing or keying on them); skip them here so the
        // generated operators still compile.
        std::vector<const IRParam*> cmp_fields;
        for (auto& f : td.fields)
            if (!fntype::contains_fn_type(f.type_name))
                cmp_fields.push_back(&f);
        std::string nm = xil_cpp_name(td.name);
        s << "    bool operator==(const " << nm << "& o) const {";
        if (cmp_fields.empty()) s << " return true; }\n";
        else {
            s << " return ";
            for (size_t i = 0; i < cmp_fields.size(); i++) {
                if (i) s << " && ";
                s << xil_cpp_name(cmp_fields[i]->name) << " == o."
                  << xil_cpp_name(cmp_fields[i]->name);
            }
            s << "; }\n";
        }
        s << "    bool operator!=(const " << nm << "& o) const { return !(*this == o); }\n";
        s << "    bool operator<(const " << nm << "& o) const {\n";
        for (auto* f : cmp_fields) {
            std::string fn = xil_cpp_name(f->name);
            s << "        if (!(" << fn << " == o." << fn << ")) return " << fn << " < o." << fn << ";\n";
        }
        s << "        return false;\n    }\n";
        s << "    bool operator>(const " << nm << "& o) const { return o < *this; }\n";
        s << "    bool operator<=(const " << nm << "& o) const { return !(o < *this); }\n";
        s << "    bool operator>=(const " << nm << "& o) const { return !(*this < o); }\n";
        s << "};\n";
        // Hash for Map/Set keys: field by field, mirroring
        // equality (closure fields skipped, as above). Mirrors
        // the AST backend's emit_forge.
        s << "inline uint64_t _xp_hash_value(const " << nm << "& v) {\n";
        s << "    uint64_t h = 0x243f6a8885a308d3ULL;\n";
        for (auto* f : cmp_fields) {
            std::string ft = xil_cpp_type(f->type, f->type_name);
            if (ft.empty()) ft = "std::string";
            s << "    h = _xp_hash_combine(h, _xp_hash<" << ft
              << ">{}(v." << xil_cpp_name(f->name) << "));\n";
        }
        s << "    return h;\n}\n\n";
        return s.str();
    }
}

// A single payload-carrying variant's storage type: 0 payload slots
// -> std::monostate (a real, distinct alternative so the variant's
// index alone identifies a no-payload variant, without needing a
// separate empty-tuple special case); 1 slot -> that type directly
// (no need to wrap a single value in a tuple); 2+ slots -> a real
// std::tuple. Every current book/spec example only uses 0 or 1
// payload slots per variant, but this doesn't special-case that away
// — a hypothetical `Pair(int, int)` variant still gets a correct,
// if currently un-destructurable-by-probe (see EnumMatch's own
// single-binding limitation), storage type.
std::string enum_variant_storage_type(const IREnumVariant& v) {
    if (v.payload.empty()) return "std::monostate";
    if (v.payload.size() == 1) {
        std::string t = xil_cpp_type(v.payload[0].type, v.payload[0].type_name);
        return t.empty() ? "std::string" : t;
    }
    std::ostringstream t;
    t << "std::tuple<";
    for (size_t i = 0; i < v.payload.size(); i++) {
        if (i) t << ", ";
        std::string pt = xil_cpp_type(v.payload[i].type, v.payload[i].type_name);
        t << (pt.empty() ? "std::string" : pt);
    }
    t << ">";
    return t.str();
}

// Emits a tagged-union struct for `enum Name { Variant1  Variant2
// (Type, Type)  ... }`: a `Tag` enum class for the discriminant, a
// std::variant over one alternative per declared variant (so
// zero-runtime-cost, type-safe payload storage — chosen over a
// string-encoded tag+fields struct specifically for performance:
// std::variant's storage is a plain tagged union with no heap
// allocation or parsing, matching how a Rust enum compiles), and one
// static factory function per variant for construction
// (`Status::make_Error("msg")`, called from Spawn's emission below).
std::string emit_enum_decl(const IREnumDecl& ed) {
    std::ostringstream s;
    std::string name = xil_cpp_name(ed.name);
    s << "struct " << name << " {\n";
    s << "    enum class XpTag {";
    for (size_t i = 0; i < ed.variants.size(); i++) {
        if (i) s << ", ";
        s << xil_cpp_name(ed.variants[i].name);
    }
    s << "};\n";
    s << "    XpTag xp_tag;\n";
    s << "    std::variant<";
    for (size_t i = 0; i < ed.variants.size(); i++) {
        if (i) s << ", ";
        s << enum_variant_storage_type(ed.variants[i]);
    }
    s << "> payload;\n";
    for (size_t i = 0; i < ed.variants.size(); i++) {
        auto& v = ed.variants[i];
        std::string vname = xil_cpp_name(v.name);
        s << "    static " << name << " make_" << vname << "(";
        for (size_t j = 0; j < v.payload.size(); j++) {
            if (j) s << ", ";
            std::string pt = xil_cpp_type(v.payload[j].type, v.payload[j].type_name);
            s << (pt.empty() ? "std::string" : pt) << " a" << j;
        }
        s << ") {\n";
        s << "        " << name << " r; r.xp_tag = XpTag::" << vname << ";\n";
        s << "        r.payload = " << name << "::payload_t(std::in_place_index<" << i << ">";
        if (v.payload.empty()) {
            s << ");\n";
        } else if (v.payload.size() == 1) {
            s << ", a0);\n";
        } else {
            s << ", std::make_tuple(";
            for (size_t j = 0; j < v.payload.size(); j++) {
                if (j) s << ", ";
                s << "a" << j;
            }
            s << "));\n";
        }
        s << "        return r;\n";
        s << "    }\n";
    }
    // A named alias for the payload's variant type, used above by
    // std::in_place_index construction (needed since the variant's
    // full template argument list would otherwise have to be
    // repeated verbatim at every construction site).
    s << "    using payload_t = decltype(payload);\n";
    // Structural equality/ordering — tag first, then the payload's
    // active value (std::variant compares values, tuples element by
    // element). Mirrors the AST backend's emit_enum exactly; required
    // by std::set/std::map over enum elements/keys.
    bool closure_payload = false;
    for (auto& v : ed.variants)
        for (auto& pl : v.payload)
            if (fntype::contains_fn_type(pl.type_name))
                closure_payload = true;
    if (closure_payload) {
        // Tag-only: closure payloads have no equality/ordering.
        s << "    bool operator==(const " << name << "& o) const { return xp_tag == o.xp_tag; }\n";
        s << "    bool operator!=(const " << name << "& o) const { return !(*this == o); }\n";
        s << "    bool operator<(const " << name << "& o) const { return xp_tag < o.xp_tag; }\n";
        s << "    bool operator>(const " << name << "& o) const { return o < *this; }\n";
        s << "    bool operator<=(const " << name << "& o) const { return !(o < *this); }\n";
        s << "    bool operator>=(const " << name << "& o) const { return !(*this < o); }\n";
    } else {
        s << "    bool operator==(const " << name << "& o) const { return xp_tag == o.xp_tag && payload == o.payload; }\n";
        s << "    bool operator!=(const " << name << "& o) const { return !(*this == o); }\n";
        s << "    bool operator<(const " << name << "& o) const {\n";
        s << "        if (xp_tag != o.xp_tag) return xp_tag < o.xp_tag;\n";
        s << "        return payload < o.payload;\n    }\n";
        s << "    bool operator>(const " << name << "& o) const { return o < *this; }\n";
        s << "    bool operator<=(const " << name << "& o) const { return !(o < *this); }\n";
        s << "    bool operator>=(const " << name << "& o) const { return !(*this < o); }\n";
    }
    s << "};\n";
    // Hash for Map/Set keys: tag + active payload, mirroring
    // equality (closure payload: tag only). Mirrors the AST
    // backend's emit_enum.
    s << "inline uint64_t _xp_hash_value(const " << name << "& v) {\n";
    s << "    uint64_t h = _xp_hash_mix((uint64_t)v.xp_tag + 0x9e3779b97f4a7c15ULL);\n";
    s << "    switch (v.payload.index()) {\n";
    for (size_t i = 0; i < ed.variants.size(); i++) {
        auto& v = ed.variants[i];
        bool has_fn = false;
        for (auto& pl : v.payload)
            if (fntype::contains_fn_type(pl.type_name)) has_fn = true;
        s << "        case " << i << ": ";
        if (v.payload.empty() || has_fn) {
            s << "break;\n";
        } else {
            s << "h = _xp_hash_combine(h, _xp_hash<"
              << enum_variant_storage_type(v)
              << ">{}(std::get<" << i << ">(v.payload))); break;\n";
        }
    }
    s << "        default: break;\n    }\n    return h;\n}\n\n";
    return s.str();
}

std::string emit_global_decl(const IRGlobal& g) {
    std::ostringstream s;
    std::string ct = xil_cpp_type(g.type, g.type_name);
    if (ct.empty()) ct = "std::string";
    std::string cname = xil_cpp_name(g.name);
    // Defend against a name collision with a C/C++ standard-library
    // macro (NAN, INFINITY/HUGE_VAL-style macros, EOF, errno, etc.).
    // These are textual substitutions the preprocessor performs
    // before the compiler ever sees the identifier, so even a
    // perfectly legal XPhage name — a stdlib constant spelled
    // `atom NAN: float = ...` was exactly this case — would
    // otherwise expand into nonsense (`double NAN = ...`
    // literally becomes `double 0.0 = ...` after macro substitution,
    // a hard syntax error). #undef-ing any same-named macro
    // immediately before the declaration is safe: it only affects
    // this translation unit, after all real system headers have
    // already been included above. Matches the AST transpiler's
    // identical, name-agnostic guard (see its emit() global-variable
    // loop) — this bug was found by testing `~link "math"` through
    // XIL directly, since the golden test suite doesn't exercise any
    // stdlib module.
    s << "#ifdef " << cname << "\n";
    s << "#undef " << cname << "\n";
    s << "#endif\n";
    if (g.is_flux) {
        s << "Flux<" << ct << "> " << cname;
        if (!g.init_value.empty()) {
            // Same raw-string init_value convention as below:
            // a str flux initialiser needs its quotes back
            // (`flux label: str = "start"` emitted Flux<...>(start)).
            if (ct == "std::string" && g.init_value.front() != '"')
                s << "(\"" << g.init_value << "\")";
            else
                s << "(" << g.init_value << ")";
        }
        s << ";\n";
        return s.str();
    }
    s << (g.is_const ? "const " : "") << ct << " " << cname;
    if (!g.init_value.empty()) {
        s << " = ";
        // A string-typed global's init_value is stored raw (without
        // quotes) in the IR dump path, but literal C++ initializers
        // need the quotes back for anything not already numeric/bool.
        if (ct == "std::string" && !g.init_value.empty() && g.init_value.front() != '"') {
            s << "\"" << g.init_value << "\"";
        } else {
            s << g.init_value;
        }
    } else if (ct == "std::string") {
        s << " = \"\"";
    } else {
        s << "{}";
    }
    s << ";\n";
    return s.str();
}

// Stdlib runtime implementations for the XIL backend, ported directly
// from the AST transpiler's equivalent (and already-tested) runtime
// blocks (see ASTTranspiler::emit(), the `if (imports_.count(...))`
// blocks for io/collections) rather than re-implemented
// from scratch, to avoid any behavioral drift between the two C++
// backends for the same stdlib call. Each block is gated on whether
// the corresponding `~link "..."` actually appears in mod.imports, so
// a program that doesn't use a given stdlib module doesn't pay for
// (or risk a redefinition/collision from) code it never calls.
//
// Prior to this fix, none of these were present in XIL's output at
// all: every stdlib pulse declaration (vec_push, str_split, sqrt,
// io_read, ...) is body-less in library/*.xh, gets lowered with
// is_signature_only=true, and XIL correctly emits no declaration for
// a signature-only function (see the is_signature_only handling
// elsewhere in this file) -- but with no implementation anywhere in
// the generated .cpp either, any program actually calling one of
// these compiled fine and then failed at the final C++ link step
// with an undefined-reference error. This was a real gap: the golden
// test suite doesn't exercise ~link "collections"/"math"/etc., so it
// went uncaught until checked directly against the stdlib surface.
std::string xil_stdlib_runtime(const xphage::ir::IRModule& mod) {
    std::unordered_set<std::string> imports(mod.imports.begin(), mod.imports.end());
    std::ostringstream out;
    // (io is XPhage source now; see the AST path's note.)
    // (collections is XPhage source now -- see the AST path's note;
    //  the string-handle runtime block that used to be emitted here
    //  is gone, exactly as for io.)
    return out.str();
}


// Small self-contained runtime prelude for the handful of stdlib-ish
// intrinsics XIL-generated code can call (fstring formatting, for-in
// iteration probing). Kept minimal and dependency-free rather than
// pulling in the full ASTTranspiler runtime surface, since the XIL
// backend is meant to be independently testable.
std::string xil_runtime_prelude() {
    return
        "// ── XIL runtime prelude ─────────────────────────────────\n"
        "template<typename T>\n"
        "class Flux {\n"
        "public:\n"
        "  T value;\n"
        "  std::vector<std::function<void(const T&)>> observers;\n"
        "  Flux() = default;\n"
        "  explicit Flux(T v) : value(std::move(v)) {}\n"
        "  Flux& operator=(T v) { value = std::move(v); notify(); return *this; }\n"
        "  operator const T&() const { return value; }\n"
        "  void subscribe(std::function<void(const T&)> cb) { observers.push_back(cb); }\n"
        "  void notify() { for(auto& cb: observers) cb(value); }\n"
        "  bool operator==(const T& o) const { return value == o; }\n"
        "  bool operator!=(const T& o) const { return value != o; }\n"
        "  friend bool operator==(const T& o,const Flux& f){return f.value==o;}\n"
        "  friend std::ostream& operator<<(std::ostream& os,const Flux& f){return os<<f.value;}\n"
        "};\n\n"
        "class EventBus {\n"
        "public:\n"
        "  using Handler = std::function<void(const std::unordered_map<std::string,std::string>&)>;\n"
        "  static EventBus& global() { static EventBus eb; return eb; }\n"
        "  void emit(const std::string& e, std::unordered_map<std::string,std::string> d={})\n"
        "    { auto it=handlers.find(e); if(it!=handlers.end()) for(auto& h:it->second) h(d); }\n"
        "  void on(const std::string& e, Handler h) { handlers[e].push_back(h); }\n"
        "private:\n"
        "  std::unordered_map<std::string,std::vector<Handler>> handlers;\n"
        "};\n\n"
        "template <typename T>\n"
        "std::string xp_to_string(const T& v) {\n"
        "    std::ostringstream oss; oss << v; return oss.str();\n"
        "}\n"
        "inline std::string xp_to_string(const std::string& v) { return v; }\n"
        "inline std::string xp_to_string(bool v) { return v ? \"true\" : \"false\"; }\n"
        "inline std::string xp_to_string(char32_t v) { return _xp_utf8(v); }\n"
        "inline std::string xp_to_string(int8_t v)  { return std::to_string((int)v); }\n"
        "inline std::string xp_to_string(uint8_t v) { return std::to_string((int)v); }\n"
        "inline std::string xp_fstring_format(const std::string& raw) {\n"
        "    // Minimal passthrough: full {expr} interpolation happens in\n"
        "    // the AST transpiler path today. XIL forwards the raw text\n"
        "    // rather than silently dropping it, so output is at least\n"
        "    // inspectable/debuggable end-to-end.\n"
        "    return raw;\n"
        "}\n"
        "template <typename It, typename End>\n"
        "inline bool xp_iter_has_next(const It& cur, const End& end) {\n"
        "    return !(cur == end);\n"
        "}\n"
        "inline bool xp_iter_has_next(long long cur, long long end) { return cur < end; }\n"
        "\n";
}

} // namespace

TranspilerResult transpile_ir(const xphage::ir::IRModule& mod,
                               const std::string& output_cpp,
                               const TranspilerConfig& cfg) {
    TranspilerResult res;
    try {
        std::ofstream out(output_cpp);
        if (!out.is_open()) { res.error = "Cannot write: " + output_cpp; return res; }

        std::ostringstream s;
        s << boilerplate_header();
        s << "// XIL Module: " << mod.name << "\n";
        s << "#include <iostream>\n#include <string>\n#include <vector>\n"
             "#include <set>\n#include <map>\n"
             "#include <unordered_map>\n#include <functional>\n#include <sstream>\n"
             "#include <thread>\n#include <chrono>\n#include <cstdlib>\n#include <future>\n"
             "#include <cmath>\n#include <memory>\n#include <mutex>\n#include <optional>\n"
             "#include <stdexcept>\n#include <type_traits>\n#include <variant>\n#include <tuple>\n\n";
        // panic: same always-available primitive as the AST path above.
        s << "[[noreturn]] static void panic(const std::string& msg) { std::cerr << \"panic: \" << msg << std::endl; std::exit(101); }\n\n";
        // Program-argument capture: the generated main() receives
        // argc/argv and hands them to the xprt runtime before any
        // user code runs (see XILFunctionEmitter::emit), so the os
        // module's os_argc/os_arg/os_args read the same values on
        // every backend.
        s << "extern \"C\" void xprt_args_init(int argc, char** argv);\n\n";
        s << R"XP_CAPSULE_GUARD(
// -- capsule guard (Lysogen Phase 2): see the transpiler preamble.
extern "C" void xprt_capsule_enter(void);
extern "C" void xprt_capsule_exit(void);
struct _xp_capsule_guard {
    _xp_capsule_guard() { xprt_capsule_enter(); }
    ~_xp_capsule_guard() { xprt_capsule_exit(); }
    _xp_capsule_guard(const _xp_capsule_guard&) = delete;
    _xp_capsule_guard& operator=(const _xp_capsule_guard&) = delete;
};
)XP_CAPSULE_GUARD";
        s << R"XP_TASK_BOX(
// -- task closure box: the C ABI of a `pulse() -> int` value crossing
// an extern "C" boundary (task_spawn / task_with_lock). The box is
// { int64 (*fn)(void* env), void* env }, refcounted like every
// closure box (xprt_env_alloc header); the env holds the
// std::function and its destructor runs when the last release
// frees it. The callee retains the box if it keeps it (spawn
// does, releasing after the task finishes). An empty closure
// becomes nullptr, which the xprt task primitives panic on by name.
#include <new>
extern "C" void* xprt_env_alloc(long long bytes);
extern "C" void* xprt_env_alloc_dtor(long long bytes, void (*dtor)(void*));
static long long _xp_task_trampoline(void* env) {
    return (*(std::function<long long()>*)env)();
}
static void _xp_task_env_dtor(void* env) {
    ((std::function<long long()>*)env)->~function();
}
static void* _xp_task_box(std::function<long long()> f) {
    if (!f) return nullptr;
    void* env = xprt_env_alloc_dtor(
        (long long)sizeof(std::function<long long()>), &_xp_task_env_dtor);
    new (env) std::function<long long()>(std::move(f));
    void** box = (void**)xprt_env_alloc(16);
    box[0] = (void*)&_xp_task_trampoline;
    box[1] = env;
    return box;
}
)XP_TASK_BOX";
        s << xp_containers_preamble() << "\n";
        s << "// -- beam shows a bool as true/false (language book), never 1/0.\n"
             "inline const char* _xp_show(bool b) { return b ? \"true\" : \"false\"; }\n"
             "template <class T> inline const T& _xp_show(const T& v) { return v; }\n\n"
             "\n"
             "// -- sized numeric helpers (see compiler/xphage_sema/include/numeric_types.hpp) --\n"
             "#include <cstdint>\n"
             "#include <cmath>\n"
             "#include <limits>\n"
             "#include <type_traits>\n"
             "// float -> integer: truncate toward zero, saturate at the type's range, NaN -> 0\n"
             "template <class T> inline T _xp_f2i(double v) {\n"
             "    if (v != v) return 0;\n"
             "    constexpr double lo = (double)std::numeric_limits<T>::min();\n"
             "    constexpr double hi = (double)std::numeric_limits<T>::max();\n"
             "    if (v <= lo) return std::numeric_limits<T>::min();\n"
             "    if (v >= hi) return std::numeric_limits<T>::max();\n"
             "    return static_cast<T>(v);\n"
             "}\n"
             "// integer division/remainder by zero panics on every backend (see AST prelude)\n"
             "template <class T> inline T _xp_idiv(T a, T b) {\n"
             "    if (b == 0) panic(\"division by zero\");\n"
             "    if constexpr (std::is_signed_v<T>)\n"
             "        if (a == std::numeric_limits<T>::min() && b == T(-1)) panic(\"division overflow\");\n"
             "    return static_cast<T>(a / b);\n"
             "}\n"
             "template <class T> inline T _xp_imod(T a, T b) {\n"
             "    if (b == 0) panic(\"division by zero\");\n"
             "    if constexpr (std::is_signed_v<T>)\n"
             "        if (a == std::numeric_limits<T>::min() && b == T(-1)) panic(\"division overflow\");\n"
             "    return static_cast<T>(a % b);\n"
             "}\n"
             "template <class A, class B> inline auto _xp_div(A a, B b) {\n"
             "    if constexpr (std::is_floating_point_v<A> || std::is_floating_point_v<B>) return a / b;\n"
             "    else return _xp_idiv<decltype(a / b)>(a, b);\n"
             "}\n"
             "template <class A, class B> inline auto _xp_mod(A a, B b) {\n"
             "    if constexpr (std::is_floating_point_v<A> || std::is_floating_point_v<B>) return std::fmod(a, b);\n"
             "    else return _xp_imod<decltype(a % b)>(a, b);\n"
             "}\n"
             "// shifts mask the count to the type's width; << goes through the unsigned type (no UB)\n"
             "template <class T> inline T _xp_shl(T a, long long n) {\n"
             "    using U = std::make_unsigned_t<T>;\n"
             "    return static_cast<T>(static_cast<U>(static_cast<U>(a) << (n & (long long)(sizeof(T) * 8 - 1))));\n"
             "}\n"
             "template <class T> inline T _xp_shr(T a, long long n) {\n"
             "    return static_cast<T>(a >> (n & (long long)(sizeof(T) * 8 - 1)));\n"
             "}\n"
             "// 8-bit integers are numbers, not characters, when shown\n"
             "inline int _xp_show(int8_t v)  { return v; }\n"
             "inline int _xp_show(uint8_t v) { return v; }\n"
             "\n"
             "// -- char (a Unicode scalar value) and the str primitives -------------------\n"
             "inline void _xp_utf8_append(std::string& s, uint32_t cp) {\n"
             "    if (cp < 0x80) s += (char)cp;\n"
             "    else if (cp < 0x800)   { s += (char)(0xC0 | (cp >> 6));  s += (char)(0x80 | (cp & 0x3F)); }\n"
             "    else if (cp < 0x10000) { s += (char)(0xE0 | (cp >> 12)); s += (char)(0x80 | ((cp >> 6) & 0x3F)); s += (char)(0x80 | (cp & 0x3F)); }\n"
             "    else { s += (char)(0xF0 | (cp >> 18)); s += (char)(0x80 | ((cp >> 12) & 0x3F)); s += (char)(0x80 | ((cp >> 6) & 0x3F)); s += (char)(0x80 | (cp & 0x3F)); }\n"
             "}\n"
             "inline std::string _xp_utf8(char32_t c) { std::string s; _xp_utf8_append(s, (uint32_t)c); return s; }\n"
             "inline std::string _xp_show(char32_t v) { return _xp_utf8(v); }\n"
             "// integer -> char: anything that is not a Unicode scalar value becomes U+FFFD\n"
             "inline char32_t _xp_to_char(uint64_t v) {\n"
             "    if (v > 0x10FFFF || (v >= 0xD800 && v <= 0xDFFF)) return 0xFFFD;\n"
             "    return (char32_t)v;\n"
             "}\n"
             "[[noreturn]] inline void _xp_str_oob(const char* what, long long i, size_t n) {\n"
             "    std::cerr << \"panic: str.\" << what << \": index \" << i << \" out of range (len \" << n << \")\" << std::endl;\n"
             "    std::exit(101);\n"
             "}\n"
             "// length in bytes of the UTF-8 sequence that starts with byte b (1 for an invalid lead byte)\n"
             "inline int _xp_utf8_len(unsigned char b) { return b < 0x80 ? 1 : (b >> 5) == 6 ? 2 : (b >> 4) == 14 ? 3 : (b >> 3) == 30 ? 4 : 1; }\n"
             "inline long long xp_str_len(const std::string& s) { return (long long)s.size(); }\n"
             "inline uint8_t xp_str_byte_at(const std::string& s, long long i) {\n"
             "    if (i < 0 || (size_t)i >= s.size()) _xp_str_oob(\"byte_at\", i, s.size());\n"
             "    return (uint8_t)s[(size_t)i];\n"
             "}\n"
             "inline long long xp_str_char_len_at(const std::string& s, long long i) {\n"
             "    if (i < 0 || (size_t)i >= s.size()) _xp_str_oob(\"char_len_at\", i, s.size());\n"
             "    int n = _xp_utf8_len((unsigned char)s[(size_t)i]);\n"
             "    return (size_t)i + n <= s.size() ? n : 1;\n"
             "}\n"
             "inline char32_t xp_str_char_at(const std::string& s, long long i) {\n"
             "    if (i < 0 || (size_t)i >= s.size()) _xp_str_oob(\"char_at\", i, s.size());\n"
             "    unsigned char b0 = (unsigned char)s[(size_t)i];\n"
             "    int n = _xp_utf8_len(b0);\n"
             "    if (n == 1) return b0 < 0x80 ? (char32_t)b0 : (char32_t)0xFFFD;\n"
             "    if ((size_t)i + n > s.size()) return 0xFFFD;\n"
             "    uint32_t cp = n == 2 ? (b0 & 0x1F) : n == 3 ? (b0 & 0x0F) : (b0 & 0x07);\n"
             "    for (int k = 1; k < n; k++) {\n"
             "        unsigned char c = (unsigned char)s[(size_t)i + k];\n"
             "        if ((c & 0xC0) != 0x80) return 0xFFFD;\n"
             "        cp = (cp << 6) | (c & 0x3F);\n"
             "    }\n"
             "    static const uint32_t kMin[5] = {0, 0, 0x80, 0x800, 0x10000};\n"
             "    if (cp < kMin[n] || cp > 0x10FFFF || (cp >= 0xD800 && cp <= 0xDFFF)) return 0xFFFD;\n"
             "    return (char32_t)cp;\n"
             "}\n"
             "inline std::string xp_str_slice(const std::string& s, long long a, long long b) {\n"
             "    if (a < 0 || b < a || (size_t)b > s.size()) _xp_str_oob(\"slice\", a < 0 || b < a ? a : b, s.size());\n"
             "    return s.substr((size_t)a, (size_t)(b - a));\n"
             "}\n"
             "\n"
             "\n"
             "\n";
        // Stdlib-module-specific includes, matching exactly what the
        // AST transpiler path includes for the same ~link (see its
        // own header-emission block near the top of this file) — see
        // xil_stdlib_runtime's own comment for why these two things
        // (headers here, implementations further below) need to
        // travel together.
        {
            std::unordered_set<std::string> imports(mod.imports.begin(), mod.imports.end());
            if (imports.count("io")) {
                s << "#include <filesystem>\n#include <fstream>\n#include <cstdio>\n";
            }
            // (<algorithm>/<vector> for generated Vec/Map/Set code are
            // unconditional in the XIL prelude; the collections-gated
            // copy that used to live here went with the string-handle
            // runtime block.)
            if (imports.count("io")) {
                s << "\n";
            }
        }
        // NOTE: deliberately NOT `#include "xphage/runtime.hpp"` here.
        // That header lives under the project's include/ directory,
        // and nothing in the driver passes an -I flag pointing at it
        // when invoking the system C++ compiler on generated output
        // (the same latent gap exists on the AST transpiler path —
        // it just never surfaces there because that emitter inlines
        // its own Flux<T>/EventBus definitions directly into the
        // generated .cpp instead of depending on an external header).
        // Do the same here so XIL output is self-contained and does
        // not depend on being compiled from a specific working
        // directory or with a specific -I search path.
        s << xil_runtime_prelude();
        s << xil_stdlib_runtime(mod);

        // Imports (informational — headers for stdlib modules are
        // already included above unconditionally since the XIL
        // runtime prelude is small and self-contained).
        for (auto& imp : mod.imports) s << "// import: " << imp << "\n";
        if (!mod.imports.empty()) s << "\n";

        // Struct/type declarations first, so functions below can
        // reference them — in DEPENDENCY order, not "all structs, then
        // all enums". A by-value field needs the COMPLETE definition of
        // its type: a forge with an enum-typed field emitted before the
        // enum produced "'Level' does not name a type" at the field and
        // a misleading "'struct WithLvl' has no member named 'lvl'"
        // cascade at every use. (A forward declaration cannot fix a
        // by-value member.) Emit each declaration once every declared
        // type it embeds by value has been emitted; stable — among the
        // declarations that are ready, original relative order is kept,
        // so output for programs that already worked is unchanged. A
        // by-value cycle (A embeds B embeds A) has no valid order and
        // no finite C++ layout either; the remainder is emitted in
        // original order and the C++ compiler reports it, as before.
        {
            auto bare_decl_name = [](std::string t) {
                for (;;) {
                    if (t.compare(0, 8, "mut_ref ") == 0)     t = t.substr(8);
                    else if (t.compare(0, 4, "ref ") == 0)    t = t.substr(4);
                    else if (t.compare(0, 4, "own ") == 0)    t = t.substr(4);
                    else break;
                }
                size_t lt = t.find('<');
                if (lt != std::string::npos) t = t.substr(0, lt);
                size_t cc = t.rfind("::");
                if (cc != std::string::npos) t = t.substr(cc + 2);
                return t;
            };
            struct TypeItem {
                std::string              name;
                std::vector<std::string> deps;
                std::string              text;
            };
            std::unordered_set<std::string> declared_names;
            for (auto& td : mod.types) declared_names.insert(td.name);
            for (auto& ed : mod.enums) declared_names.insert(ed.name);
            auto collect_deps = [&](const std::vector<IRParam>& ps,
                                    const std::string& self) {
                std::vector<std::string> deps;
                for (auto& p : ps) {
                    if (p.type_name.empty()) continue;
                    // Scan the whole type string: a declared type
                    // can be embedded anywhere — Vec<Foo>,
                    // pulse(Foo) -> Foo, (Foo, int) — and a by-value
                    // member needs its complete definition first.
                    for (auto& dn : declared_names) {
                        if (dn == self) continue;
                        size_t pos = 0;
                        while ((pos = p.type_name.find(dn, pos)) !=
                               std::string::npos) {
                            bool left_ok = pos == 0 ||
                                !(std::isalnum((unsigned char)
                                      p.type_name[pos - 1]) ||
                                  p.type_name[pos - 1] == '_');
                            size_t after = pos + dn.size();
                            bool right_ok = after >= p.type_name.size() ||
                                !(std::isalnum((unsigned char)
                                      p.type_name[after]) ||
                                  p.type_name[after] == '_');
                            if (left_ok && right_ok) {
                                deps.push_back(dn);
                                break;
                            }
                            pos += dn.size();
                        }
                    }
                }
                (void)bare_decl_name;
                return deps;
            };
            std::vector<TypeItem> items;
            for (auto& td : mod.types)
                items.push_back({td.name,
                                 td.is_abstract ? std::vector<std::string>{}
                                                : collect_deps(td.fields, td.name),
                                 emit_struct_decl(td)});
            for (auto& ed : mod.enums) {
                std::vector<IRParam> slots;
                for (auto& v : ed.variants)
                    slots.insert(slots.end(), v.payload.begin(), v.payload.end());
                items.push_back({ed.name, collect_deps(slots, ed.name),
                                 emit_enum_decl(ed)});
            }
            std::unordered_set<std::string> emitted_names;
            std::vector<bool> done(items.size(), false);
            size_t remaining = items.size();
            while (remaining > 0) {
                bool progress = false;
                for (size_t i = 0; i < items.size(); i++) {
                    if (done[i]) continue;
                    bool ready = true;
                    for (auto& d : items[i].deps)
                        if (!emitted_names.count(d)) { ready = false; break; }
                    if (!ready) continue;
                    s << items[i].text;
                    done[i] = true;
                    emitted_names.insert(items[i].name);
                    remaining--;
                    progress = true;
                }
                if (!progress) { // by-value cycle: original order, as before
                    for (size_t i = 0; i < items.size(); i++) {
                        if (done[i]) continue;
                        s << items[i].text;
                        done[i] = true;
                        remaining--;
                    }
                }
            }
        }

        // Forward-declare every non-signature-only function before
        // any bodies are emitted, so call order in the source doesn't
        // matter (mirrors the "declaration order independence"
        // golden-test guarantee the AST path already provides).
        for (auto& fn : mod.functions) {
            if (fn.is_signature_only) continue; // no declaration at all —
                                                  // implementation is runtime-injected
            if (fn.blocks.empty() && !fn.is_extern) continue; // nothing to forward-declare
            if (fn.name == "main") continue; // the real entry point never needs a
                                              // forward declaration, and forcing its
                                              // return type to int here too would just
                                              // duplicate the logic already in emit()
            if (fn.is_extern) {
                if (fn.ret_type == IRType::Func ||
                    fntype::contains_fn_type(fn.ret_type_name))
                    throw std::runtime_error(
                        "extern pulse '" + fn.name +
                        "' returns a closure, which has no C ABI");
                for (auto& prm : fn.params)
                    if ((prm.type == IRType::Func ||
                         fntype::contains_fn_type(prm.type_name)) &&
                        !fntype::is_c_callback_type(prm.type_name))
                        throw std::runtime_error(
                            "extern pulse '" + fn.name +
                            "' takes a closure parameter of type '" +
                            prm.type_name + "': only `pulse() -> int` "
                            "crosses an extern boundary (as a task box); "
                            "wrap other shapes in a plain pulse");
                // `str` has no defined C ABI (implementation-defined
                // std::string layout varies between standard library
                // vendors/versions) — the C-ABI-correct mapping is
                // `const char*`, matching how the AST transpiler's
                // emit_extern() already does this. Call sites append
                // .c_str() to string arguments and wrap a str-typed
                // return back into std::string (see the Call emission
                // fix below) so extern calls still feel like ordinary
                // XPhage string values everywhere else in the
                // program.
                std::string ret = fn.ret_type == IRType::String
                                 ? "const char*"
                                 : xil_cpp_type(fn.ret_type, fn.ret_type_name);
                if (ret.empty()) ret = "void";
                // `_xp_extern_<symbol>` + asm label, mirroring
                // emit_extern() on the AST path: the real name at
                // XPhage widths (labs/getenv/...) conflicts with
                // libc header declarations; the asm label keeps
                // the link against the exact external symbol.
                s << "extern \"" << fn.extern_abi << "\" " << ret << " "
                  << extern_cpp_name(fn.name) << "(";
                bool first = true;
                for (auto& p : fn.params) {
                    if (!first) s << ", ";
                    std::string pt = p.type == IRType::String
                                    ? "const char*"
                                    : fntype::is_c_callback_type(p.type_name)
                                        ? "void*"
                                        : xil_cpp_type(p.type, p.type_name);
                    if (pt.empty()) pt = "auto&&";
                    s << pt;
                    first = false;
                }
                s << ")" << extern_asm_label(fn.name) << ";\n";
                continue;
            }
            std::string ret = xil_cpp_type(fn.ret_type, fn.ret_type_name);
            if (ret.empty()) ret = "void";
            s << ret << " " << xil_cpp_name(fn.name) << "(";
            bool first = true;
            for (auto& p : fn.params) {
                if (!first) s << ", ";
                std::string pt = xil_cpp_type(p.type, p.type_name);
                if (pt.empty()) pt = "auto&&";
                s << pt << " " << xil_cpp_name(p.name);
                first = false;
            }
            s << ");\n";
        }
        s << "\n";

        // Globals (after struct decls, since a global's type may be
        // a struct type; before function bodies, since bodies may
        // reference globals).
        for (auto& g : mod.globals) s << emit_global_decl(g);
        if (!mod.globals.empty()) s << "\n";

        // Build shared registries once for the whole module.
        StructRegistry sreg   = build_struct_registry(mod);
        GlobalRegistry greg   = build_global_registry(mod);
        FunctionRegistry freg = build_function_registry(mod);
        EnumRegistry ereg     = build_enum_registry(mod);

        // Function bodies. Signature-only stdlib declarations are
        // skipped entirely (no declaration, no body) — their
        // implementation is supplied by the runtime/prelude, and
        // emitting even a declaration for them risks exactly the
        // abs()/<cstdlib> collision documented in the log.
        for (auto& fn : mod.functions) {
            if (fn.is_signature_only) continue;
            if (fn.is_extern) continue; // declared above; body lives externally
            if (fn.blocks.empty()) continue;
            XILFunctionEmitter fe(fn, sreg, greg, freg, ereg);
            s << fe.emit();
        }

        out << s.str();
        out.close();

        std::string code = s.str();
        res.lines_emitted = std::count(code.begin(), code.end(), '\n');
        res.success     = true;
        res.output_path = output_cpp;
        if (cfg.verbose)
            std::cout << "[transpile_ir] Emitted " << res.lines_emitted
                      << " lines -> " << output_cpp << "\n";
    } catch (const std::exception& e) {
        res.error = std::string("XIL transpiler exception: ") + e.what();
    }
    return res;
}

} // namespace xphage::codegen_transpiler
