#pragma once
// ============================================================
// Function (closure) types — Stage 4 of v0.1.1.
//
// Syntax choice: the existing `pulse` keyword is the function-type
// constructor, so no new keyword enters the language:
//
//     pulse(int) -> int          one parameter, returns int
//     pulse(int, str) -> bool    two parameters
//     pulse() -> int             no parameters
//     pulse(int)                 no arrow: returns void
//     pulse(int) -> pulse(int) -> int   (returns a closure)
//     Vec<pulse(int) -> int>     closures in containers
//
// A closure VALUE is written with the lambda syntax that already
// existed in the parser:  |x: int| x * 2   or   |x: int| -> int { ... }
// or, when the expected type is known from context, |x| x * 2.
//
// Type strings are flat text everywhere in this compiler
// ("Vec<Map<str, int>>", "(int, str)"), so a function type is the
// flat string "pulse(int, str) -> bool" and every pass that needs
// to take one apart uses the helpers here instead of re-deriving
// the split. The one real hazard: the `>` of `->` looks like a
// closing angle bracket to a naive depth counter, so
// "Map<pulse(int) -> int, str>" mis-splits unless `->` is skipped
// as a unit — split_top_level() below is the shared fix.
// ============================================================
#include <cctype>
#include <string>
#include <vector>
#include <utility>

namespace xphage::fntype {

inline std::string trim(const std::string& s) {
    size_t a = s.find_first_not_of(" \t");
    if (a == std::string::npos) return "";
    size_t b = s.find_last_not_of(" \t");
    return s.substr(a, b - a + 1);
}

// Strip leading ownership qualifiers (own/ref/mut_ref): they change
// how a value is passed, not what type it is.
inline std::string strip_qualifiers(std::string t) {
    t = trim(t);
    for (;;) {
        if (t.compare(0, 8, "mut_ref ") == 0)      t = trim(t.substr(8));
        else if (t.compare(0, 4, "own ") == 0)     t = trim(t.substr(4));
        else if (t.compare(0, 4, "ref ") == 0)     t = trim(t.substr(4));
        else break;
    }
    return t;
}

// Split on commas that sit at depth 0, where depth counts both
// <...> and (...) nesting and the `>` of an arrow `->` is NOT a
// closing bracket. Elements are trimmed; empty input -> no elements.
inline std::vector<std::string> split_top_level(const std::string& s) {
    std::vector<std::string> out;
    if (trim(s).empty()) return out;
    std::string cur;
    int angle = 0, paren = 0;
    for (size_t i = 0; i < s.size(); i++) {
        char c = s[i];
        if (c == '-' && i + 1 < s.size() && s[i + 1] == '>') {
            cur += "->";
            i++;
            continue;
        }
        if (c == '<') angle++;
        else if (c == '>') angle--;
        else if (c == '(') paren++;
        else if (c == ')') paren--;
        if (c == ',' && angle == 0 && paren == 0) {
            out.push_back(trim(cur));
            cur.clear();
        } else {
            cur += c;
        }
    }
    out.push_back(trim(cur));
    return out;
}

// Is this type string (qualifiers aside) a function type?
inline bool is_fn_type(const std::string& t) {
    std::string s = strip_qualifiers(t);
    return s.compare(0, 6, "pulse(") == 0;
}

// Does a function type appear anywhere inside this type string
// (Vec<pulse(int) -> int>, a tuple element, a forge field type...)?
inline bool contains_fn_type(const std::string& t) {
    size_t pos = 0;
    while ((pos = t.find("pulse(", pos)) != std::string::npos) {
        bool left_ok = pos == 0 ||
            !(std::isalnum((unsigned char)t[pos - 1]) || t[pos - 1] == '_');
        if (left_ok) return true;
        pos += 6;
    }
    return false;
}

// Take a function type apart: parameter types + return type
// ("void" when the arrow is omitted). Returns false when `t` is
// not a well-formed function type.
inline bool split_fn_type(const std::string& t,
                          std::vector<std::string>& params,
                          std::string& ret) {
    params.clear();
    ret = "void";
    std::string s = strip_qualifiers(t);
    if (s.compare(0, 6, "pulse(") != 0) return false;
    // Find the ')' matching the '(' after `pulse`.
    int depth = 0;
    size_t close = std::string::npos;
    for (size_t i = 5; i < s.size(); i++) {
        if (s[i] == '(') depth++;
        else if (s[i] == ')') {
            depth--;
            if (depth == 0) { close = i; break; }
        }
    }
    if (close == std::string::npos) return false;
    params = split_top_level(s.substr(6, close - 6));
    std::string rest = trim(s.substr(close + 1));
    if (rest.empty()) return true;               // pulse(int) -> void
    if (rest.compare(0, 2, "->") != 0) return false;
    ret = trim(rest.substr(2));
    if (ret.empty()) return false;
    return true;
}

// The one closure shape with a C ABI: `pulse() -> int`, passed to
// an `extern "C"` pulse as a pointer to a refcounted box
// { int64_t (*fn)(void* env); void* env; } (the task module's
// spawn/mutex primitives are built on it). Every other closure
// type in an extern signature is a hard backend error.
inline bool is_c_callback_type(const std::string& t) {
    std::vector<std::string> params;
    std::string ret;
    return split_fn_type(t, params, ret) && params.empty() && ret == "int";
}

// Canonical spelling: "pulse(int, str) -> bool".
inline std::string make_fn_type(const std::vector<std::string>& params,
                                const std::string& ret) {
    std::string out = "pulse(";
    for (size_t i = 0; i < params.size(); i++) {
        if (i) out += ", ";
        out += trim(params[i]);
    }
    out += ") -> ";
    out += ret.empty() ? "void" : trim(ret);
    return out;
}

// Canonicalise a type string if it is a function type (so
// "pulse( int )->int" and "pulse(int) -> int" compare equal);
// anything else is returned trimmed, qualifiers stripped only
// when the caller asks via strip_qualifiers first.
inline std::string canonical(const std::string& t) {
    std::vector<std::string> params;
    std::string ret;
    if (!split_fn_type(t, params, ret)) return trim(t);
    // Recurse so nested function types canonicalise too.
    for (auto& p : params) p = canonical(p);
    ret = canonical(ret);
    return make_fn_type(params, ret);
}

// The sema -> backend capture annotation on a LambdaExpr node:
// attrs["captures"] = "name:type;name:type" (semicolons, because
// types contain commas; each entry splits at its FIRST colon,
// because types contain "::"). Order is capture order.
inline std::vector<std::pair<std::string, std::string>>
parse_captures(const std::string& encoded) {
    std::vector<std::pair<std::string, std::string>> out;
    size_t start = 0;
    while (start < encoded.size()) {
        size_t semi = encoded.find(';', start);
        std::string entry = encoded.substr(
            start, semi == std::string::npos ? std::string::npos : semi - start);
        size_t colon = entry.find(':');
        if (colon != std::string::npos && colon > 0)
            out.push_back({entry.substr(0, colon), entry.substr(colon + 1)});
        if (semi == std::string::npos) break;
        start = semi + 1;
    }
    return out;
}

inline std::string encode_captures(
        const std::vector<std::pair<std::string, std::string>>& caps) {
    std::string out;
    for (size_t i = 0; i < caps.size(); i++) {
        if (i) out += ";";
        out += caps[i].first + ":" + caps[i].second;
    }
    return out;
}

} // namespace xphage::fntype
