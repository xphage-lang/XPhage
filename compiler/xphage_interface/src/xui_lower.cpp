// ============================================================
// xui_lower.cpp — see xui_lower.hpp. Port of the accepted
// subset of fusion-ui/tools/xui_compile.py (the oracle),
// plus the compiler-level flux dependency observer.
// ============================================================
#include "../include/xui_lower.hpp"

#include <algorithm>
#include <climits>
#include <functional>
#include <cctype>
#include <map>
#include <memory>
#include <set>
#include <utility>

namespace xphage::interface {
namespace {

struct XuiError {
    std::string msg;
    int line = 1, col = 1;
};
[[noreturn]] void fail(const std::string& msg, int line, int col) {
    throw XuiError{msg, line, col};
}

// ── lexer ────────────────────────────────────────────────────
struct Tok {
    std::string kind;  // ident | string | fstring | int | punct | eof
    std::string text;  // ident/string/fstring/punct payload
    long long num = 0; // int payload
    int line = 1, col = 1;
};

std::vector<Tok> lex_xui(const std::string& src) {
    std::vector<Tok> toks;
    size_t i = 0, n = src.size();
    int line = 1, col = 1;
    auto adv = [&](size_t k = 1) { i += k; col += (int)k; };
    while (i < n) {
        char c = src[i];
        if (c == ' ' || c == '\t' || c == '\r') { adv(); continue; }
        if (c == '\n') { i++; line++; col = 1; continue; }
        if (src.compare(i, 2, "//") == 0) {
            while (i < n && src[i] != '\n') adv();
            continue;
        }
        bool is_fstring = c == 'f' && i + 1 < n && src[i + 1] == '"';
        if (c == '"' || is_fstring) {
            int sl = line, sc = col;
            if (is_fstring) adv();
            adv(); // opening quote
            std::string out;
            while (true) {
                if (i >= n || src[i] == '\n')
                    fail("unterminated string literal", sl, sc);
                if (src[i] == '"') { adv(); break; }
                if (src[i] == '\\') {
                    char esc = i + 1 < n ? src[i + 1] : '\0';
                    if (esc == '"' || esc == '\\') out += esc;
                    else if (esc == 'n') out += '\n';
                    else if (esc == 't') out += '\t';
                    else fail(std::string("unknown escape \\") + esc +
                              " in string", line, col);
                    adv(2); continue;
                }
                out += src[i]; adv();
            }
            toks.push_back({is_fstring ? "fstring" : "string", out, 0, sl, sc});
            continue;
        }
        if (std::isdigit((unsigned char)c) ||
            (c == '-' && i + 1 < n && std::isdigit((unsigned char)src[i + 1]))) {
            size_t start = i; int sc = col;
            if (c == '-') adv();
            while (i < n && std::isdigit((unsigned char)src[i])) adv();
            if (i < n && src[i] == '.' && i + 1 < n &&
                std::isdigit((unsigned char)src[i + 1]))
                fail("only integer numbers are supported in this .xui "
                     "subset (engine geometry is integer)", line, sc);
            toks.push_back({"int", "", std::stoll(src.substr(start, i - start)),
                            line, sc});
            continue;
        }
        if (std::isalpha((unsigned char)c) || c == '_') {
            size_t start = i; int sc = col;
            while (i < n && (std::isalnum((unsigned char)src[i]) || src[i] == '_'))
                adv();
            toks.push_back({"ident", src.substr(start, i - start), 0, line, sc});
            continue;
        }
        if (std::string("{}(),:;.~=<>!+-*/%").find(c) != std::string::npos) {
            toks.push_back({"punct", std::string(1, c), 0, line, col});
            adv(); continue;
        }
        fail(std::string("unexpected character '") + c + "'", line, col);
    }
    toks.push_back({"eof", "", 0, line, col});
    return toks;
}

// ── AST ──────────────────────────────────────────────────────
struct Modifier {
    std::string name;
    std::vector<std::string> args; // rendered: ints, "#HEX", FUSION_*
    int line = 1;
};

struct Node {
    std::string kind;
    int line = 1;
    std::map<std::string, std::string> sargs; // text/label/placeholder/bind
    std::map<std::string, long long> iargs;   // action/size/weight/...
    std::vector<std::shared_ptr<Node>> children;
    std::vector<std::pair<std::string, std::shared_ptr<Node>>> slots; // Scaffold
    std::vector<Modifier> modifiers;
    std::string event;                        // emit/absorb name, if any
    std::vector<Tok> handler_body;            // inline absorb body tokens
    bool has_handler = false;
};
using NodePtr = std::shared_ptr<Node>;

struct Screen { std::string name; int line; NodePtr root; };
struct FluxDecl { std::string type; std::string literal; std::string init_text; };
struct Handler { std::string event; std::vector<Tok> body; int line; };

struct Program {
    std::vector<Screen> screens;
    std::vector<std::pair<std::string, FluxDecl>> flux; // declaration order
    std::vector<Handler> handlers;
};

std::string xp_str(const std::string& s) {
    std::string out = "\"";
    for (char ch : s) {
        if (ch == '"') out += "\\\"";
        else if (ch == '\\') out += "\\\\";
        else if (ch == '\n') out += "\\n";
        else if (ch == '\t') out += "\\t";
        else out += ch;
    }
    return out + "\"";
}
// f-string literal carrying a flux template verbatim.
std::string xp_fstr(const std::string& tmpl) {
    std::string out = "f\"";
    for (char ch : tmpl) {
        if (ch == '"') out += "\\\"";
        else if (ch == '\\') out += "\\\\";
        else out += ch;
    }
    return out + "\"";
}
std::string trim(const std::string& s) {
    size_t a = s.find_first_not_of(" \t");
    if (a == std::string::npos) return "";
    return s.substr(a, s.find_last_not_of(" \t") - a + 1);
}
// Flux names a template depends on: {name} occurrences.
std::vector<std::string> template_deps(const std::string& tmpl) {
    std::vector<std::string> deps;
    for (size_t i = 0; i < tmpl.size(); i++) {
        if (tmpl[i] != '{') continue;
        size_t j = tmpl.find('}', i);
        if (j == std::string::npos) break;
        std::string name = trim(tmpl.substr(i + 1, j - i - 1));
        if (!name.empty() &&
            std::find(deps.begin(), deps.end(), name) == deps.end())
            deps.push_back(name);
        i = j;
    }
    return deps;
}
bool is_hex_color(const std::string& s) {
    if (s.size() != 7 && s.size() != 9) return false;
    if (s[0] != '#') return false;
    for (size_t i = 1; i < s.size(); i++)
        if (!std::isxdigit((unsigned char)s[i])) return false;
    return true;
}
std::string upper(std::string s) {
    for (auto& c : s) c = (char)std::toupper((unsigned char)c);
    return s;
}

// ── values & modifiers ───────────────────────────────────────
struct Value {
    enum Kind { Str, FStr, Int, Bool, Ident, Weave } kind = Str;
    std::string text;
    long long num = 0;
    bool boolean = false;
    std::vector<Modifier> mods; // Weave
    Tok tok;
};

struct ModSpec { std::vector<std::string> kinds; const char* pulse; };
const std::map<std::string, ModSpec>& modifier_table() {
    static const std::map<std::string, ModSpec> t = {
        {"padding",       {{"int0", "int0?"}, "weave_padding"}},
        {"background",    {{"hex"}, "weave_background"}},
        {"color",         {{"hex"}, "weave_foreground"}},
        {"corner_radius", {{"int0"}, "weave_corner_radius"}},
        {"width",         {{"int0"}, "weave_width"}},
        {"height",        {{"int0"}, "weave_height"}},
        {"fill_width",    {{}, "weave_fill_width"}},
        {"fill_height",   {{}, "weave_fill_height"}},
        {"fill",          {{}, nullptr}},
        {"weight",        {{"int0"}, "weave_weight"}},
        {"gap",           {{"int0"}, "weave_gap"}},
        {"foreground",    {{"hex"}, "weave_foreground"}},
        {"font_scale",    {{"int1"}, "weave_font_scale"}},
        {"size",          {{"int0", "int0"}, "weave_size"}},
        {"align",         {{"align"}, "weave_align"}},
        {"justify",       {{"align"}, "weave_justify"}},
        {"font_size",     {{"int1"}, "weave_font_size"}},
        {"font_weight",   {{"int1"}, "weave_font_weight"}},
        {"letter_spacing",{{"int0"}, "weave_letter_spacing"}},
        {"type",          {{"type", "weightname?"}, "weave_typography"}},
        {"shadow",        {{"int0", "int0", "int0", "int0"}, "weave_shadow"}},
        {"elevation",     {{"int0"}, "weave_elevation"}},
        {"alpha",         {{"int0"}, "weave_alpha"}},
        {"rotate",        {{"int0"}, "weave_rotate"}},
        {"scale",         {{"int1"}, "weave_scale"}},
        {"translate",     {{"int0", "int0"}, "weave_translate"}},
        {"disabled",      {{"bool"}, "weave_disabled"}},
        {"theme",         {{"theme"}, "weave_theme_role"}},
        {"keyboard",      {{"kbtype"}, "weave_keyboard_type"}},
        {"multiline",     {{"bool"}, "weave_multiline"}},
        // Keyed identity (engine weave_key): state (scroll,
        // caret, field text, focus) survives keyed
        // reconciliation across rebuilds.
        {"key",           {{"str"}, "weave_key"}},
    };
    return t;
}
const std::set<std::string>& unsupported_modifiers() {
    static const std::set<std::string> s = {
        "clip", "scrollable_v",
        "scrollable_h", "clickable", "focusable", "border_width",
        "border_color", "min_width", "max_width", "min_height",
        "max_height", "aspect_ratio", "offset", "padding_h", "padding_v"};
    return s;
}

Modifier make_modifier(const std::string& name, const std::vector<Value>& values,
                       const Tok& tok) {
    if (unsupported_modifiers().count(name))
        fail("modifier ." + name + " is vision-book vocabulary but the "
             "engine has no such weave yet; not lowered", tok.line, tok.col);
    auto it = modifier_table().find(name);
    if (it == modifier_table().end()) {
        std::string supported;
        for (auto& kv : modifier_table())
            supported += (supported.empty() ? "." : ", .") + kv.first;
        fail("unknown modifier ." + name + " (supported: " + supported + ")",
             tok.line, tok.col);
    }
    const auto& kinds = it->second.kinds;
    size_t required = 0;
    for (auto& k : kinds) if (k.back() != '?') required++;
    if (values.size() < required || values.size() > kinds.size()) {
        std::string want = required == kinds.size()
            ? std::to_string(required)
            : std::to_string(required) + " or " + std::to_string(kinds.size());
        fail("modifier ." + name + " takes " + want + " argument(s), got " +
             std::to_string(values.size()), tok.line, tok.col);
    }
    static const std::map<std::string, std::string> align = {
        {"start", "FUSION_START"}, {"center", "FUSION_CENTER"},
        {"end", "FUSION_END"}, {"stretch", "FUSION_STRETCH"}};
    Modifier mod{name, {}, tok.line};
    for (size_t i = 0; i < values.size(); i++) {
        std::string kind = kinds[i];
        if (kind.back() == '?') kind.pop_back();
        const Value& v = values[i];
        if (kind == "int0" || kind == "int1") {
            long long minimum = kind == "int1" ? 1 : 0;
            if (v.kind != Value::Int)
                fail("modifier ." + name + " argument must be an integer",
                     tok.line, tok.col);
            if (v.num < minimum)
                fail("modifier ." + name + " argument must be >= " +
                     std::to_string(minimum) + ", got " + std::to_string(v.num),
                     tok.line, tok.col);
            mod.args.push_back(std::to_string(v.num));
        } else if (kind == "bool") {
            if (v.kind != Value::Bool)
                fail("modifier ." + name + " argument must be true or false",
                     tok.line, tok.col);
            mod.args.push_back(v.boolean ? "1" : "0");
        } else if (kind == "theme") {
            static const std::map<std::string, std::string> roles = {
                {"surface", "FUSION_THEME_SURFACE"},
                {"primary", "FUSION_THEME_PRIMARY"},
                {"background", "FUSION_THEME_BACKGROUND"},
                {"border", "FUSION_THEME_BORDER"},
                {"error", "FUSION_THEME_ERROR"},
                {"success", "FUSION_THEME_SUCCESS"}};
            auto r = v.kind == Value::Ident ? roles.find(v.text) : roles.end();
            if (r == roles.end())
                fail("modifier .theme argument must be one of surface, "
                     "primary, background, border, error, success",
                     tok.line, tok.col);
            mod.args.push_back(r->second);
        } else if (kind == "type") {
            static const std::map<std::string, std::string> sizes = {
                {"caption", "12"}, {"body", "14"}, {"subtitle", "16"},
                {"title", "20"}, {"headline", "28"}, {"display", "36"}};
            auto z = v.kind == Value::Ident ? sizes.find(v.text) : sizes.end();
            if (z == sizes.end())
                fail("modifier .type argument must be one of caption, "
                     "body, subtitle, title, headline, display",
                     tok.line, tok.col);
            mod.args.push_back(z->second);
        } else if (kind == "weightname") {
            static const std::map<std::string, std::string> weights = {
                {"regular", "400"}, {"medium", "500"},
                {"semibold", "600"}, {"bold", "700"}};
            auto w = v.kind == Value::Ident ? weights.find(v.text)
                                            : weights.end();
            if (w == weights.end())
                fail("modifier .type weight must be one of regular, "
                     "medium, semibold, bold", tok.line, tok.col);
            mod.args.push_back(w->second);
        } else if (kind == "kbtype") {
            static const std::map<std::string, std::string> kbs = {
                {"text", "FUSION_KB_TEXT"}, {"email", "FUSION_KB_EMAIL"},
                {"number", "FUSION_KB_NUMBER"},
                {"password", "FUSION_KB_PASSWORD"},
                {"phone", "FUSION_KB_PHONE"}, {"url", "FUSION_KB_URL"}};
            auto k = v.kind == Value::Ident ? kbs.find(v.text) : kbs.end();
            if (k == kbs.end())
                fail("modifier .keyboard argument must be one of text, "
                     "email, number, password, phone, url",
                     tok.line, tok.col);
            mod.args.push_back(k->second);
        } else if (kind == "str") {
            if (v.kind != Value::Str || v.text.empty())
                fail("modifier ." + name +
                     " argument must be a non-empty string like \"editor\"",
                     tok.line, tok.col);
            mod.args.push_back(xp_str(v.text));
        } else if (kind == "hex") {
            if (v.kind != Value::Str || !is_hex_color(v.text))
                fail("modifier ." + name + " argument must be a colour like "
                     "\"#6C63FF\"", tok.line, tok.col);
            mod.args.push_back(upper(v.text));
        } else { // align
            auto a = v.kind == Value::Ident ? align.find(v.text) : align.end();
            if (a == align.end())
                fail("modifier ." + name + " argument must be one of center, "
                     "end, start, stretch", tok.line, tok.col);
            mod.args.push_back(a->second);
        }
    }
    if (name == "padding" && mod.args.size() == 1)
        mod.args.push_back(mod.args[0]);
    if (name == "type" && mod.args.size() == 1)
        mod.args.push_back("400");
    return mod;
}

// ── parser ───────────────────────────────────────────────────
const std::set<std::string>& containers() {
    static const std::set<std::string> s = {"Orbit", "OrbitH", "Signal"};
    return s;
}
const std::set<std::string>& leaves() {
    // Canonical .xui vocabulary is XPhage-style (pulse/forge/
    // atom/shadow/beam/probe/flux family), not a Compose clone:
    // Tick=checkbox, Choice=radio, PulseBar=progress, Tag=chip,
    // Halo=avatar, Beacon=badge, Probe=search field.
    static const std::set<std::string> s = {"Vision", "Trigger", "Spacer",
        "Input", "TextField", "Toggle", "Slider", "Image", "Divider",
        "Tick", "Choice", "PulseBar", "Tag", "Halo", "Beacon", "Probe", "Glyph"};
    return s;
}
std::string event_block_kind(const std::string& name) {
    if (name == "Trigger") return "emit";
    if (name == "Input" || name == "TextField" || name == "Toggle" ||
        name == "Slider" || name == "Tick" || name == "Choice" ||
        name == "Tag" || name == "Probe") return "absorb";
    return "";
}

struct Parser {
    std::vector<Tok> toks;
    size_t pos = 0;
    std::map<std::string, std::vector<Modifier>> styles;
    // forge components: reusable .xui building blocks with props,
    // e.g. forge Card(title: str) { Signal { Vision(title) } }
    struct Component { std::vector<std::string> params; NodePtr root; };
    std::map<std::string, Component> components;
    std::set<std::string> component_params; // while parsing a forge body
    Program prog;
    std::map<std::string, size_t> flux_index;

    const Tok& peek(size_t ahead = 0) const {
        return toks[std::min(pos + ahead, toks.size() - 1)];
    }
    Tok next() { return toks[pos++]; }
    [[noreturn]] void err(const std::string& msg, const Tok& tok) {
        fail(msg, tok.line, tok.col);
    }
    std::string describe(const Tok& tok) {
        if (tok.kind == "eof") return "end of file";
        if (tok.kind == "string" || tok.kind == "fstring")
            return "string \"" + tok.text + "\"";
        if (tok.kind == "int") return std::to_string(tok.num);
        return "'" + tok.text + "'";
    }
    bool accept_punct(const std::string& ch) {
        if (peek().kind == "punct" && peek().text == ch) { pos++; return true; }
        return false;
    }
    Tok expect_punct(const std::string& ch, const std::string& context) {
        Tok tok = next();
        if (tok.kind != "punct" || tok.text != ch)
            err("expected '" + ch + "' " + context + ", found " + describe(tok),
                tok);
        return tok;
    }
    bool flux_known(const std::string& name) { return flux_index.count(name); }
    std::string flux_init(const std::string& name) {
        return prog.flux[flux_index[name]].second.init_text;
    }
    // Validate f-string flux references; return initial-value text.
    std::string resolve_template(const Tok& tok) {
        std::string out, tmpl = tok.text;
        for (size_t i = 0; i < tmpl.size();) {
            if (tmpl[i] == '{') {
                size_t j = tmpl.find('}', i);
                if (j != std::string::npos) {
                    std::string name = trim(tmpl.substr(i + 1, j - i - 1));
                    if (!flux_known(name))
                        err("f-string references unknown flux '" + name +
                            "' (declare it first: flux " + name + ": ... = ...)",
                            tok);
                    out += flux_init(name);
                    i = j + 1;
                    continue;
                }
            }
            out += tmpl[i++];
        }
        return out;
    }
    Value parse_value() {
        Tok tok = next();
        Value v; v.tok = tok;
        if (tok.kind == "fstring") {
            resolve_template(tok); // validates flux references
            v.kind = Value::FStr; v.text = tok.text; return v;
        }
        if (tok.kind == "string") { v.kind = Value::Str; v.text = tok.text; return v; }
        if (tok.kind == "int") { v.kind = Value::Int; v.num = tok.num; return v; }
        if (tok.kind == "ident") {
            if (tok.text == "true" || tok.text == "false") {
                v.kind = Value::Bool; v.boolean = tok.text == "true"; return v;
            }
            v.kind = Value::Ident; v.text = tok.text; return v;
        }
        err("expected a value (string, integer, true/false), found " +
            describe(tok), tok);
    }
    // '(' already consumed.
    void parse_args(const std::string& owner, std::vector<Value>& positional,
                    std::map<std::string, Value>& named) {
        if (accept_punct(")")) return;
        while (true) {
            Tok tok = peek();
            bool named_ahead = peek(1).kind == "punct" && peek(1).text == ":";
            if (tok.kind == "ident" && tok.text == "weave" && !named_ahead) {
                next();
                expect_punct("(", "after weave");
                expect_punct(")", "to close weave()");
                Value v; v.kind = Value::Weave; v.tok = tok;
                v.mods = parse_modifiers();
                positional.push_back(v);
            } else if (tok.kind == "ident" && styles.count(tok.text) &&
                       !named_ahead) {
                next();
                Value v; v.kind = Value::Weave; v.tok = tok;
                v.mods = styles[tok.text];
                positional.push_back(v);
            } else if (tok.kind == "ident" && named_ahead) {
                next(); next();
                if (named.count(tok.text))
                    err(owner + ": duplicate argument '" + tok.text + ":'", tok);
                named[tok.text] = parse_value();
            } else {
                positional.push_back(parse_value());
            }
            if (accept_punct(",")) {
                if (accept_punct(")")) break;
                continue;
            }
            expect_punct(")", "to close " + owner + "(...) arguments");
            break;
        }
    }
    std::vector<Modifier> parse_modifiers() {
        std::vector<Modifier> mods;
        while (peek().kind == "punct" && peek().text == ".") {
            next();
            Tok name_tok = next();
            if (name_tok.kind != "ident")
                err("expected a modifier name after '.'", name_tok);
            expect_punct("(", "after modifier ." + name_tok.text);
            std::vector<Value> positional;
            std::map<std::string, Value> named;
            parse_args("." + name_tok.text, positional, named);
            if (!named.empty())
                err("modifier ." + name_tok.text +
                    " takes positional arguments only", name_tok);
            mods.push_back(make_modifier(name_tok.text, positional, name_tok));
        }
        return mods;
    }
    static void take_weave(NodePtr node, const std::vector<Value>& positional) {
        for (auto& v : positional)
            if (v.kind == Value::Weave)
                node->modifiers.insert(node->modifiers.end(),
                                       v.mods.begin(), v.mods.end());
    }
    static std::vector<Value> plain(const std::vector<Value>& positional) {
        std::vector<Value> out;
        for (auto& v : positional) if (v.kind != Value::Weave) out.push_back(v);
        return out;
    }

    // ── leaf argument binding (mirrors the oracle) ───────────
    Value need(const std::string& owner, std::map<std::string, Value>& named,
               const std::string& key, const Tok& tok) {
        auto it = named.find(key);
        if (it == named.end())
            err(owner + " requires argument '" + key + ":'", tok);
        return it->second;
    }
    void no_extra(const std::string& owner,
                  const std::map<std::string, Value>& named,
                  const std::set<std::string>& allowed, const Tok& tok) {
        for (auto& kv : named)
            if (!allowed.count(kv.first)) {
                std::string sup;
                for (auto& a : allowed) sup += (sup.empty() ? "" : ", ") + a;
                err(owner + " has no argument '" + kv.first +
                    ":' (supported: " + sup + ")", tok);
            }
    }
    std::string as_str(const std::string& owner, const std::string& key,
                       const Value& v) {
        if (v.kind == Value::FStr) return resolve_template(v.tok);
        if (v.kind == Value::Ident) {
            if (component_params.count(v.text))
                return std::string("\x01") + v.text; // forge prop marker
            err(owner + " argument '" + key + "': '" + v.text +
                "' looks like a flux binding, which is not lowered yet; "
                "use a literal here", v.tok);
        }
        if (v.kind != Value::Str)
            err(owner + " argument '" + key + "' must be a string", v.tok);
        return v.text;
    }
    long long as_int(const std::string& owner, const std::string& key,
                     const Value& v, long long minimum = LLONG_MIN) {
        if (v.kind == Value::Ident)
            err(owner + " argument '" + key + "': '" + v.text +
                "' looks like a flux binding, which is not lowered yet; "
                "use a literal here", v.tok);
        if (v.kind != Value::Int)
            err(owner + " argument '" + key + "' must be an integer", v.tok);
        if (v.num < minimum)
            err(owner + " argument '" + key + "' must be >= " +
                std::to_string(minimum) + ", got " + std::to_string(v.num),
                v.tok);
        return v.num;
    }
    void bind_leaf(NodePtr node, const std::string& name,
                   const std::vector<Value>& positional,
                   std::map<std::string, Value>& named, const Tok& tok) {
        auto pos = plain(positional);
        auto action = [&]() {
            if (named.count("action"))
                node->iargs["action"] = as_int(name, "action", named["action"], 0);
        };
        if (name == "Vision") {
            no_extra(name, named, {"text"}, tok);
            if (pos.size() > 1 || (!pos.empty() && named.count("text")))
                err("Vision takes one text: Vision(\"...\")", tok);
            Value v = !pos.empty() ? pos[0] : need(name, named, "text", tok);
            node->sargs["text"] = as_str(name, "text", v);
            if (v.kind == Value::FStr) node->sargs["bind"] = v.text;
        } else if (name == "Trigger") {
            no_extra(name, named, {"label", "action"}, tok);
            if (pos.size() > 1 || (!pos.empty() && named.count("label")))
                err("Trigger takes one label: Trigger(\"Save\") "
                    "{ emit \"save\" }", tok);
            Value v = !pos.empty() ? pos[0] : need(name, named, "label", tok);
            node->sargs["label"] = as_str(name, "label", v);
            action();
        } else if (name == "Spacer") {
            no_extra(name, named, {"weight"}, tok);
            if (pos.size() > 1 || (!pos.empty() && named.count("weight")))
                err("Spacer takes Spacer(n) or Spacer(weight: n)", tok);
            if (named.count("weight"))
                node->iargs["weight"] = as_int(name, "weight", named["weight"], 0);
            else
                node->iargs["size"] = pos.empty() ? 0
                                                  : as_int(name, "size", pos[0], 0);
        } else if (name == "Input" || name == "TextField") {
            no_extra(name, named, {"placeholder", "action"}, tok);
            if (pos.size() > 1 || (!pos.empty() && named.count("placeholder")))
                err("Input takes one placeholder: Input(\"Search...\") "
                    "{ absorb \"on_change\" }", tok);
            Value v = !pos.empty() ? pos[0]
                                   : need(name, named, "placeholder", tok);
            node->sargs["placeholder"] = as_str(name, "placeholder", v);
            action();
        } else if (name == "Toggle") {
            no_extra(name, named, {"label", "on", "action"}, tok);
            node->sargs["label"] = ""; node->iargs["on"] = 0;
            std::vector<Value> rest = pos;
            if (!rest.empty() && (rest[0].kind == Value::Str ||
                                  rest[0].kind == Value::FStr)) {
                node->sargs["label"] = as_str(name, "label", rest[0]);
                rest.erase(rest.begin());
            } else if (named.count("label")) {
                node->sargs["label"] = as_str(name, "label", named["label"]);
            }
            if (!rest.empty()) {
                Value v = rest[0]; rest.erase(rest.begin());
                if (v.kind == Value::Ident)
                    err("Toggle(" + v.text + ") flux binding is vision-book "
                        "form but not lowered yet; write "
                        "Toggle(\"Label\", true) { absorb \"on_toggle\" }",
                        v.tok);
                if (v.kind != Value::Bool)
                    err("Toggle second argument is the initial state: "
                        "Toggle(\"Wi-Fi\", true)", v.tok);
                node->iargs["on"] = v.boolean ? 1 : 0;
            }
            if (!rest.empty())
                err("Toggle takes Toggle(\"Label\", true) plus an absorb block",
                    tok);
            if (named.count("on")) {
                Value v = named["on"];
                if (v.kind != Value::Bool)
                    err("Toggle argument 'on' must be true or false", v.tok);
                node->iargs["on"] = v.boolean ? 1 : 0;
            }
            action();
        } else if (name == "Slider") {
            no_extra(name, named, {"min", "max", "value", "action"}, tok);
            if (!pos.empty() && pos[0].kind == Value::Ident)
                err("Slider(" + pos[0].text + ", ...) flux binding is "
                    "vision-book form but not lowered yet; write "
                    "Slider(0, 100, 65) { absorb \"on_slide\" } "
                    "(min, max, value)", pos[0].tok);
            bool named_geom = named.count("min") || named.count("max") ||
                              named.count("value");
            if (!pos.empty() && named_geom)
                err("Slider: use either Slider(min, max, value) or named "
                    "min:/max:/value:, not both", tok);
            if (!pos.empty()) {
                if (pos.size() != 3)
                    err("Slider positional form is Slider(min, max, value), "
                        "e.g. Slider(0, 100, 65)", tok);
                const char* keys[3] = {"min", "max", "value"};
                for (int i = 0; i < 3; i++)
                    node->iargs[keys[i]] = as_int(name, keys[i], pos[i]);
            } else {
                for (const char* k : {"min", "max", "value"})
                    node->iargs[k] = as_int(name, k, need(name, named, k, tok));
            }
            if (node->iargs["max"] <= node->iargs["min"])
                err("Slider max (" + std::to_string(node->iargs["max"]) +
                    ") must be greater than min (" +
                    std::to_string(node->iargs["min"]) + ")", tok);
            if (node->iargs["value"] < node->iargs["min"] ||
                node->iargs["value"] > node->iargs["max"])
                err("Slider value (" + std::to_string(node->iargs["value"]) +
                    ") must lie between min and max", tok);
            action();
        } else if (name == "Image") {
            no_extra(name, named, {"seed", "width", "height"}, tok);
            if (!pos.empty() && pos[0].kind == Value::Str)
                err("Image(\"assets/logo.png\", ...) is the vision-book form, "
                    "but the engine cannot load image files yet; its Image "
                    "is procedural -- write Image(seed: 7)"
                    ".width(120).height(80) for now", pos[0].tok);
            if (pos.size() > 1 || (!pos.empty() && named.count("seed")))
                err("Image takes Image(seed: N) (or Image(N)) plus "
                    ".width()/.height() modifiers", tok);
            node->iargs["seed"] = !pos.empty() ? as_int(name, "seed", pos[0])
                : named.count("seed") ? as_int(name, "seed", named["seed"]) : 0;
            if (named.count("width"))
                node->iargs["width"] = as_int(name, "width", named["width"], 1);
            if (named.count("height"))
                node->iargs["height"] = as_int(name, "height", named["height"], 1);
        } else if (name == "Tick" || name == "Tag") {
            // Tick("Wi-Fi", true) checkbox / Tag("Bangla", true) chip.
            no_extra(name, named, {"label", "on", "action"}, tok);
            node->sargs["label"] = ""; node->iargs["on"] = 0;
            std::vector<Value> rest = pos;
            if (!rest.empty() && (rest[0].kind == Value::Str ||
                                  rest[0].kind == Value::FStr ||
                                  rest[0].kind == Value::Ident)) {
                node->sargs["label"] = as_str(name, "label", rest[0]);
                rest.erase(rest.begin());
            } else if (named.count("label")) {
                node->sargs["label"] = as_str(name, "label", named["label"]);
            }
            if (!rest.empty()) {
                if (rest[0].kind != Value::Bool)
                    err(name + " second argument is the initial state: " +
                        name + "(\"Label\", true)", rest[0].tok);
                node->iargs["on"] = rest[0].boolean ? 1 : 0;
                rest.erase(rest.begin());
            }
            if (!rest.empty())
                err(name + " takes " + name + "(\"Label\", true) plus an absorb block", tok);
            if (named.count("on")) {
                if (named["on"].kind != Value::Bool)
                    err(name + " argument 'on' must be true or false", named["on"].tok);
                node->iargs["on"] = named["on"].boolean ? 1 : 0;
            }
            action();
        } else if (name == "Choice") {
            // Choice("Dark", group: 1, on: true) -- one per group.
            no_extra(name, named, {"label", "group", "on", "action"}, tok);
            node->iargs["group"] = named.count("group")
                ? as_int(name, "group", named["group"], 0) : 0;
            node->iargs["on"] = 0;
            if (pos.size() > 1)
                err("Choice takes Choice(\"Label\", group: 1, on: true)", tok);
            Value v = !pos.empty() ? pos[0] : need(name, named, "label", tok);
            node->sargs["label"] = as_str(name, "label", v);
            if (named.count("on")) {
                if (named["on"].kind != Value::Bool)
                    err("Choice argument 'on' must be true or false", named["on"].tok);
                node->iargs["on"] = named["on"].boolean ? 1 : 0;
            }
            action();
        } else if (name == "PulseBar") {
            // PulseBar(0, 100, 65) / PulseBar(value: 65) / PulseBar()
            // indeterminate. Ring form: .size(48, 48).
            no_extra(name, named, {"min", "max", "value"}, tok);
            node->iargs["min"] = 0; node->iargs["max"] = 100;
            node->iargs["value"] = -1;
            if (pos.size() == 3) {
                node->iargs["min"] = as_int(name, "min", pos[0]);
                node->iargs["max"] = as_int(name, "max", pos[1]);
                node->iargs["value"] = as_int(name, "value", pos[2]);
            } else if (!pos.empty()) {
                err("PulseBar takes PulseBar(min, max, value), "
                    "PulseBar(value: 65) or PulseBar() indeterminate", tok);
            }
            if (named.count("min")) node->iargs["min"] = as_int(name, "min", named["min"]);
            if (named.count("max")) node->iargs["max"] = as_int(name, "max", named["max"]);
            if (named.count("value")) node->iargs["value"] = as_int(name, "value", named["value"]);
            if (node->iargs["max"] <= node->iargs["min"])
                err("PulseBar max must be greater than min", tok);
        } else if (name == "Halo") {
            no_extra(name, named, {"initials", "size"}, tok);
            if (pos.size() > 1)
                err("Halo takes Halo(\"NH\", size: 48)", tok);
            Value v = !pos.empty() ? pos[0] : need(name, named, "initials", tok);
            node->sargs["label"] = as_str(name, "initials", v);
            node->iargs["size"] = named.count("size")
                ? as_int(name, "size", named["size"], 24) : 48;
        } else if (name == "Beacon") {
            no_extra(name, named, {"text"}, tok);
            if (pos.size() > 1)
                err("Beacon takes Beacon(\"3\")", tok);
            Value v = !pos.empty() ? pos[0] : need(name, named, "text", tok);
            node->sargs["label"] = as_str(name, "text", v);
        } else if (name == "Probe") {
            // Probe("Search...") -- search field with clear zone.
            no_extra(name, named, {"placeholder", "action"}, tok);
            if (pos.size() > 1)
                err("Probe takes one placeholder: Probe(\"Search...\") "
                    "{ absorb \"on_search\" }", tok);
            Value v = !pos.empty() ? pos[0]
                                   : need(name, named, "placeholder", tok);
            node->sargs["placeholder"] = as_str(name, "placeholder", v);
            action();
        } else if (name == "Glyph") {
            // Glyph("search", size: 24) -- vector icon, no icon font.
            no_extra(name, named, {"name", "size"}, tok);
            if (pos.size() > 1)
                err("Glyph takes Glyph(\"search\", size: 24)", tok);
            Value v = !pos.empty() ? pos[0] : need(name, named, "name", tok);
            node->sargs["label"] = as_str(name, "name", v);
            node->iargs["size"] = named.count("size")
                ? as_int(name, "size", named["size"], 16) : 24;
        } else if (name == "Divider") {
            no_extra(name, named, {}, tok);
            if (!pos.empty())
                err("Divider() takes no arguments (style it with weave "
                    "modifiers)", tok);
        }
    }

    // ── nodes ────────────────────────────────────────────────
    std::vector<NodePtr> parse_children(const std::string& owner,
                                        const Tok& owner_tok) {
        std::vector<NodePtr> children;
        while (true) {
            while (accept_punct(";") || accept_punct(",")) {}
            Tok tok = peek();
            if (tok.kind == "punct" && tok.text == "}") { next(); return children; }
            if (tok.kind == "eof")
                err("unterminated " + owner + " { ... } block opened on line " +
                    std::to_string(owner_tok.line), tok);
            children.push_back(parse_node());
        }
    }
    std::vector<Tok> parse_handler_body(const Tok& ev_tok) {
        expect_punct("{", "to open absorb body");
        std::vector<Tok> body;
        int depth = 1;
        while (depth) {
            Tok t = next();
            if (t.kind == "eof") err("unterminated absorb body", ev_tok);
            if (t.kind == "punct" && t.text == "{") depth++;
            else if (t.kind == "punct" && t.text == "}") {
                if (--depth == 0) break;
            }
            body.push_back(t);
        }
        return body;
    }
    void parse_event_block(NodePtr node, const std::string& name,
                           const Tok& tok) {
        std::string want = event_block_kind(name);
        if (want.empty())
            err(name + " does not take a { ... } block", peek());
        expect_punct("{", "to open " + name + " event block");
        Tok kw = next();
        if (kw.kind != "ident" || kw.text != want)
            err(name + " block must be { " + want + " \"event_name\" }, found " +
                describe(kw), kw);
        Tok ev = next();
        if (ev.kind != "string")
            err(want + " needs an event name string, found " + describe(ev), ev);
        if (node->iargs.count("action"))
            err(name + " has both action: and a " + want + " block; use one",
                tok);
        node->event = ev.text;
        if (want == "absorb" && peek().kind == "punct" && peek().text == "{") {
            node->handler_body = parse_handler_body(ev);
            node->has_handler = true;
        }
        while (accept_punct(";")) {}
        expect_punct("}", "to close " + name + " event block");
    }
    NodePtr clone_node(NodePtr src,
                       const std::map<std::string, std::string>& subst) {
        auto out = std::make_shared<Node>(*src);
        for (auto& kv : out->sargs) {
            if (!kv.second.empty() && kv.second[0] == '\x01') {
                auto it = subst.find(kv.second.substr(1));
                if (it != subst.end()) kv.second = it->second;
            }
        }
        out->children.clear();
        for (auto& c : src->children)
            out->children.push_back(clone_node(c, subst));
        out->slots.clear();
        for (auto& sl : src->slots)
            out->slots.push_back({sl.first, clone_node(sl.second, subst)});
        return out;
    }
    NodePtr parse_node() {
        Tok tok = next();
        if (tok.kind != "ident")
            err("expected a component name (Orbit, Vision, ...), found " +
                describe(tok), tok);
        std::string name = tok.text;
        if (name == "Canvas" || name == "Layer")
            err(name + " is vision-book vocabulary but " +
                std::string(name == "Canvas"
                    ? "free-form absolute layout is not in the engine yet"
                    : "z-stack/overlay layout is not in the engine yet") +
                "; not lowered", tok);
        auto node = std::make_shared<Node>();
        node->kind = name; node->line = tok.line;
        if (name == "probe") {
            // Conditional rendering, XPhage-style:
            //   probe show_details { Vision("...") }
            //   probe ready { Vision("Go") } diverge { Vision("Wait") }
            // Evaluated at build time from flux; bound Vision
            // templates inside still re-render via the observer.
            Tok cond = next();
            if (cond.kind != "ident" || !flux_known(cond.text))
                err("probe needs a flux condition: probe show_details { ... } "
                    "(declare it first: flux show_details: bool = true)", cond);
            node->kind = "ProbeIf";
            node->sargs["cond"] = cond.text;
            node->iargs["cond_int"] =
                prog.flux[flux_index[cond.text]].second.type == "int" ? 1 : 0;
            expect_punct("{", "to open probe block");
            node->children = parse_children("probe", tok);
            if (peek().kind == "ident" && peek().text == "diverge") {
                next();
                expect_punct("{", "to open diverge block");
                for (auto& c : parse_children("diverge", tok))
                    node->slots.push_back({"diverge", c});
            }
            return node;
        }
        if (name == "repeat") {
            // List rendering (build-time unroll):
            //   repeat(3) { Vision("Row") }
            expect_punct("(", "after repeat");
            Tok count = next();
            if (count.kind != "int" || count.num < 0 || count.num > 1000)
                err("repeat takes a count 0..1000: repeat(3) { ... }", count);
            expect_punct(")", "to close repeat(...)");
            node->kind = "Repeat";
            node->iargs["count"] = count.num;
            expect_punct("{", "to open repeat block");
            node->children = parse_children("repeat", tok);
            return node;
        }
        if (components.count(name)) {
            // forge component use: Card("Title") -- props are
            // positional literals substituted into the body.
            expect_punct("(", "after " + name);
            std::vector<Value> positional;
            std::map<std::string, Value> named;
            parse_args(name, positional, named);
            auto pos = plain(positional);
            auto& comp = components[name];
            if (!named.empty() || pos.size() != comp.params.size())
                err(name + " takes " + std::to_string(comp.params.size()) +
                    " positional prop(s)", tok);
            std::map<std::string, std::string> subst;
            for (size_t i = 0; i < comp.params.size(); i++) {
                if (pos[i].kind == Value::Str) subst[comp.params[i]] = pos[i].text;
                else if (pos[i].kind == Value::Int)
                    subst[comp.params[i]] = std::to_string(pos[i].num);
                else if (pos[i].kind == Value::Bool)
                    subst[comp.params[i]] = pos[i].boolean ? "true" : "false";
                else
                    err(name + " props must be literals", pos[i].tok);
            }
            NodePtr cloned = clone_node(comp.root, subst);
            auto mods = parse_modifiers();
            cloned->modifiers.insert(cloned->modifiers.end(),
                                     mods.begin(), mods.end());
            return cloned;
        }
        static const std::set<std::string> pro_containers = {
            "BeamBar", "NavOrbit", "Stream", "Veil", "Rise", "Fan",
            "Split"};
        if (pro_containers.count(name)) {
            // BeamBar("Title") { actions } app bar; NavOrbit { Trigger.. }
            // tabs/bottom nav; Stream(row_h: 56) { Vision rows } lazy
            // list; Veil("Title") { ... } dialog; Rise { ... } bottom
            // sheet; Fan { Trigger.. } menu.
            if (accept_punct("(")) {
                std::vector<Value> positional;
                std::map<std::string, Value> named;
                parse_args(name, positional, named);
                take_weave(node, positional);
                auto pos = plain(positional);
                if (name == "BeamBar" || name == "Veil") {
                    no_extra(name, named, {"title"}, tok);
                    if (pos.size() > 1)
                        err(name + " takes one title: " + name + "(\"Title\") { ... }", tok);
                    node->sargs["title"] = !pos.empty()
                        ? as_str(name, "title", pos[0])
                        : named.count("title")
                            ? as_str(name, "title", named["title"]) : "";
                } else if (name == "Stream") {
                    no_extra(name, named, {"row_h", "action"}, tok);
                    if (!pos.empty())
                        err("Stream arguments are named: Stream(row_h: 56) { Vision(\"Row\") }", tok);
                    node->iargs["row_h"] = named.count("row_h")
                        ? as_int(name, "row_h", named["row_h"], 24) : 56;
                    if (named.count("action"))
                        node->iargs["action"] = as_int(name, "action", named["action"], 0);
                } else if (name == "Split") {
                    // Split(ratio: 650, min_first: 120,
                    // min_second: 56) { pane pane } -- resizable
                    // two-pane divider (engine fusion_split);
                    // horizontal: true for side-by-side panes.
                    no_extra(name, named,
                             {"ratio", "min_first", "min_second",
                              "horizontal"}, tok);
                    if (!pos.empty())
                        err("Split arguments are named: Split(ratio: 650, min_first: 120, min_second: 56) { pane pane }", tok);
                    node->iargs["ratio"] = named.count("ratio")
                        ? as_int(name, "ratio", named["ratio"], 50)
                        : 500;
                    if (node->iargs["ratio"] > 950)
                        err("Split argument 'ratio:' must be <= 950 (per-mille)", tok);
                    node->iargs["min_first"] = named.count("min_first")
                        ? as_int(name, "min_first", named["min_first"], 0)
                        : 0;
                    node->iargs["min_second"] = named.count("min_second")
                        ? as_int(name, "min_second", named["min_second"], 0)
                        : 0;
                    node->iargs["horizontal"] = 0;
                    if (named.count("horizontal")) {
                        if (named["horizontal"].kind != Value::Bool)
                            err("Split argument 'horizontal:' must be true or false", tok);
                        node->iargs["horizontal"] =
                            named["horizontal"].boolean ? 1 : 0;
                    }
                } else if (!named.empty() || !pos.empty()) {
                    err(name + " takes at most one weave() chain; put children in " + name + " { ... }", tok);
                }
            }
            if (name == "Stream" && !node->iargs.count("row_h"))
                node->iargs["row_h"] = 56;
            if (name == "Split" && !node->iargs.count("ratio")) {
                node->iargs["ratio"] = 500;
                node->iargs["min_first"] = 0;
                node->iargs["min_second"] = 0;
                node->iargs["horizontal"] = 0;
            }
            // BeamBar/Veil/Rise children are optional: a bare
            // BeamBar("Title") is a complete app bar.
            bool optional_children = name == "BeamBar" ||
                name == "Veil" || name == "Rise";
            if (!optional_children || peek().text == "{") {
                expect_punct("{", "to open " + name + " children");
                node->children = parse_children(name, tok);
            }
            if (name == "Split" && node->children.size() != 2)
                err("Split takes exactly two panes: Split { first second }", tok);
            auto mods = parse_modifiers();
            node->modifiers.insert(node->modifiers.end(), mods.begin(), mods.end());
            return node;
        }
        if (containers().count(name) || name == "Mesh") {
            if (accept_punct("(")) {
                std::vector<Value> positional;
                std::map<std::string, Value> named;
                parse_args(name, positional, named);
                take_weave(node, positional);
                if (name == "Mesh") {
                    if (!plain(positional).empty())
                        err("Mesh arguments are named: Mesh(cols: 2, gap: 12)",
                            tok);
                    no_extra(name, named, {"cols", "gap"}, tok);
                    node->iargs["cols"] =
                        as_int(name, "cols", need(name, named, "cols", tok), 1);
                    node->iargs["gap"] = named.count("gap")
                        ? as_int(name, "gap", named["gap"], 0) : 0;
                } else if (!named.empty() || !plain(positional).empty()) {
                    err(name + " takes at most one weave() chain or style "
                        "name; put children in " + name + " { ... }", tok);
                }
            } else if (name == "Mesh") {
                err("Mesh needs its column count: Mesh(cols: 2, gap: 12) "
                    "{ ... }", tok);
            }
            expect_punct("{", "to open " + name + " children");
            node->children = parse_children(name, tok);
            auto mods = parse_modifiers();
            node->modifiers.insert(node->modifiers.end(), mods.begin(), mods.end());
            return node;
        }
        if (name == "Scaffold") {
            if (accept_punct("(")) {
                std::vector<Value> positional;
                std::map<std::string, Value> named;
                parse_args(name, positional, named);
                take_weave(node, positional);
                if (!named.empty() || !plain(positional).empty())
                    err("Scaffold takes at most one weave() chain", tok);
            }
            expect_punct("{", "to open Scaffold slots");
            static const std::set<std::string> slot_names = {
                "top_bar", "content", "bottom_bar", "fab"};
            std::set<std::string> seen;
            while (true) {
                while (accept_punct(";") || accept_punct(",")) {}
                Tok slot_tok = peek();
                if (slot_tok.kind == "punct" && slot_tok.text == "}") {
                    next(); break;
                }
                if (slot_tok.kind == "eof")
                    err("unterminated Scaffold { ... } block", slot_tok);
                if (slot_tok.kind != "ident")
                    err("Scaffold children are slots: top_bar: ... "
                        "content: ... bottom_bar: ... fab: ...", slot_tok);
                next();
                if (!slot_names.count(slot_tok.text))
                    err("unknown Scaffold slot '" + slot_tok.text +
                        "' (supported: bottom_bar, content, fab, top_bar)",
                        slot_tok);
                if (seen.count(slot_tok.text))
                    err("duplicate Scaffold slot '" + slot_tok.text + "'",
                        slot_tok);
                seen.insert(slot_tok.text);
                expect_punct(":", "after Scaffold slot '" + slot_tok.text + "'");
                node->slots.push_back({slot_tok.text, parse_node()});
            }
            if (node->slots.empty())
                err("Scaffold needs at least one slot", tok);
            auto mods = parse_modifiers();
            node->modifiers.insert(node->modifiers.end(), mods.begin(), mods.end());
            return node;
        }
        if (leaves().count(name)) {
            expect_punct("(", "after " + name);
            std::vector<Value> positional;
            std::map<std::string, Value> named;
            parse_args(name, positional, named);
            node->kind = name == "TextField" ? "Input" : name;
            bind_leaf(node, name, positional, named, tok);
            take_weave(node, positional);
            auto mods = parse_modifiers();
            node->modifiers.insert(node->modifiers.end(), mods.begin(), mods.end());
            if (peek().kind == "punct" && peek().text == "{") {
                parse_event_block(node, name, tok);
                auto more = parse_modifiers();
                node->modifiers.insert(node->modifiers.end(),
                                       more.begin(), more.end());
            }
            return node;
        }
        err("unknown component '" + name + "' (supported: Beacon, BeamBar, "
            "Choice, Divider, Fan, Halo, Image, Input, Mesh, NavOrbit, "
            "Orbit, OrbitH, Probe, PulseBar, Rise, Scaffold, Signal, "
            "Slider, Spacer, Split, Stream, Tag, TextField, Tick, Toggle, "
            "Trigger, Veil, Vision; plus probe/repeat and forge components)", tok);
    }

    // ── top level ────────────────────────────────────────────
    Program parse_file() {
        std::set<std::string> seen_screens;
        while (true) {
            while (accept_punct(";")) {}
            Tok tok = peek();
            if (tok.kind == "eof") break;
            if (tok.kind == "punct" && tok.text == "~") {
                next();
                Tok kw = next();
                if (kw.kind != "ident" || kw.text != "link")
                    err("expected ~link \"fusion-ui\"", kw);
                Tok target = next();
                if (target.kind != "string")
                    err("~link needs a string, e.g. ~link \"fusion-ui\"", target);
                continue; // engine files come from the build command
            }
            if (tok.kind == "ident" && tok.text == "flux") {
                next();
                Tok name_tok = next();
                if (name_tok.kind != "ident")
                    err("expected a name after 'flux'", name_tok);
                if (flux_known(name_tok.text))
                    err("duplicate flux '" + name_tok.text + "'", name_tok);
                std::string flux_type;
                if (accept_punct(":")) {
                    Tok type_tok = next();
                    if (type_tok.kind != "ident")
                        err("expected a type after 'flux name:'", type_tok);
                    flux_type = type_tok.text;
                }
                expect_punct("=", "in flux declaration "
                                  "(flux name: type = literal)");
                Value v = parse_value();
                FluxDecl decl;
                if (v.kind == Value::Str) {
                    decl.literal = xp_str(v.text); decl.init_text = v.text;
                    if (flux_type.empty()) flux_type = "str";
                } else if (v.kind == Value::Int) {
                    decl.literal = std::to_string(v.num);
                    decl.init_text = decl.literal;
                    if (flux_type.empty()) flux_type = "int";
                } else if (v.kind == Value::Bool) {
                    decl.literal = v.boolean ? "true" : "false";
                    decl.init_text = decl.literal;
                    if (flux_type.empty()) flux_type = "bool";
                } else {
                    err("flux initial value must be a literal", v.tok);
                }
                decl.type = flux_type;
                flux_index[name_tok.text] = prog.flux.size();
                prog.flux.push_back({name_tok.text, decl});
                continue;
            }
            if (tok.kind == "ident" && tok.text == "atom") {
                next();
                Tok name_tok = next();
                if (name_tok.kind != "ident")
                    err("expected a style name after 'atom'", name_tok);
                if (styles.count(name_tok.text))
                    err("duplicate atom style '" + name_tok.text + "'", name_tok);
                expect_punct("=", "in atom style declaration "
                                  "(atom card = weave()...)");
                Tok w = next();
                if (w.kind != "ident" || w.text != "weave")
                    err("only weave() styles are supported at top level: "
                        "atom card = weave()...", w);
                expect_punct("(", "after weave");
                expect_punct(")", "to close weave()");
                styles[name_tok.text] = parse_modifiers();
                continue;
            }
            if (tok.kind == "ident" && tok.text == "forge") {
                // forge Card(title: str) { Signal { Vision(title) } }
                // -- a reusable component with props, XPhage-style.
                next();
                Tok name_tok = next();
                if (name_tok.kind != "ident")
                    err("expected a component name after 'forge'", name_tok);
                if (components.count(name_tok.text))
                    err("duplicate forge component '" + name_tok.text + "'", name_tok);
                expect_punct("(", "after forge " + name_tok.text);
                Component comp;
                if (!accept_punct(")")) {
                    while (true) {
                        Tok param = next();
                        if (param.kind != "ident")
                            err("forge props are name: type pairs", param);
                        expect_punct(":", "after forge prop '" + param.text + "'");
                        Tok type_tok = next();
                        if (type_tok.kind != "ident")
                            err("forge prop '" + param.text + "' needs a type (str, int, bool)", type_tok);
                        comp.params.push_back(param.text);
                        if (accept_punct(",")) continue;
                        expect_punct(")", "to close forge props");
                        break;
                    }
                }
                expect_punct("{", "to open forge " + name_tok.text + " body");
                for (auto& param : comp.params) component_params.insert(param);
                comp.root = parse_node();
                component_params.clear();
                while (accept_punct(";")) {}
                expect_punct("}", "to close forge " + name_tok.text);
                components[name_tok.text] = comp;
                continue;
            }
            if (tok.kind == "ident" && tok.text == "strand")
                err("top-level 'strand' is vision-book vocabulary but not "
                    "lowered yet", tok);
            if (tok.kind == "ident" && tok.text == "absorb") {
                next();
                Tok ev = next();
                if (ev.kind != "string")
                    err("absorb needs an event name: absorb \"increment\" "
                        "{ count = count + 1 }", ev);
                prog.handlers.push_back({ev.text, parse_handler_body(ev),
                                         ev.line});
                continue;
            }
            if (tok.kind != "ident" || tok.text != "fusion")
                err("expected 'fusion Name { ... }' at top level, found " +
                    describe(tok), tok);
            next();
            Tok name_tok = next();
            if (name_tok.kind != "ident")
                err("expected a screen name after 'fusion'", name_tok);
            if (seen_screens.count(name_tok.text))
                err("duplicate fusion screen '" + name_tok.text + "'", name_tok);
            seen_screens.insert(name_tok.text);
            expect_punct("{", "to open fusion " + name_tok.text);
            NodePtr root = parse_node();
            while (accept_punct(";")) {}
            expect_punct("}", "to close fusion " + name_tok.text +
                              " (exactly one root node per screen)");
            prog.screens.push_back({name_tok.text, tok.line, root});
        }
        if (prog.screens.empty())
            err("empty file: expected at least one 'fusion Name { ... }' "
                "screen", peek());
        return prog;
    }
};

// ── absorb handler lowering + flux observer ──────────────────
// A bound Vision and the flux variables its template reads.
struct Bound {
    std::string global;
    std::string tmpl;
    std::vector<std::string> deps;
};

// Lower an absorb body to .xp statements. Subset: assignments
// to flux variables (=, +=, -=) over literals / flux /
// arithmetic, and if/else blocks. After every flux assignment
// the observer re-renders exactly the bound Visions that
// depend on that variable — dependency tracking at compile
// time, no update pulse anywhere.
std::vector<std::string> lower_handler_body(
        const std::vector<Tok>& toks,
        const std::set<std::string>& flux_names,
        const std::vector<Bound>& bound) {
    size_t pos = 0;
    auto peek = [&]() -> const Tok* {
        return pos < toks.size() ? &toks[pos] : nullptr;
    };
    std::function<std::string()> expr = [&]() -> std::string {
        int start_line = peek() ? peek()->line : 0;
        std::vector<std::string> parts;
        while (true) {
            const Tok* t = peek();
            if (!t || (!parts.empty() && t->line != start_line)) break;
            if (t->kind == "punct" &&
                (t->text == ";" || t->text == "{" || t->text == "}")) break;
            if (t->kind == "ident" &&
                (t->text == "if" || t->text == "else") && !parts.empty())
                break;
            Tok tok = toks[pos++];
            if (tok.kind == "int") {
                parts.push_back(std::to_string(tok.num));
            } else if (tok.kind == "string") {
                parts.push_back(xp_str(tok.text));
            } else if (tok.kind == "fstring") {
                parts.push_back(xp_fstr(tok.text));
            } else if (tok.kind == "ident") {
                if (tok.text == "true" || tok.text == "false" ||
                    flux_names.count(tok.text))
                    parts.push_back(tok.text);
                else
                    fail("'" + tok.text + "' in absorb body is not a flux "
                         "variable (only flux assignments are lowered; "
                         "input_value/slider_value are roadmap)",
                         tok.line, tok.col);
            } else if (tok.kind == "punct" &&
                       std::string("+-*/%()<>!=").find(tok.text) !=
                           std::string::npos) {
                const Tok* nxt = peek();
                if ((tok.text == "=" || tok.text == "<" || tok.text == ">" ||
                     tok.text == "!") && nxt && nxt->kind == "punct" &&
                    nxt->text == "=") {
                    pos++;
                    parts.push_back(tok.text + "=");
                } else {
                    parts.push_back(tok.text);
                }
            } else {
                fail("unsupported token '" + tok.text + "' in absorb body",
                     tok.line, tok.col);
            }
        }
        if (parts.empty()) {
            const Tok* t = peek();
            fail("expected an expression in absorb body",
                 t ? t->line : 1, t ? t->col : 1);
        }
        std::string out;
        for (auto& p : parts) out += (out.empty() ? "" : " ") + p;
        return out;
    };
    std::function<std::vector<std::string>(int)> block =
        [&](int depth) -> std::vector<std::string> {
        std::vector<std::string> lines;
        std::string pad(depth * 4, ' ');
        while (true) {
            const Tok* t = peek();
            if (!t) return lines;
            if (t->kind == "punct" && t->text == ";") { pos++; continue; }
            if (t->kind == "punct" && t->text == "}") return lines;
            if (t->kind == "ident" && t->text == "if") {
                Tok if_tok = toks[pos++];
                std::string cond = expr();
                const Tok* brace = peek();
                if (!brace || brace->text != "{")
                    fail("expected { after if condition in absorb body",
                         brace ? brace->line : if_tok.line,
                         brace ? brace->col : if_tok.col);
                pos++;
                lines.push_back(pad + "if " + cond + " {");
                auto inner = block(depth + 1);
                lines.insert(lines.end(), inner.begin(), inner.end());
                const Tok* end = peek();
                if (!end || end->text != "}")
                    fail("unterminated if block in absorb body",
                         if_tok.line, if_tok.col);
                pos++;
                const Tok* nxt = peek();
                if (nxt && nxt->kind == "ident" && nxt->text == "else") {
                    pos++;
                    const Tok* b2 = peek();
                    if (!b2 || b2->text != "{")
                        fail("expected { after else in absorb body",
                             b2 ? b2->line : if_tok.line,
                             b2 ? b2->col : if_tok.col);
                    pos++;
                    lines.push_back(pad + "} else {");
                    auto inner2 = block(depth + 1);
                    lines.insert(lines.end(), inner2.begin(), inner2.end());
                    const Tok* end2 = peek();
                    if (!end2 || end2->text != "}")
                        fail("unterminated else block in absorb body",
                             if_tok.line, if_tok.col);
                    pos++;
                }
                lines.push_back(pad + "}");
                continue;
            }
            if (t->kind == "ident") {
                Tok name_tok = toks[pos++];
                if (!flux_names.count(name_tok.text))
                    fail("absorb body assigns '" + name_tok.text +
                         "', which is not a declared flux variable",
                         name_tok.line, name_tok.col);
                const Tok* op = peek();
                if (!op || op->kind != "punct" ||
                    (op->text != "=" && op->text != "+" && op->text != "-"))
                    fail("expected =, += or -= after '" + name_tok.text +
                         "' in absorb body",
                         op ? op->line : name_tok.line,
                         op ? op->col : name_tok.col);
                std::string op_text = toks[pos++].text;
                if (op_text == "+" || op_text == "-") {
                    const Tok* eq = peek();
                    if (!eq || eq->text != "=")
                        fail("expected " + op_text + "= in absorb body",
                             eq ? eq->line : name_tok.line,
                             eq ? eq->col : name_tok.col);
                    pos++;
                    op_text += "=";
                }
                lines.push_back(pad + name_tok.text + " " + op_text + " " +
                                expr());
                // Flux observer: re-render only dependent bound
                // Visions, immediately at the mutation site.
                for (auto& b : bound) {
                    if (std::find(b.deps.begin(), b.deps.end(),
                                  name_tok.text) == b.deps.end())
                        continue;
                    lines.push_back(pad + "if " + b.global + " >= 0 { " +
                        "fusion_set_text(e, " + b.global + ", " +
                        xp_fstr(b.tmpl) + ") }  // flux observer: " +
                        name_tok.text + " -> bound Vision");
                }
                continue;
            }
            fail("unsupported statement in absorb body: '" + t->text +
                 "' (only flux assignments and if/else are lowered)",
                 t->line, t->col);
        }
    };
    return block(2);
}

// ── codegen ──────────────────────────────────────────────────
void walk(NodePtr node, std::vector<NodePtr>& out) {
    out.push_back(node);
    for (auto& c : node->children) walk(c, out);
    for (auto& s : node->slots) walk(s.second, out);
}

// Resolve action ids: explicit kept; emit/absorb names get
// stable ids in first-use order (skipping explicit ids);
// interactive leaves with neither get a fresh id too.
std::vector<std::pair<std::string, long long>> assign_actions(Program& prog) {
    std::vector<NodePtr> nodes;
    for (auto& s : prog.screens) walk(s.root, nodes);
    std::set<long long> used;
    for (auto& n : nodes)
        if (n->iargs.count("action")) used.insert(n->iargs["action"]);
    std::map<std::string, long long> events;
    std::vector<std::pair<std::string, long long>> order;
    long long next_id = 1;
    auto fresh = [&]() {
        while (used.count(next_id)) next_id++;
        used.insert(next_id);
        return next_id;
    };
    auto event_id = [&](const std::string& ev) {
        if (!events.count(ev)) {
            events[ev] = fresh();
            order.push_back({ev, events[ev]});
        }
        return events[ev];
    };
    // NavOrbit/Fan items emit base+index (fusion_tabs_add /
    // fusion_menu_add), so their actions form one reserved block.
    for (auto& n : nodes) {
        if (n->kind != "NavOrbit" && n->kind != "Fan") continue;
        long long base = -1;
        for (size_t i = 0; i < n->children.size(); i++) {
            auto& child = n->children[i];
            if (child->iargs.count("action") && i == 0)
                base = child->iargs["action"];
        }
        if (base < 0) {
            base = next_id;
            while (true) {
                bool clash = false;
                for (size_t i = 0; i < n->children.size(); i++)
                    if (used.count(base + (long long)i)) clash = true;
                if (!clash) break;
                base++;
            }
            next_id = base;
        }
        n->iargs["action"] = base;
        for (size_t i = 0; i < n->children.size(); i++) {
            auto& child = n->children[i];
            child->iargs["action"] = base + (long long)i;
            used.insert(base + (long long)i);
            if (!child->event.empty() && !events.count(child->event)) {
                events[child->event] = base + (long long)i;
                order.push_back({child->event, base + (long long)i});
            }
        }
        while (used.count(next_id)) next_id++;
    }
    for (auto& n : nodes) {
        if (!n->event.empty() && !n->iargs.count("action"))
            n->iargs["action"] = event_id(n->event);
        else if ((n->kind == "Trigger" || n->kind == "Input" ||
                  n->kind == "Toggle" || n->kind == "Slider" ||
                  n->kind == "Tick" || n->kind == "Choice" ||
                  n->kind == "Tag" || n->kind == "Probe" ||
                  n->kind == "Stream") &&
                 !n->iargs.count("action"))
            n->iargs["action"] = fresh();
    }
    for (auto& h : prog.handlers) event_id(h.event);
    return order;
}

struct Codegen {
    int counter = 0;
    std::vector<std::string> lines;
    std::map<Node*, std::string> bound_globals;

    std::string fresh(int depth, const std::string& ctor, NodePtr node,
                      const std::string& note = "") {
        std::string var = "n" + std::to_string(counter++);
        lines.push_back(std::string(depth * 4, ' ') + "atom " + var + " = " +
                        ctor + "  // .xui line " + std::to_string(node->line) +
                        ": " + node->kind + note);
        return var;
    }
    void apply_modifiers(const std::string& var, NodePtr node, int depth) {
        std::string pad(depth * 4, ' ');
        for (auto& mod : node->modifiers) {
            if (mod.name == "fill") {
                lines.push_back(pad + "weave_fill_width(e, " + var + ")");
                lines.push_back(pad + "weave_fill_height(e, " + var + ")");
                continue;
            }
            std::vector<std::string> args = mod.args;
            if (mod.name == "padding" && args.size() == 2)
                std::swap(args[0], args[1]); // .xui (v,h) -> engine (px,py)
            std::string rendered;
            for (auto& a : args)
                rendered += ", " + (!a.empty() && a[0] == '#' ? xp_str(a) : a);
            lines.push_back(pad + modifier_table().at(mod.name).pulse +
                            "(e, " + var + rendered + ")");
        }
    }
    void emit_children(const std::string& var,
                       const std::vector<NodePtr>& children, int depth,
                       bool weight_each = false) {
        std::string pad(depth * 4, ' ');
        for (auto& child : children) {
            std::vector<Modifier> saved;
            if (weight_each) {
                saved = child->modifiers;
                child->modifiers.erase(
                    std::remove_if(child->modifiers.begin(),
                                   child->modifiers.end(),
                                   [](const Modifier& m) {
                                       return m.name == "fill_width" ||
                                              m.name == "fill_height" ||
                                              m.name == "fill";
                                   }),
                    child->modifiers.end());
            }
            std::string child_var = emit_node(child, depth);
            if (child->kind == "Veil" || child->kind == "Rise" ||
                child->kind == "Fan")
                continue; // overlay stack owns it, not the tree
            if (weight_each) {
                child->modifiers = saved;
                lines.push_back(pad + "weave_weight(e, " + child_var +
                                ", 1)  // Mesh cell");
            }
            lines.push_back(pad + "fusion_add(e, " + var + ", " + child_var +
                            ")");
        }
    }
    std::string emit_node(NodePtr node, int depth) {
        std::string pad(depth * 4, ' ');
        static const std::map<std::string, std::string> ctor_of = {
            {"Orbit", "fusion_orbit"}, {"OrbitH", "fusion_orbit_h"},
            {"Signal", "fusion_signal"}};
        if (ctor_of.count(node->kind)) {
            std::string var = fresh(depth, ctor_of.at(node->kind) + "(e)", node);
            lines.push_back(pad + "weave_align(e, " + var + ", FUSION_STRETCH)");
            apply_modifiers(var, node, depth);
            emit_children(var, node->children, depth);
            return var;
        }
        if (node->kind == "ProbeIf" || node->kind == "Repeat") {
            std::string var = fresh(depth, "fusion_orbit(e)", node);
            lines.push_back(pad + "weave_align(e, " + var + ", FUSION_STRETCH)");
            if (node->kind == "Repeat") {
                for (long long r = 0; r < node->iargs["count"]; r++)
                    emit_children(var, node->children, depth);
            } else {
                for (auto& child : node->children) {
                    std::string cv = emit_node(child, depth);
                    std::string cond_expr = node->iargs["cond_int"]
                        ? node->sargs["cond"] + " != 0" : node->sargs["cond"];
                    lines.push_back(pad + "if " + cond_expr +
                        " { fusion_add(e, " + var + ", " + cv +
                        ") }  // probe");
                }
                for (auto& sl : node->slots) {
                    std::string cv = emit_node(sl.second, depth);
                    std::string cond_expr = node->iargs["cond_int"]
                        ? node->sargs["cond"] + " == 0"
                        : "!" + node->sargs["cond"];
                    lines.push_back(pad + "if " + cond_expr +
                        " { fusion_add(e, " + var + ", " + cv +
                        ") }  // diverge");
                }
            }
            apply_modifiers(var, node, depth);
            return var;
        }
        if (node->kind == "Split") {
            std::string var = fresh(depth, "fusion_split(e, " +
                std::string(node->iargs["horizontal"]
                                ? "FUSION_SPLIT_HORIZONTAL"
                                : "FUSION_SPLIT_VERTICAL") +
                ", " + std::to_string(node->iargs["ratio"]) +
                ", " + std::to_string(node->iargs["min_first"]) +
                ", " + std::to_string(node->iargs["min_second"]) + ")",
                node);
            apply_modifiers(var, node, depth);
            emit_children(var, node->children, depth);
            return var;
        }
        if (node->kind == "BeamBar") {
            std::string var = fresh(depth, "fusion_app_bar(e, " +
                xp_str(node->sargs["title"]) + ")", node);
            apply_modifiers(var, node, depth);
            emit_children(var, node->children, depth);
            return var;
        }
        if (node->kind == "NavOrbit" || node->kind == "Fan") {
            bool tabs = node->kind == "NavOrbit";
            std::string var = fresh(depth,
                (tabs ? "fusion_tabs(e, " : "fusion_menu(e, ") +
                std::to_string(node->iargs["action"]) + ")", node);
            for (auto& child : node->children) {
                std::string label = child->sargs.count("label")
                    ? child->sargs["label"] : "";
                lines.push_back(pad + (tabs ? "fusion_tabs_add(e, "
                                            : "fusion_menu_add(e, ") +
                    var + ", " + xp_str(label) + ")");
            }
            apply_modifiers(var, node, depth);
            return var;
        }
        if (node->kind == "Stream") {
            std::string var = fresh(depth, "fusion_lazy_list(e, " +
                std::to_string(node->iargs["row_h"]) + ", " +
                std::to_string(node->iargs["action"]) + ")", node);
            for (auto& child : node->children) {
                std::string label = child->sargs.count("text")
                    ? child->sargs["text"] : "";
                std::string sub = child->sargs.count("sub")
                    ? child->sargs["sub"] : "";
                lines.push_back(pad + "fusion_lazy_add(e, " + var + ", " +
                    xp_str(label) + ", " + xp_str(sub) + ")");
            }
            apply_modifiers(var, node, depth);
            return var;
        }
        if (node->kind == "Veil" || node->kind == "Rise") {
            bool dialog = node->kind == "Veil";
            std::string var = fresh(depth,
                std::string("fusion_overlay(e, ") +
                (dialog ? "FUSION_OVERLAY_DIALOG" : "FUSION_OVERLAY_SHEET") +
                ", 1)", node);
            if (dialog && !node->sargs["title"].empty()) {
                std::string heading = fresh(depth, "fusion_vision(e, " +
                    xp_str(node->sargs["title"]) + ")", node, " title");
                lines.push_back(pad + "weave_typography(e, " + heading +
                                ", FUSION_FONT_TITLE, FUSION_WEIGHT_SEMIBOLD)");
                lines.push_back(pad + "fusion_add(e, " + var + ", " +
                                heading + ")");
            }
            emit_children(var, node->children, depth);
            apply_modifiers(var, node, depth);
            lines.push_back(pad + "fusion_overlay_show(e, " + var + ")");
            return var;
        }
        if (node->kind == "Mesh") {
            long long cols = node->iargs["cols"], gap = node->iargs["gap"];
            std::string var = fresh(depth, "fusion_orbit(e)", node,
                " cols=" + std::to_string(cols) + " gap=" +
                std::to_string(gap));
            lines.push_back(pad + "weave_align(e, " + var + ", FUSION_STRETCH)");
            if (gap)
                lines.push_back(pad + "weave_gap(e, " + var + ", " +
                                std::to_string(gap) + ")");
            apply_modifiers(var, node, depth);
            for (size_t start = 0; start < node->children.size();
                 start += (size_t)cols) {
                size_t end = std::min(start + (size_t)cols,
                                      node->children.size());
                std::vector<NodePtr> row_children(
                    node->children.begin() + start,
                    node->children.begin() + end);
                std::string row = fresh(depth, "fusion_orbit_h(e)", node,
                                        " row");
                lines.push_back(pad + "weave_align(e, " + row +
                                ", FUSION_STRETCH)");
                if (gap)
                    lines.push_back(pad + "weave_gap(e, " + row + ", " +
                                    std::to_string(gap) + ")");
                emit_children(row, row_children, depth, true);
                lines.push_back(pad + "fusion_add(e, " + var + ", " + row +
                                ")");
            }
            return var;
        }
        if (node->kind == "Scaffold") {
            std::string var = fresh(depth, "fusion_orbit(e)", node);
            lines.push_back(pad + "weave_align(e, " + var + ", FUSION_STRETCH)");
            apply_modifiers(var, node, depth);
            std::map<std::string, NodePtr> slots;
            for (auto& s : node->slots) slots[s.first] = s.second;
            for (const char* slot : {"top_bar", "content", "bottom_bar",
                                     "fab"}) {
                auto it = slots.find(slot);
                if (it == slots.end()) continue;
                if (std::string(slot) == "fab") {
                    // No overlay layer yet: right-aligned row.
                    std::string row = fresh(depth, "fusion_orbit_h(e)", node,
                                            " fab row (approximation)");
                    lines.push_back(pad + "weave_justify(e, " + row +
                                    ", FUSION_END)");
                    emit_children(row, {it->second}, depth);
                    lines.push_back(pad + "fusion_add(e, " + var + ", " + row +
                                    ")");
                    continue;
                }
                std::string child_var = emit_node(it->second, depth);
                if (std::string(slot) == "content")
                    lines.push_back(pad + "weave_weight(e, " + child_var +
                        ", 1)  // Scaffold content fills leftover height");
                lines.push_back(pad + "fusion_add(e, " + var + ", " +
                                child_var + ")  // Scaffold " + slot);
            }
            return var;
        }
        if (node->kind == "Divider") {
            std::string var = fresh(depth, "fusion_divider(e)", node);
            apply_modifiers(var, node, depth);
            return var;
        }
        std::string ctor;
        if (node->kind == "Vision") {
            // Bound Vision text is evaluated from flux at build
            // time (and re-evaluated by the observer on change).
            ctor = "fusion_vision(e, " +
                   (node->sargs.count("bind")
                        ? xp_fstr(node->sargs["bind"])
                        : xp_str(node->sargs["text"])) + ")";
        } else if (node->kind == "Trigger") {
            ctor = "fusion_trigger(e, " + xp_str(node->sargs["label"]) +
                   ", " + std::to_string(node->iargs["action"]) + ")";
        } else if (node->kind == "Spacer") {
            ctor = node->iargs.count("weight")
                ? "fusion_spacer_weight(e, " +
                      std::to_string(node->iargs["weight"]) + ")"
                : "fusion_spacer(e, " + std::to_string(node->iargs["size"]) +
                      ")";
        } else if (node->kind == "Input") {
            ctor = "fusion_text_field(e, " +
                   xp_str(node->sargs["placeholder"]) + ", " +
                   std::to_string(node->iargs["action"]) + ")";
        } else if (node->kind == "Toggle") {
            ctor = "fusion_toggle(e, " + xp_str(node->sargs["label"]) +
                   ", " + std::to_string(node->iargs["on"]) + ", " +
                   std::to_string(node->iargs["action"]) + ")";
        } else if (node->kind == "Slider") {
            ctor = "fusion_slider(e, " + std::to_string(node->iargs["min"]) +
                   ", " + std::to_string(node->iargs["max"]) + ", " +
                   std::to_string(node->iargs["value"]) + ", " +
                   std::to_string(node->iargs["action"]) + ")";
        } else if (node->kind == "Image") {
            ctor = "fusion_image(e, " + std::to_string(node->iargs["seed"]) +
                   ")";
        } else if (node->kind == "Tick") {
            ctor = "fusion_checkbox(e, " + xp_str(node->sargs["label"]) +
                   ", " + std::to_string(node->iargs["on"]) + ", " +
                   std::to_string(node->iargs["action"]) + ")";
        } else if (node->kind == "Choice") {
            ctor = "fusion_radio(e, " + xp_str(node->sargs["label"]) +
                   ", " + std::to_string(node->iargs["group"]) + ", " +
                   std::to_string(node->iargs["on"]) + ", " +
                   std::to_string(node->iargs["action"]) + ")";
        } else if (node->kind == "PulseBar") {
            ctor = "fusion_progress(e, " + std::to_string(node->iargs["min"]) +
                   ", " + std::to_string(node->iargs["max"]) + ", " +
                   std::to_string(node->iargs["value"]) + ")";
        } else if (node->kind == "Tag") {
            ctor = "fusion_chip(e, " + xp_str(node->sargs["label"]) +
                   ", " + std::to_string(node->iargs["on"]) + ", " +
                   std::to_string(node->iargs["action"]) + ")";
        } else if (node->kind == "Halo") {
            ctor = "fusion_avatar(e, " + xp_str(node->sargs["label"]) +
                   ", " + std::to_string(node->iargs["size"]) + ")";
        } else if (node->kind == "Beacon") {
            ctor = "fusion_badge(e, " + xp_str(node->sargs["label"]) + ")";
        } else if (node->kind == "Glyph") {
            ctor = "fusion_icon(e, " + xp_str(node->sargs["label"]) +
                   ", " + std::to_string(node->iargs["size"]) + ")";
        } else if (node->kind == "Probe") {
            ctor = "fusion_search_field(e, " +
                   xp_str(node->sargs["placeholder"]) + ", " +
                   std::to_string(node->iargs["action"]) + ")";
        }
        std::string note;
        if (!node->event.empty())
            note = " " + event_block_kind(
                       node->kind == "Input" ? "Input" : node->kind) +
                   " \"" + node->event + "\" -> action " +
                   std::to_string(node->iargs["action"]);
        std::string var = fresh(depth, ctor, node, note);
        auto bg = bound_globals.find(node.get());
        if (bg != bound_globals.end())
            lines.push_back(pad + bg->second + " = " + var +
                            "  // flux-bound Vision (observer target)");
        if (node->kind == "Image" &&
            (node->iargs.count("width") || node->iargs.count("height")))
            lines.push_back(pad + "weave_size(e, " + var + ", " +
                std::to_string(node->iargs.count("width")
                                   ? node->iargs["width"] : 96) + ", " +
                std::to_string(node->iargs.count("height")
                                   ? node->iargs["height"] : 64) + ")");
        apply_modifiers(var, node, depth);
        return var;
    }
};

std::string action_const_name(const std::string& event,
                              std::set<std::string>& taken) {
    std::string base = "ACTION_";
    bool last_us = true;
    for (char ch : event) {
        if (std::isalnum((unsigned char)ch)) {
            base += (char)std::toupper((unsigned char)ch);
            last_us = false;
        } else if (!last_us) {
            base += '_'; last_us = true;
        }
    }
    while (!base.empty() && base.back() == '_') base.pop_back();
    if (base == "ACTION") base = "ACTION_EVENT";
    std::string name = base;
    for (int suffix = 2; taken.count(name); suffix++)
        name = base + "_" + std::to_string(suffix);
    taken.insert(name);
    return name;
}

std::string generate(Program& prog, const std::string& path) {
    auto events = assign_actions(prog);
    std::map<std::string, long long> event_action(events.begin(),
                                                  events.end());
    // Bound Visions across all screens, with flux dependencies.
    std::vector<Bound> bound;
    std::map<Node*, std::string> bound_globals;
    for (auto& screen : prog.screens) {
        std::vector<NodePtr> nodes;
        walk(screen.root, nodes);
        int idx = 0;
        for (auto& n : nodes) {
            if (n->kind == "Vision" && n->sargs.count("bind")) {
                std::string g = "bound_" + screen.name + "_" +
                                std::to_string(idx++);
                bound_globals[n.get()] = g;
                bound.push_back({g, n->sargs["bind"],
                                 template_deps(n->sargs["bind"])});
            }
        }
    }
    std::set<std::string> flux_names;
    for (auto& f : prog.flux) flux_names.insert(f.first);
    // Handlers: top-level absorb + inline absorb bodies.
    std::map<std::string, std::vector<std::vector<Tok>>> handlers;
    std::vector<std::string> handler_order;
    auto add_handler = [&](const std::string& ev,
                           const std::vector<Tok>& body) {
        if (!handlers.count(ev)) handler_order.push_back(ev);
        handlers[ev].push_back(body);
    };
    for (auto& h : prog.handlers) add_handler(h.event, h.body);
    for (auto& screen : prog.screens) {
        std::vector<NodePtr> nodes;
        walk(screen.root, nodes);
        for (auto& n : nodes)
            if (n->has_handler) add_handler(n->event, n->handler_body);
    }

    std::vector<std::string> out;
    out.push_back("// Lowered by the XPhage compiler from " + path +
                  " (declarative .xui -> Fusion builder API).");
    out.push_back("// Flux observer: bound Vision re-renders are inlined "
                  "at flux mutation sites;");
    out.push_back("// there is no generated update pulse. Engine modules "
                  "come from the build command.");
    out.push_back("");
    if (!prog.flux.empty()) {
        out.push_back("// flux state (reactive: bound Vision templates "
                      "depend on these)");
        for (auto& f : prog.flux)
            out.push_back("flux " + f.first + ": " + f.second.type + " = " +
                          f.second.literal);
        out.push_back("");
    }
    for (auto& b : bound)
        out.push_back("shadow " + b.global + ": int = -1");
    if (!bound.empty()) out.push_back("");
    if (!events.empty()) {
        out.push_back("// emit/absorb event name -> action id "
                      "(fusion_poll_event returns these)");
        std::set<std::string> taken;
        for (auto& ev : events)
            out.push_back("atom " + action_const_name(ev.first, taken) +
                          ": int = " + std::to_string(ev.second) +
                          "  // \"" + ev.first + "\"");
        out.push_back("");
    }
    for (auto& screen : prog.screens) {
        out.push_back("// fusion " + screen.name + " (.xui line " +
                      std::to_string(screen.line) + ")");
        out.push_back("pulse build_" + screen.name +
                      "(e: mut_ref Fusion) -> int {");
        Codegen gen;
        gen.bound_globals = bound_globals;
        std::string root_var = gen.emit_node(screen.root, 1);
        out.insert(out.end(), gen.lines.begin(), gen.lines.end());
        out.push_back("    return " + root_var);
        out.push_back("}");
        out.push_back("");
    }
    if (!handlers.empty()) {
        out.push_back("// absorb dispatch: run the handler(s) for an "
                      "action id from fusion_poll_event.");
        out.push_back("// Flux assignments inside re-render dependent "
                      "bound Visions inline (observer).");
        out.push_back("pulse absorb_event(e: mut_ref Fusion, "
                      "action: int) {");
        for (auto& ev : handler_order) {
            out.push_back("    if action == " +
                          std::to_string(event_action[ev]) +
                          " {  // absorb \"" + ev + "\"");
            for (auto& body : handlers[ev]) {
                auto lines = lower_handler_body(body, flux_names, bound);
                out.insert(out.end(), lines.begin(), lines.end());
            }
            out.push_back("    }");
        }
        out.push_back("}");
        out.push_back("");
    }
    std::string text;
    for (auto& l : out) text += l + "\n";
    return text;
}

} // namespace

bool is_declarative_xui(const std::string& source) {
    // Scan words outside comments/strings for `fusion Name {`.
    std::vector<std::string> words;
    for (size_t i = 0; i < source.size();) {
        char c = source[i];
        if (source.compare(i, 2, "//") == 0) {
            while (i < source.size() && source[i] != '\n') i++;
        } else if (c == '"') {
            i++;
            while (i < source.size() && source[i] != '"' &&
                   source[i] != '\n') {
                if (source[i] == '\\') i++;
                i++;
            }
            i++;
            words.push_back("\"\"");
        } else if (std::isalpha((unsigned char)c) || c == '_') {
            size_t start = i;
            while (i < source.size() &&
                   (std::isalnum((unsigned char)source[i]) || source[i] == '_'))
                i++;
            words.push_back(source.substr(start, i - start));
        } else if (c == '{' || c == '}' || c == '(' || c == ')') {
            words.push_back(std::string(1, c));
            i++;
        } else {
            i++;
        }
    }
    for (size_t i = 0; i + 2 < words.size(); i++)
        if (words[i] == "fusion" && words[i + 2] == "{" &&
            words[i + 1] != "{" && words[i + 1] != "(")
            return true;
    return false;
}

XuiLowerResult lower_xui(const std::string& path, const std::string& source) {
    XuiLowerResult res;
    res.declarative = is_declarative_xui(source);
    if (!res.declarative) return res;
    try {
        Parser parser;
        parser.toks = lex_xui(source);
        Program prog = parser.parse_file();
        res.xp_source = generate(prog, path);
        for (auto& s : prog.screens) res.screens.push_back(s.name);
        res.ok = true;
    } catch (const XuiError& e) {
        res.error = path + ":" + std::to_string(e.line) + ":" +
                    std::to_string(e.col) + ": error[XP2100]: " + e.msg;
    }
    return res;
}

std::string synthesize_xui_main(const std::string& screen,
                                const std::string& stem) {
    return
        "// Synthesized by the compiler: standalone .xui build with no\n"
        "// user main. Renders the first screen and writes " + stem +
        ".png\n"
        "// under the optional output-directory argument.\n"
        "extern \"C\" {\n"
        "    pulse xprt_arg_count() -> int\n"
        "    pulse xprt_arg_get(i: int) -> str\n"
        "}\n"
        "pulse main() -> int {\n"
        "    shadow out_dir = \".\"\n"
        "    if xprt_arg_count() > 1 { out_dir = xprt_arg_get(1) }\n"
        "    shadow e = fusion_new(420, 760)\n"
        "    atom root = build_" + screen + "(e)\n"
        "    fusion_set_root(e, root)\n"
        "    fusion_render(e, fusion_color(\"#12121E\"))\n"
        "    atom png = fusion_save_png(e, out_dir + \"/" + stem + ".png\")\n"
        "    beam f\"" + screen + ": root={root} png={png} -> "
        "{out_dir}/" + stem + ".png\"\n"
        "    if png == 0 { return 1 }\n"
        "    return 0\n"
        "}\n";
}

} // namespace xphage::interface
