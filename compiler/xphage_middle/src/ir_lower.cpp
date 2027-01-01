// xphage_middle — expression/statement lowering (split from ir_lower.cpp, structural refactor 2026-12-22)
#include "middle_detail.hpp"

namespace xphage::middle {
namespace detail {


// ── Expression lowering ───────────────────────────────────────

std::string lower_expr(const ASTNode& n, IRBuilder& b);

// Best-effort resolution of an arbitrary expression node's XPhage-
// level type string (e.g. "Vec<int>", "Counter", "pulse(int) -> int")
// — used to resolve a CallExpr's receiver/callee type for method
// dispatch and closure calls, without lowering the expression first.
// Returns "" when the type can't be determined; callers must treat
// that as "unknown, fall through to generic handling" rather than
// guessing. (Sema has already type-checked the program; this is
// only about picking the right lowering shape.)
std::string resolve_expr_type(const ASTNode& n, IRBuilder& b) {
    switch (n.kind) {
        case NodeKind::IntLit:    return "int";
        case NodeKind::FloatLit:  return "float";
        case NodeKind::BoolLit:   return "bool";
        case NodeKind::CharLit:   return "char";
        case NodeKind::StringLit:
        case NodeKind::FStringLit: return "str";
        case NodeKind::LambdaExpr: {
            auto it = n.attrs.find("fn_type");
            return it != n.attrs.end() ? it->second : std::string();
        }
        case NodeKind::Identifier: {
            auto pv = n.attrs.find("pulse_value");
            if (pv != n.attrs.end()) return pv->second;
            // Inside a forge field default, spawn-site locals do
            // not exist: a bare name is the forge-realm/module
            // global, whatever var_types still holds.
            if (b.name_isolation) {
                std::string q = b.resolve_module_global(n.value);
                if (!q.empty()) {
                    auto git = b.global_types.find(q);
                    if (git != b.global_types.end()) return git->second;
                }
            }
            auto vit = b.var_types.find(n.value);
            if (vit != b.var_types.end()) return vit->second;
            // A bare global inside a realm pulse is that realm's
            // member (Geo::items vs Physics::items may differ).
            for (auto& prefix : b.realm_prefixes_here()) {
                auto git = b.global_types.find(prefix + "::" + n.value);
                if (git != b.global_types.end()) return git->second;
            }
            auto git = b.global_types.find(n.value);
            return git != b.global_types.end() ? git->second : std::string();
        }
        case NodeKind::PathExpr: {
            auto pv = n.attrs.find("pulse_value");
            if (pv != n.attrs.end()) return pv->second;
            auto git = b.global_types.find(n.value);
            return git != b.global_types.end() ? git->second : std::string();
        }
        case NodeKind::SpawnExpr:
            return b.qualify_type_here(n.value);
        case NodeKind::CastExpr:
            return fntype::strip_qualifiers(n.extra);
        case NodeKind::MemberExpr: {
            if (n.children.empty() || !n.children[0]) return "";
            std::string obj_type = fntype::strip_qualifiers(
                resolve_expr_type(*n.children[0], b));
            if (obj_type.empty()) return "";
            // Tuple positional access: point.0
            bool is_index = !n.value.empty() &&
                std::all_of(n.value.begin(), n.value.end(),
                            [](unsigned char c){ return std::isdigit(c); });
            if (is_index && obj_type.size() >= 2 &&
                obj_type.front() == '(' && obj_type.back() == ')') {
                auto elems = fntype::split_top_level(
                    obj_type.substr(1, obj_type.size() - 2));
                size_t idx = (size_t)std::stoul(n.value);
                return idx < elems.size() ? elems[idx] : std::string();
            }
            if (obj_type.find('<') != std::string::npos) return "";
            auto fit = b.known_struct_fields.find(obj_type + "::" + n.value);
            return fit != b.known_struct_fields.end()
                       ? fntype::strip_qualifiers(fit->second) : std::string();
        }
        case NodeKind::IndexExpr: {
            if (n.children.empty() || !n.children[0]) return "";
            std::string obj_type = fntype::strip_qualifiers(
                resolve_expr_type(*n.children[0], b));
            if (obj_type.compare(0, 4, "Vec<") == 0 && obj_type.back() == '>') {
                auto args = fntype::split_top_level(
                    obj_type.substr(4, obj_type.size() - 5));
                if (args.size() == 1) return args[0];
            }
            if (obj_type == "f32x4") return "f32";
            if (obj_type == "f64x2") return "float";
            if (obj_type == "i32x4") return "i32";
            if (obj_type == "i64x2") return "int";
            return "";
        }
        case NodeKind::TupleExpr: {
            std::string out = "(";
            for (size_t i = 0; i < n.children.size(); i++) {
                if (!n.children[i]) return "";
                std::string et = resolve_expr_type(*n.children[i], b);
                if (et.empty()) return "";
                if (i) out += ", ";
                out += et;
            }
            return out + ")";
        }
        case NodeKind::PropagateExpr: {
            if (n.children.empty() || !n.children[0]) return "";
            std::string en = resolve_expr_type(*n.children[0], b);
            auto eit = b.known_enums.find(en);
            if (eit == b.known_enums.end()) return "";
            for (auto& v : eit->second->children) {
                if (v && v->kind == NodeKind::EnumVariant &&
                    (v->value == "Ok" || v->value == "Some") &&
                    v->children.size() == 1 && v->children[0])
                    return v->children[0]->extra;
            }
            return "";
        }
        case NodeKind::BinaryOp: {
            const std::string& op = n.value;
            if (op == "==" || op == "!=" || op == "<" || op == ">" ||
                op == "<=" || op == ">=" || op == "&&" || op == "||" ||
                op == "and" || op == "or") return "bool";
            if (n.children.size() >= 2 && n.children[0] && n.children[1]) {
                std::string l = resolve_expr_type(*n.children[0], b);
                std::string r = resolve_expr_type(*n.children[1], b);
                if (l == "str" || r == "str") return "str";
                if (!l.empty()) return l;
                return r;
            }
            return "";
        }
        case NodeKind::UnaryOp: {
            if (n.value == "!" || n.value == "not") return "bool";
            if (!n.children.empty() && n.children[0]) {
                std::string inner = resolve_expr_type(*n.children[0], b);
                if (n.value == "&")
                    return inner.empty() ? std::string() : "*mut " + inner;
                if (n.value == "*") {
                    if (inner.compare(0, 5, "*mut ") == 0) return inner.substr(5);
                    if (inner.compare(0, 7, "*const ") == 0) return inner.substr(7);
                    return "";
                }
                return inner;
            }
            return "";
        }
        case NodeKind::CallExpr: {
            if (n.children.empty() || !n.children[0]) return "";
            const ASTNode& callee = *n.children[0];
            // Call through a closure value: the callee's function
            // type gives the result type.
            {
                std::vector<std::string> ps; std::string r;
                if (fntype::split_fn_type(resolve_expr_type(callee, b), ps, r))
                    return r;
            }
            if (callee.kind == NodeKind::Identifier) {
                const std::string& cn = callee.value;
                if (cn == "xp_str_len" || cn == "xp_str_char_len_at") return "int";
                if (cn == "xp_str_slice") return "str";
                // Unqualified call inside a realm: that realm's
                // own member's return type wins over a same-named
                // member of another realm (bare key is last-wins).
                for (auto& prefix : b.realm_prefixes_here()) {
                    auto qit = b.fn_ret_types.find(prefix + "::" + cn);
                    if (qit != b.fn_ret_types.end()) return qit->second;
                }
                auto it = b.fn_ret_types.find(cn);
                if (it != b.fn_ret_types.end()) return it->second;
                auto uit = b.use_aliases.find(cn);
                if (uit != b.use_aliases.end()) {
                    auto it2 = b.fn_ret_types.find(uit->second);
                    if (it2 != b.fn_ret_types.end()) return it2->second;
                }
                return "";
            }
            if (callee.kind == NodeKind::PathExpr) {
                auto it = b.fn_ret_types.find(callee.value);
                return it != b.fn_ret_types.end() ? it->second : std::string();
            }
            if (callee.kind == NodeKind::MemberExpr &&
                !callee.children.empty() && callee.children[0]) {
                // Enum variant construction: Enum.Variant(...)
                if (callee.children[0]->kind == NodeKind::Identifier &&
                    b.known_enums.count(callee.children[0]->value))
                    return callee.children[0]->value;
                std::string ot = fntype::strip_qualifiers(
                    resolve_expr_type(*callee.children[0], b));
                if (ot.empty()) return "";
                auto mit = b.method_ret_types.find(ot + "::" + callee.value);
                if (mit != b.method_ret_types.end()) return mit->second;
                // Builtin collection method result.
                const std::string& method = callee.value;
                auto coll_args = [&]() {
                    size_t lt = ot.find('<');
                    if (lt == std::string::npos || ot.back() != '>')
                        return std::vector<std::string>{};
                    return fntype::split_top_level(
                        ot.substr(lt + 1, ot.size() - lt - 2));
                };
                auto args = coll_args();
                if (ot.compare(0, 4, "Vec<") == 0 && args.size() == 1) {
                    if (method == "get" || method == "at" || method == "pop" ||
                        method == "remove_at" || method == "set") return args[0];
                    if (method == "len" || method == "size") return "int";
                    if (method == "is_empty") return "bool";
                } else if (ot.compare(0, 4, "Map<") == 0 && args.size() == 2) {
                    if (method == "get" || method == "get_or" || method == "set")
                        return args[1];
                    if (method == "has" || method == "is_empty") return "bool";
                    if (method == "len" || method == "size" || method == "remove")
                        return "int";
                    if (method == "keys")   return "Vec<" + args[0] + ">";
                    if (method == "values") return "Vec<" + args[1] + ">";
                } else if (ot.compare(0, 4, "Set<") == 0 && args.size() == 1) {
                    if (method == "add" || method == "has" || method == "is_empty")
                        return "bool";
                    if (method == "len" || method == "size" || method == "remove")
                        return "int";
                    if (method == "to_vec") return "Vec<" + args[0] + ">";
                }
                return "";
            }
            return "";
        }
        default:
            return "";
    }
}

// Parse and lower a single f-string interpolation segment's raw
// source text (the content between `{` and `}`, already extracted
// from the surrounding literal text by lower_fstring below) into an
// IR value reference, by feeding it through the real Lexer + Parser
// exactly the way the AST transpiler's lex_and_emit_fstr_expr does.
// This is what makes `f"result={a+b}"` lower a genuine BinaryOp
// rather than treating the whole "a+b" as an opaque, unparsed blob.
std::string lower_fstring_expr(const std::string& raw_expr, IRBuilder& b) {
    std::string e = raw_expr;
    while (!e.empty() && (e.front() == ' ' || e.front() == '\t')) e.erase(0, 1);
    while (!e.empty() && (e.back()  == ' ' || e.back()  == '\t')) e.pop_back();
    if (e.empty()) return "std::string(\"\")";

    xphage::lexer::Lexer lex(e, "<fstring>");
    auto tokens = lex.tokenize();
    if (lex.has_errors()) return "std::string(\"\")"; // best-effort: drop unparseable segment rather than emit invalid C++

    xphage::parse::Parser parser(tokens, "<fstring>");
    ASTNodePtr node = parser.parse_single_expression();
    if (parser.has_errors() || !node) return "std::string(\"\")";

    return lower_expr(*node, b);
}

// Split an f-string's raw source (literal text interleaved with
// {expr} interpolations, brace-depth aware so nested braces inside
// an interpolated expression — e.g. f"{ {1,2,3}.size() }" — don't
// terminate the segment early) and lower it to a single IR string
// value by chaining literal segments and lowered sub-expressions with
// string-concatenation Add instructions.
std::string lower_fstring(const std::string& raw, IRBuilder& b, int line,
                                 const std::vector<ASTNodePtr>* parts = nullptr) {
    size_t part_k = 0;
    std::string result;      // accumulated as we go: either empty (nothing emitted
                              // yet) or a "%regN"-style IR value reference
    bool have_result = false;
    std::string cur;         // literal text accumulator
    std::string expr_buf;
    bool in_expr = false;
    int brace_depth = 0;

    auto flush_literal = [&]() {
        if (cur.empty()) return;
        // std::string(...), not a bare quoted literal — see the
        // StringLit case above for why (bare char-array literals
        // don't support every operation a genuine std::string value
        // does, e.g. .c_str() when this literal is later used
        // standalone as an extern "C" call argument).
        std::string lit = xp_cpp_string_literal(cur);
        if (!have_result) { result = lit; have_result = true; }
        else {
            std::string r = b.new_reg();
            b.emit(IROpcode::Add, r, {result, lit}, "+", line);
            result = r; 
        }
        cur.clear();
    };
    auto flush_expr = [&](const std::string& expr_src) {
        // pre-parsed interpolation (parser's attach_fstring_parts) when present
        std::string val = (parts && part_k < parts->size() && (*parts)[part_k])
                              ? lower_expr(*(*parts)[part_k], b)
                              : lower_fstring_expr(expr_src, b);
        part_k++;
        // Route the interpolated value through xp_to_string so
        // numeric/bool/struct values concatenate correctly instead of
        // relying on operator+ overload resolution across mismatched
        // types (e.g. std::string + long long doesn't compile at all).
        std::string r = b.new_reg();
        b.emit(IROpcode::Call, r, {val}, "xp_to_string", line);
        if (!have_result) { result = r; have_result = true; }
        else {
            std::string r2 = b.new_reg();
            b.emit(IROpcode::Add, r2, {result, r}, "+", line);
            result = r2;
        }
    };

    for (size_t i = 0; i < raw.size(); i++) {
        if (!in_expr) {
            if (raw[i] == '{') {
                flush_literal();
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
                    flush_expr(expr_buf);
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
    if (in_expr && !expr_buf.empty()) flush_expr(expr_buf);
    flush_literal();

    if (!have_result) return "std::string(\"\")";
    return result;
}

std::string lower_lambda(const ASTNode& n, IRBuilder& b);
std::string lower_pulse_value(const ASTNode& n, IRBuilder& b);
void lower_block(const ASTNode& blk, IRBuilder& b);
// Inline the finally copies (and interleaved capsule exits) an
// exit crosses; defined with lower_stmt below.
void lower_finally_exits(IRBuilder& b, size_t min_loop_depth,
                         int capsule_target, uint32_t line);

// Reference to a source name in the current function: a scoped local
// / probe binding / capture resolves through binding_aliases first
// (a local shadows an imported pulse of the same name), then a
// `use Realm::name` alias, then the plain name (parameter, global).
std::string lower_name_ref(const std::string& name, IRBuilder& b) {
    // Forge field default: spawn-site locals/parameters do not
    // exist here; a bare name is the forge-realm/module global
    // (or a `use` import), never the spawn site's binding.
    if (b.name_isolation) {
        std::string q = b.resolve_module_global(name);
        if (!q.empty()) return "%" + q;
        auto uit = b.use_aliases.find(name);
        if (uit != b.use_aliases.end()) return "%" + uit->second;
        for (auto& prefix : b.realm_prefixes_here()) {
            std::string candidate = prefix + "::" + name;
            if (b.known_globals.count(candidate))
                return "%" + candidate;
        }
        return "%" + name;
    }
    auto bit = b.binding_aliases.find(name);
    if (bit != b.binding_aliases.end()) return "%" + bit->second;
    auto uit = b.use_aliases.find(name);
    if (uit != b.use_aliases.end()) return "%" + uit->second;
    // Bare global reference inside a realm pulse/method resolves
    // to that realm's own const/flux/atom (Geo::LIMIT), not the
    // first same-named global in another realm. A parameter/local
    // of the same name shadows it (is_locally_bound tracks those;
    // var_types alone leaks across functions).
    if (name.find("::") == std::string::npos &&
        !b.is_locally_bound(name)) {
        for (auto& prefix : b.realm_prefixes_here()) {
            std::string candidate = prefix + "::" + name;
            if (b.known_globals.count(candidate) ||
                b.module_globals.count(candidate))
                return "%" + candidate;
        }
    }
    return "%" + name;
}

// Qualify a bare enum name with the enclosing pulse's realm
// (`Shape` inside `Geometry::area` -> `Geometry::Shape`) when
// that realm declares it: IR enum declarations carry the
// qualified name, so probe/spawn extras must too, and two
// realms may declare same-named enums.
std::string qualify_enum_name(const std::string& en, IRBuilder& b) {
    if (en.find("::") != std::string::npos) return en;
    for (auto& prefix : b.realm_prefixes_here()) {
        std::string candidate = prefix + "::" + en;
        if (b.known_enums.count(candidate)) return candidate;
    }
    return en;
}

std::string lower_expr(const ASTNode& n, IRBuilder& b);

// True when `n` is the implicit method receiver itself: inside an
// impl method `self` is a genuine pointer parameter (IRType::Ptr),
// while the source language treats bare `self` as the receiver
// VALUE (return self, shadow c = self, take(self)). A local that
// shadows the name `self` is an ordinary binding, not the receiver.
bool is_receiver_self(const ASTNode& n, IRBuilder& b) {
    return n.kind == NodeKind::Identifier && n.value == "self" &&
           b.self_is_ptr && !b.name_isolation &&
           !b.binding_aliases.count("self");
}

// Lower a node that is used as a PLACE base (field access, method
// receiver, GEPAddr base): the receiver stays the pointer register
// so field provenance (self->field) and mutation reach the real
// object. Every other node lowers as a value.
std::string lower_place_base(const ASTNode& n, IRBuilder& b) {
    if (is_receiver_self(n, b)) return "%self";
    return lower_expr(n, b);
}

std::string lower_expr(const ASTNode& n, IRBuilder& b) {
    switch (n.kind) {
        case NodeKind::IntLit:
        case NodeKind::FloatLit: {
            // typed (sized) literal: `<value>@<type>`, rendered by the emitter
            auto t = n.attrs.find("ty");
            return t != n.attrs.end() ? n.value + "@" + t->second : n.value;
        }
        case NodeKind::CharLit:
            return n.value + "@char";
        case NodeKind::BoolLit:
            return n.value;
        case NodeKind::StringLit:
            // Emitted as std::string("...") rather than a bare quoted
            // literal (which the same C++ generation, if pasted
            // directly, would produce as `const char[N]`/`const
            // char*` — not std::string). Bare char-array literals
            // don't have a `.c_str()` method, don't support operator+
            // with another std::string on the left in every overload
            // resolution context, and don't match the std::string
            // type this IR's inference treats every string value as.
            // Concretely, this was breaking any string literal passed
            // as an argument to an extern "C" function (`native_greet
            // ("Nahid")` lowered to a bare `"Nahid"` operand, then the
            // extern-call .c_str()-wrapping logic tried to call
            // .c_str() on a const char[6], which doesn't compile).
            // Matches the AST transpiler's identical convention (see
            // its StringLit case: `"std::string(\"" + escape + "\")"`).
            return xp_cpp_string_literal(n.value);
        case NodeKind::FStringLit: {
            // Re-lex + re-parse each {expr} interpolation segment into
            // a real sub-expression and lower it through the normal
            // IR expression path, concatenating literal text segments
            // and lowered sub-expressions with string-concat Add
            // instructions. Previously this just forwarded the raw,
            // unparsed f-string source text as a single opaque Call
            // operand — which meant "calc={result}" was emitted
            // *verbatim* into the generated C++ as
            // `xp_fstring_format(calc={result})`, which isn't even
            // syntactically valid C++, let alone functionally correct.
            return lower_fstring(n.value, b, n.span.line, &n.children);
        }
        case NodeKind::NullLit:
            return "null";
        case NodeKind::Identifier: {
            // A named pulse used as a closure value (sema annotated
            // it): materialise the wrapper closure.
            if (n.attrs.count("pulse_value")) return lower_pulse_value(n, b);
            // Bare `self` as a value: load the receiver. Without
            // this, `return self` / `shadow c = self` handed the
            // backends the receiver POINTER where the forge value
            // belongs (XIL generated `Counter c = self;` and did
            // not compile). Place contexts (self.field,
            // self.method(), self = ...) keep the pointer via
            // lower_place_base / the assignment path. No pointee
            // type tag: like the closure-capture snapshot, the
            // native backend reads an untagged load of an
            // aggregate operand as the aggregate word itself.
            if (is_receiver_self(n, b)) {
                std::string r = b.new_reg();
                b.emit(IROpcode::Load, r, {"%self"}, "", n.span.line);
                return r;
            }
            return lower_name_ref(n.value, b);
        }
        case NodeKind::PropagateExpr: {
            // `expr?` — unwrap the success value, or RETURN the failure from
            // the enclosing pulse at once. Built entirely from existing
            // pieces: EnumMatch (tag test + payload binding), BrCond, Spawn
            // (variant construction) and Ret.
            //
            //     %subj = <operand>
            //     %c    = EnumMatch %subj, <errbind>, Op.Err      ; failure?
            //     BrCond %c -> q_fail, q_ok
            //   q_fail:  %e = Spawn Ret::Err(%errbind) ; Ret %e
            //   q_ok:    EnumMatch %subj, <valbind>, Op.Ok        ; bind payload
            //            (value of the whole expression is %valbind)
            //
            // The failure is rebuilt in the FUNCTION's return type, so the
            // error payload is carried through unchanged.
            if (n.children.empty() || !n.children[0]) return "%<lowering-error>";
            std::string subj = lower_expr(*n.children[0], b);

            // enum type of the enclosing pulse's return value
            std::string fn_enum;
            if (b.cur_fn) {
                auto fr = b.fn_ret_types.find(b.cur_fn->name);
                fn_enum = fr != b.fn_ret_types.end() ? fr->second : b.cur_fn->ret_type_name;
            }
            auto fe = b.known_enums.find(fn_enum);
            if (fe == b.known_enums.end() || enum_try_kind(*fe->second) == 0) {
                throw std::runtime_error("`?` used in a pulse whose return type `" + fn_enum +
                                         "` is not a Result-like or Option-like enum");
            }
            const int kind = enum_try_kind(*fe->second);

            // enum type of the OPERAND: a call to a known pulse, or a
            // variable whose type was tracked; otherwise assume it is the
            // same enum as the function returns (a C++ compile error, not a
            // silent miscompile, when that guess is wrong).
            std::string op_enum;
            const ASTNode& operand = *n.children[0];
            if (operand.kind == NodeKind::CallExpr && !operand.children.empty() && operand.children[0] &&
                operand.children[0]->kind == NodeKind::Identifier) {
                auto cr = b.fn_ret_types.find(operand.children[0]->value);
                if (cr != b.fn_ret_types.end()) op_enum = cr->second;
            } else if (operand.kind == NodeKind::Identifier) {
                auto vt = b.var_types.find(operand.value);
                if (vt != b.var_types.end()) op_enum = vt->second;
            }
            if (!b.known_enums.count(op_enum)) op_enum = fn_enum;

            const std::string fail_variant = kind == 1 ? "Err" : "None";
            const std::string succ_variant = kind == 1 ? "Ok"  : "Some";
            const std::string uid          = std::to_string(b.propagate_counter++);
            const std::string errbind      = kind == 1 ? "_q_err" + uid : "";
            const std::string valbind      = "_q_val" + uid;

            std::string lbl_fail = b.new_lbl("q_fail");
            std::string lbl_ok   = b.new_lbl("q_ok");
            std::string cond = b.new_reg();
            b.emit(IROpcode::EnumMatch, cond, {subj, errbind, "0"}, op_enum + "." + fail_variant, n.span.line);
            b.emit(IROpcode::BrCond, "", {cond, lbl_fail, lbl_ok}, "", n.span.line);

            b.cur_blk = &b.cur_fn->new_block(lbl_fail);
            std::string fail_val = b.new_reg();
            if (kind == 1) b.emit(IROpcode::Spawn, fail_val, {"%" + errbind}, fn_enum + "::" + fail_variant, n.span.line);
            else           b.emit(IROpcode::Spawn, fail_val, {},              fn_enum + "::" + fail_variant, n.span.line);
            lower_finally_exits(b, 0, 0, n.span.line);
            b.emit(IROpcode::Ret, "", {fail_val}, "", n.span.line);

            b.cur_blk = &b.cur_fn->new_block(lbl_ok);
            std::string ok_cond = b.new_reg();
            b.emit(IROpcode::EnumMatch, ok_cond, {subj, valbind, "0"}, op_enum + "." + succ_variant, n.span.line);
            return "%" + valbind;
        }

        case NodeKind::PathExpr: {
            // Realm::pulse / Type::assoc_fn used as a closure value.
            if (n.attrs.count("pulse_value")) return lower_pulse_value(n, b);
            // Realm::Enum::Variant fieldless construction.
            {
                size_t cc = n.value.rfind("::");
                if (cc != std::string::npos &&
                    b.known_enums.count(n.value.substr(0, cc))) {
                    std::string r = b.new_reg();
                    b.emit(IROpcode::Spawn, r, {}, n.value, n.span.line);
                    return r;
                }
            }
            // Realm::path (e.g. "Geometry::length_sq", "App::rank")
            // uses the same "%"-prefixed value-reference convention
            // as a plain Identifier; the qualified name itself was
            // already assembled by the parser.
            return "%" + n.value;
        }
        case NodeKind::BinaryOp: {
            if (n.children.size() < 2) return "%<lowering-error>";
            // `a && b` / `a || b` short-circuit: the right operand is lowered
            // into its OWN block, reached only when the left one does not
            // already decide the result. IR registers are hoisted mutable
            // locals here (see the EnumMatch emission), so the result
            // register is assigned from the left operand first and then
            // overwritten from the right operand inside that block.
            // Previously both operands were lowered up front and combined
            // with a single And/Or, so `flag && risky()` ran risky() — and
            // any `?` inside it returned early — even when flag was false.
            {
                const std::string& lop = n.value;
                const bool is_and = (lop == "&&" || lop == "and");
                const bool is_or  = (lop == "||" || lop == "or");
                if ((is_and || is_or) && b.cur_fn) {
                    std::string Lv = lower_expr(*n.children[0], b);
                    std::string res = b.new_reg();
                    b.emit(IROpcode::And, res, {Lv, "true"}, "&&", n.span.line);   // res = Lv (as bool)
                    std::string lbl_rhs = b.new_lbl(is_and ? "and_rhs" : "or_rhs");
                    std::string lbl_end = b.new_lbl(is_and ? "and_end" : "or_end");
                    if (is_and) b.emit(IROpcode::BrCond, "", {res, lbl_rhs, lbl_end}, "", n.span.line);
                    else        b.emit(IROpcode::BrCond, "", {res, lbl_end, lbl_rhs}, "", n.span.line);
                    b.cur_blk = &b.cur_fn->new_block(lbl_rhs);
                    std::string Rv = lower_expr(*n.children[1], b);
                    b.emit(IROpcode::And, res, {Rv, "true"}, "&&", n.span.line);   // res = Rv (as bool)
                    b.emit(IROpcode::Br, "", {lbl_end});
                    b.cur_blk = &b.cur_fn->new_block(lbl_end);
                    return res;
                }
            }
            std::string L = lower_expr(*n.children[0], b);
            std::string R = lower_expr(*n.children[1], b);
            std::string r = b.new_reg();
            IROpcode op = IROpcode::Add;
            const std::string& opv = n.value;
            if (opv == "+")  op = IROpcode::Add;
            else if (opv == "-")  op = IROpcode::Sub;
            else if (opv == "*")  op = IROpcode::Mul;
            else if (opv == "/")  op = IROpcode::Div;
            else if (opv == "%")  op = IROpcode::Mod;
            else if (opv == "==") op = IROpcode::Eq;
            else if (opv == "!=") op = IROpcode::Ne;
            else if (opv == "<")  op = IROpcode::Lt;
            else if (opv == "<=") op = IROpcode::Le;
            else if (opv == ">")  op = IROpcode::Gt;
            else if (opv == ">=") op = IROpcode::Ge;
            else if (opv == "&&" || opv == "and") op = IROpcode::And;
            else if (opv == "||" || opv == "or")  op = IROpcode::Or;
            b.emit(op, r, {L, R}, opv, n.span.line);
            {
                // sized operands: the instruction computes (and wraps) in that type
                auto ot = n.attrs.find("opty");
                if (ot != n.attrs.end() && (op == IROpcode::Add || op == IROpcode::Sub || op == IROpcode::Mul ||
                                            op == IROpcode::Div || op == IROpcode::Mod))
                    b.cur_blk->instrs.back().ty = ot->second;
            }
            return r;
        }

        case NodeKind::UnaryOp: {
            if (n.children.empty()) return "%<lowering-error>";
            if (n.value == "&") {
                // Address-of a plain variable (sema enforces the
                // shape): the variable's own register, addressed.
                std::string V = lower_expr(*n.children[0], b);
                std::string r = b.new_reg();
                b.emit(IROpcode::AddrOf, r, {V}, "", n.span.line);
                return r;
            }
            if (n.value == "*") {
                // Dereference a raw pointer: a plain load, tagged
                // with the pointee type so emitters can type the
                // destination register.
                std::string V = lower_expr(*n.children[0], b);
                std::string r = b.new_reg();
                b.emit(IROpcode::Load, r, {V}, "", n.span.line);
                std::string src = fntype::strip_qualifiers(
                    resolve_expr_type(*n.children[0], b));
                if (src.compare(0, 5, "*mut ") == 0)
                    b.cur_blk->instrs.back().ty = src.substr(5);
                else if (src.compare(0, 7, "*const ") == 0)
                    b.cur_blk->instrs.back().ty = src.substr(7);
                return r;
            }
            std::string V = lower_expr(*n.children[0], b);
            std::string r = b.new_reg();
            // Every unary operator (!, -, ~) was previously lowered
            // to IROpcode::Not unconditionally — n.value (the actual
            // operator, "!" / "-" / "~") was captured in extra but
            // never consulted, so `-5.0` silently became logical-NOT
            // of 5.0 instead of numeric negation (`!(5.0)` in the
            // generated C++, which evaluates to `false`/0 — this is
            // what broke `abs(-5.0)` when the math stdlib was first
            // exercised through XIL). There's no dedicated IR opcode
            // for negation or bitwise-not, so:
            //   - "-" lowers to Sub with a literal "0" left operand
            //     (0 - x), which is exact for both integer and
            //     floating-point negation.
            //   - "~" reuses IROpcode::Not, but tagged via `extra`
            //     ("bitwise") so the C++ emitter can tell it apart
            //     from "!" and emit the bitwise operator (~) instead
            //     of the logical one (!).
            //   - "!" (the common/original case) is unchanged.
            if (n.value == "-") {
                bool float_operand = false;
                auto tit = n.attrs.find("ty");
                if (tit != n.attrs.end() &&
                    (tit->second == "float" || tit->second == "f32" || tit->second == "double"))
                    float_operand = true;
                {
                    std::string ct = resolve_expr_type(*n.children[0], b);
                    if (ct == "float" || ct == "f32" || ct == "double")
                        float_operand = true;
                }
                if (!V.empty() && V[0] == '%') {
                    auto vit = b.var_types.find(V.substr(1));
                    if (vit != b.var_types.end() &&
                        (vit->second == "float" || vit->second == "f32" || vit->second == "double"))
                        float_operand = true;
                } else if (V.find('.') != std::string::npos ||
                           V.find("@f32") != std::string::npos) {
                    float_operand = true;
                }
                if (float_operand)
                    b.emit(IROpcode::Mul, r, {"-1.0", V}, "*", n.span.line);
                else
                    b.emit(IROpcode::Sub, r, {"0", V}, "-", n.span.line);
            } else if (n.value == "~") {
                b.emit(IROpcode::Not, r, {V}, "bitwise", n.span.line);
            } else {
                b.emit(IROpcode::Not, r, {V}, n.value, n.span.line);
            }
            {
                auto t = n.attrs.find("ty");
                if (t != n.attrs.end() && (n.value == "-" || n.value == "~"))
                    b.cur_blk->instrs.back().ty = t->second;
            }
            return r;
        }

        case NodeKind::CallExpr: {
            if (n.children.empty()) return "%<lowering-error>";
            // `EnumName.Variant(args...)` (a data-carrying variant
            // construction, e.g. `Status.Error("msg")`) — the callee
            // is a MemberExpr whose own left side is a bare
            // Identifier matching a known enum name. Intercepted here
            // (before the generic callee-lowering path below) rather
            // than left to fall through MemberExpr's own enum check,
            // since MemberExpr alone can't tell "Status.Error" (used
            // here as a call target) apart from "Status.Ok" (a
            // complete, no-payload construction) — only CallExpr
            // knows whether a "(" followed, which is exactly the
            // difference between "construct with these arguments" and
            // "construct with no arguments".
            if (n.children[0]->kind == NodeKind::MemberExpr &&
                !n.children[0]->children.empty() &&
                (n.children[0]->children[0]->kind == NodeKind::Identifier ||
                 n.children[0]->children[0]->kind == NodeKind::PathExpr)) {
                auto eit = b.known_enums.find(n.children[0]->children[0]->value);
                if (eit != b.known_enums.end()) {
                    std::vector<std::string> args;
                    for (size_t i = 1; i < n.children.size(); i++) {
                        if (n.children[i]) args.push_back(lower_expr(*n.children[i], b));
                    }
                    std::string r = b.new_reg();
                    b.emit(IROpcode::Spawn, r, args,
                           qualify_enum_name(n.children[0]->children[0]->value, b) + "::" + n.children[0]->value,
                           n.span.line);
                    return r;
                }
            }
            // Realm::Enum::Variant(args...) path construction.
            if (n.children[0]->kind == NodeKind::PathExpr) {
                size_t cc = n.children[0]->value.rfind("::");
                if (cc != std::string::npos &&
                    b.known_enums.count(n.children[0]->value.substr(0, cc))) {
                    std::vector<std::string> args;
                    for (size_t i = 1; i < n.children.size(); i++) {
                        if (n.children[i]) args.push_back(lower_expr(*n.children[i], b));
                    }
                    std::string r = b.new_reg();
                    b.emit(IROpcode::Spawn, r, args, n.children[0]->value,
                           n.span.line);
                    return r;
                }
            }
            // obj.method(args...) — a real method call, distinguished
            // from ordinary field access by whether the resolved
            // "Type::method" name is a known impl method (see
            // IRBuilder::known_methods/var_types). This was
            // previously entirely unhandled: MemberExpr's generic
            // fallthrough lowered `obj.method` to a plain GEP field
            // access, which was then "called" as if it were a
            // function pointer — meaningless, and simply never worked
            // for any impl method call on this backend before this
            // fix (confirmed by testing a plain, non-generic
            // `impl Counter { increment(self) -> int {...} }` through
            // --backend=xil, which failed the same way). Lowered to
            // an ordinary Call against the mangled "Type::method"
            // function (matching how ImplDecl itself names the
            // function it lowers each method to), with the object's
            // address prepended as the first argument — implicit self
            // is a real pointer parameter in this backend's
            // lowering (unlike the AST transpiler's reference-based
            // `auto& self = *this`), so &obj is what the method
            // signature actually expects.
            if (n.children[0]->kind == NodeKind::MemberExpr &&
                !n.children[0]->children.empty()) {
                auto& obj_node = n.children[0]->children[0];
                std::string method_name = n.children[0]->value;
                // resolve_expr_type recurses through MemberExpr chains
                // (obj.field.method()), not just a bare Identifier or
                // inline SpawnExpr — this is what makes a real impl
                // method or a Vec/Map/Set method reachable through a
                // struct field (e.g. `b.items.push(x)`, or a genuine
                // `h.c.increment()` impl-method call), which previously
                // fell through to meaningless field-access-then-call
                // lowering on both fronts (confirmed by testing both
                // shapes independently before this fix).
                std::string obj_type = resolve_expr_type(*obj_node, b);
                if (!obj_type.empty() &&
                    b.known_methods.count(obj_type + "::" + method_name)) {
                    std::string obj_ptr;
                    if (obj_node->kind == NodeKind::MemberExpr &&
                        !obj_node->children.empty() && obj_node->children[0]) {
                        // obj_node itself is a field access (e.g. `c`
                        // in `h.c.increment()`) — take the address of
                        // the real field directly via GEPAddr, rather
                        // than lower_expr+AddrOf, which would take the
                        // address of a throwaway value-copy instead
                        // (see GEPAddr's own comment in ir.hpp for why
                        // this matters: a mutating method call through
                        // this path would otherwise silently mutate
                        // the copy, not the original field).
                        std::string base_reg = lower_place_base(*obj_node->children[0], b);
                        obj_ptr = b.new_reg();
                        b.emit(IROpcode::GEPAddr, obj_ptr, {base_reg}, obj_node->value, n.span.line);
                    } else if (is_receiver_self(*obj_node, b)) {
                        // Inside a method, `self` IS the receiver pointer (XIL's
                        // implicit-self is a genuine pointer parameter). Taking
                        // its address would pass a `T**` where the callee wants
                        // `T*` — so a method calling another method on `self`
                        // (`self.log(...)` from a default method, the most
                        // ordinary use of nexus default methods) did not compile.
                        obj_ptr = "%self";
                    } else if (obj_node->kind == NodeKind::CallExpr) {
                        // Receiver is a call result: value semantics
                        // say the method mutates a COPY (v.get(0).bump()
                        // must not mutate the element in v — the C++
                        // backends copy on get). Some lowerings hand
                        // back an aliasing register for a call result
                        // (native $coll get), so store into a fresh
                        // slot first: Store clones aggregates, giving
                        // every backend the same copy.
                        std::string obj_reg = lower_expr(*obj_node, b);
                        std::string tmp = b.new_reg();
                        b.emit(IROpcode::Alloca, tmp, {}, obj_type, n.span.line);
                        b.emit(IROpcode::Store, "", {obj_reg, tmp},
                               "method_receiver_copy", n.span.line);
                        obj_ptr = b.new_reg();
                        b.emit(IROpcode::AddrOf, obj_ptr, {tmp}, "", n.span.line);
                    } else {
                        std::string obj_reg = lower_expr(*obj_node, b);
                        obj_ptr = b.new_reg();
                        b.emit(IROpcode::AddrOf, obj_ptr, {obj_reg}, "", n.span.line);
                    }
                    std::vector<std::string> args = {obj_ptr};
                    for (size_t i = 1; i < n.children.size(); i++) {
                        if (n.children[i]) args.push_back(lower_expr(*n.children[i], b));
                    }
                    std::string r = b.new_reg();
                    b.emit(IROpcode::Call, r, args, obj_type + "::" + method_name, n.span.line);
                    return r;
                }
                // obj.method(args...) where obj's tracked type is a
                // builtin Vec<T>/Map<K,V>/Set<T> collection (see
                // monomorphize.cpp's instantiate_generic_type — these
                // stay bracket-structured, e.g. "Vec<int>", rather than
                // being flat-mangled like a real user generic). No
                // "Type::method" free function exists for these (no
                // ForgeDecl/impl was ever generated — see Part -6/-7 of
                // XIL_RESTORE_STATUS.md), so this can't go through
                // known_methods above. Instead, tag the Call's extra
                // with a "$coll:" marker the emitter recognizes
                // specially (see transpiler.cpp) and emits as a genuine
                // C++ member-call (obj.push_back(x), obj.at(k), ...)
                // rather than a free-function call. "$" can never
                // collide with a real "Type::method" name — the lexer
                // never produces an identifier starting with "$" (see
                // lexer.cpp's lex_word: only alpha/'_' start a word),
                // so this marker is unambiguous. The object itself
                // (not &object — unlike the real-method-call case
                // above, since std::vector/map/set methods are called
                // on the value/reference directly, with no XIL-style
                // pointer-self convention to match) is operands[0],
                // followed by the call's own arguments.
                if (!obj_type.empty() &&
                    (obj_type.compare(0, 4, "Vec<") == 0 ||
                     obj_type.compare(0, 4, "Map<") == 0 ||
                     obj_type.compare(0, 4, "Set<") == 0)) {
                    std::string obj_reg;
                    bool obj_is_ptr = false;
                    if (obj_node->kind == NodeKind::MemberExpr &&
                        !obj_node->children.empty() && obj_node->children[0]) {
                        // Same copy problem as the real-impl-method
                        // case above: obj_node is itself a field
                        // access (e.g. `items` in `b.items.push(x)`),
                        // so lower_expr(*obj_node, b) would GEP-copy
                        // the field into a throwaway register and
                        // push/set/etc. would mutate the copy, not the
                        // real field. Use GEPAddr for the pointer
                        // instead — operands[0] stays a plain register
                        // reference (never itself prefixed/decorated,
                        // so every other operands[0] consumer —
                        // infer_operand_type, used_as_operand tracking,
                        // etc. — keeps working unmodified); the
                        // "$collptr:" extra prefix (vs. plain
                        // "$coll:") tells the emitter this particular
                        // operands[0] is a pointer needing "*"/"->"
                        // dereference, matching how GEP's own is_ptr
                        // detection already distinguishes pointer vs.
                        // value receivers elsewhere in this file.
                        std::string base_reg = lower_place_base(*obj_node->children[0], b);
                        obj_reg = b.new_reg();
                        b.emit(IROpcode::GEPAddr, obj_reg, {base_reg}, obj_node->value, n.span.line);
                        obj_is_ptr = true;
                    } else if (obj_node->kind == NodeKind::CallExpr ||
                               obj_node->kind == NodeKind::IndexExpr) {
                        // Receiver is a call/index result: value
                        // semantics say the method mutates a COPY
                        // (m.get(k).push(x) must not mutate the
                        // stored Vec — the C++ backends copy on
                        // get). Native $coll get hands back an
                        // aliasing register, so store into a fresh
                        // slot first: Store clones aggregates,
                        // giving every backend the same copy (the
                        // impl-method receiver above does the same).
                        std::string src_reg = lower_expr(*obj_node, b);
                        obj_reg = b.new_reg();
                        b.emit(IROpcode::Alloca, obj_reg, {}, obj_type, n.span.line);
                        b.emit(IROpcode::Store, "", {src_reg, obj_reg},
                               "method_receiver_copy", n.span.line);
                    } else {
                        obj_reg = lower_expr(*obj_node, b);
                    }
                    std::vector<std::string> args = {obj_reg};
                    for (size_t i = 1; i < n.children.size(); i++) {
                        if (n.children[i]) args.push_back(lower_expr(*n.children[i], b));
                    }
                    std::string r = b.new_reg();
                    // ty carries the receiver type: proof-based
                    // bounds-check elimination (below) may only
                    // rewrite Vec get/at, never Map/Set get.
                    b.emit(IROpcode::Call, r, args,
                           (obj_is_ptr ? "$collptr:" : "$coll:") + method_name,
                           n.span.line).ty =
                        fntype::strip_qualifiers(obj_type);
                    return r;
                }
            }
            // Call through a closure value: `f(x)` where f's type
            // is `pulse(...) -> ...` (a local/parameter/field/Vec
            // element/call result/immediate lambda). Checked after
            // the method/collection dispatch above, so a real
            // method wins over a same-named closure field exactly
            // as sema resolves it, and before the generic named-
            // pulse call below, so a local closure shadows a pulse
            // of the same name.
            {
                std::string callee_type = resolve_expr_type(*n.children[0], b);
                if (fntype::is_fn_type(callee_type)) {
                    std::string callee_reg = lower_expr(*n.children[0], b);
                    std::vector<std::string> args = {callee_reg};
                    for (size_t i = 1; i < n.children.size(); i++) {
                        if (n.children[i]) args.push_back(lower_expr(*n.children[i], b));
                    }
                    std::string r = b.new_reg();
                    b.emit(IROpcode::CallClosure, r, args,
                           fntype::canonical(callee_type), n.span.line);
                    return r;
                }
            }
            std::string fn = lower_expr(*n.children[0], b);
            // A plain identifier callee (the common case, e.g. `mul(6,7)`)
            // lowers through the generic Identifier rule, which prefixes
            // every identifier with "%" for use as an SSA-style value
            // reference (e.g. "%mul"). That's correct for a value being
            // loaded, but a Call's `extra` field holds the callee as a
            // literal function *name* to be emitted directly as a C++
            // call target — so the "%" must be stripped here, or the
            // emitter would happily accept the non-empty string and
            // produce invalid C++ like `%mul(6, 7)`. Same applies to a
            // qualified realm call (`Geometry::length_sq(v)`), which
            // lowers through PathExpr using that same "%"-prefixed
            // convention — the function's real (mangled) name is
            // "Geometry::length_sq" (matching how RealmDecl lowering
            // qualifies the declaration), so this must be stripped
            // here too, not left as-is.
            if ((n.children[0]->kind == NodeKind::Identifier ||
                 n.children[0]->kind == NodeKind::PathExpr) &&
                !fn.empty() && fn[0] == '%') {
                fn = fn.substr(1);
            }
            // Unqualified call inside a realm resolves to that
            // realm's own member: the enclosing pulse's name is
            // already qualified (`Geo::via_unqualified`), so try
            // its realm prefix (innermost outward) before the
            // bare name. Same-named members in other realms are
            // distinct pulses and must not be called by mistake.
            if (n.children[0]->kind == NodeKind::Identifier &&
                fn.find("::") == std::string::npos) {
                for (auto& prefix : b.realm_prefixes_here()) {
                    std::string candidate = prefix + "::" + fn;
                    if (b.known_fns.count(candidate)) { fn = candidate; break; }
                }
            }
            std::vector<std::string> args;
            for (size_t i = 1; i < n.children.size(); i++) {
                if (n.children[i]) args.push_back(lower_expr(*n.children[i], b));
            }
            std::string r = b.new_reg();
            b.emit(IROpcode::Call, r, args, fn, n.span.line);
            return r;
        }

        case NodeKind::MemberExpr: {
            if (n.children.empty()) return "%" + n.value;
            // `EnumName.Variant` (no payload, e.g. `Status.Ok`) is
            // enum-variant construction, not struct field access —
            // recognized by checking whether the left side is a bare
            // Identifier matching a name collected by known_enums
            // (see the collect_enums pre-pass in lower_to_ir). Without
            // this check, `Status.Ok` previously lowered as a GEP
            // treating "Status" as an object instance with a field
            // named "Ok", which is meaningless (Status is a type, not
            // a value) and would never have produced working code —
            // enum support had no representation anywhere before this.
            if (n.children[0]->kind == NodeKind::Identifier ||
                n.children[0]->kind == NodeKind::PathExpr) {
                auto eit = b.known_enums.find(n.children[0]->value);
                if (eit != b.known_enums.end()) {
                    std::string r = b.new_reg();
                    b.emit(IROpcode::Spawn, r, {},
                           qualify_enum_name(n.children[0]->value, b) + "::" + n.value, n.span.line);
                    return r;
                }
            }
            std::string obj = lower_place_base(*n.children[0], b);
            std::string r   = b.new_reg();
            b.emit(IROpcode::GEP, r, {obj}, n.value, n.span.line);
            return r;
        }

        case NodeKind::IndexExpr: {
            // `v[i]` is exactly `v.get(i)`: lowered as the builtin
            // $coll:get call the emitter already handles (with the
            // same bounds-checked emission as .get). Previously
            // IndexExpr had no case here at all and produced an
            // 'undef' register — a generated-C++ compile error —
            // while the other backends silently returned defaults.
            // A non-Vec receiver is rejected by sema (XP2059) before
            // lowering when its type is known there; if a known
            // non-Vec type still reaches lowering, fail with the same
            // clear message instead of an 'undef' placeholder register
            // that surfaces as a generated-C++ compile error.
            if (n.children.size() < 2) return "%<lowering-error>";
            std::string obj_type = resolve_expr_type(*n.children[0], b);
            std::string bare_obj = fntype::strip_qualifiers(obj_type);
            if (bare_obj == "f32x4" || bare_obj == "f64x2" ||
                bare_obj == "i32x4" || bare_obj == "i64x2") {
                // SIMD lane read. The IR backends reject extended
                // numeric types at the interface guard; this lowering
                // exists so the shared pipeline (which always lowers)
                // never throws on a program the transpiler accepts.
                std::string obj_reg = lower_expr(*n.children[0], b);
                std::string idx_reg = lower_expr(*n.children[1], b);
                std::string r = b.new_reg();
                b.emit(IROpcode::Call, r, {obj_reg, idx_reg}, "$simd:lane",
                       n.span.line).ty = bare_obj;
                return r;
            }
            if (obj_type.compare(0, 4, "Vec<") != 0) {
                if (!obj_type.empty() && obj_type != "auto")
                    throw std::runtime_error("[] indexing is only supported on Vec "
                                             "and SIMD lane vectors (use .get(i) / .lane(i)); "
                                             "for str use byte_at/char_at/slice");
                return "%<lowering-error>";
            }
            auto& obj_node = n.children[0];
            std::string obj_reg;
            bool obj_is_ptr = false;
            if (obj_node->kind == NodeKind::MemberExpr &&
                !obj_node->children.empty() && obj_node->children[0]) {
                // Field receiver (b.items[i]): address the real field,
                // exactly as the $coll method-call case above does.
                std::string base_reg = lower_place_base(*obj_node->children[0], b);
                obj_reg = b.new_reg();
                b.emit(IROpcode::GEPAddr, obj_reg, {base_reg}, obj_node->value, n.span.line);
                obj_is_ptr = true;
            } else {
                obj_reg = lower_expr(*obj_node, b);
            }
            std::string idx_reg = lower_expr(*n.children[1], b);
            std::string r = b.new_reg();
            b.emit(IROpcode::Call, r, {obj_reg, idx_reg},
                   (obj_is_ptr ? "$collptr:" : "$coll:") + std::string("get"),
                   n.span.line).ty = fntype::strip_qualifiers(obj_type);
            return r;
        }

        case NodeKind::PipelineExpr: {
            if (n.children.size() < 2) return "%<lowering-error>";
            std::string lhs = lower_expr(*n.children[0], b);
            // `x |> f` where f is a closure value (or a named pulse
            // used as one): a closure call with x as the argument.
            std::string target_type = resolve_expr_type(*n.children[1], b);
            if (fntype::is_fn_type(target_type)) {
                std::string callee_reg = lower_expr(*n.children[1], b);
                std::string r = b.new_reg();
                b.emit(IROpcode::CallClosure, r, {callee_reg, lhs},
                       fntype::canonical(target_type), n.span.line);
                return r;
            }
            std::string fn  = lower_expr(*n.children[1], b);
            // Same callee-name issue as CallExpr: a bare identifier
            // pipeline target (`x |> mul`) must not carry the "%" SSA
            // reference prefix into Call.extra.
            if ((n.children[1]->kind == NodeKind::Identifier ||
                 n.children[1]->kind == NodeKind::PathExpr) &&
                !fn.empty() && fn[0] == '%') {
                fn = fn.substr(1);
            }
            std::string r   = b.new_reg();
            b.emit(IROpcode::Call, r, {lhs}, fn, n.span.line);
            return r;
        }

        case NodeKind::LambdaExpr:
            return lower_lambda(n, b);

        case NodeKind::ProcExpr: {
            std::string cmd = n.children.empty() ? "" :
                              lower_expr(*n.children[0], b);
            std::string r = b.new_reg();
            b.emit(IROpcode::Proc, r, {cmd}, "", n.span.line);
            return r;
        }

        case NodeKind::EnvExpr: {
            std::string r = b.new_reg();
            b.emit(IROpcode::Env, r, {}, n.value, n.span.line);
            return r;
        }

        case NodeKind::AwaitExpr: {
            if (n.children.empty()) return "%<lowering-error>";
            std::string fut = lower_expr(*n.children[0], b);
            std::string r   = b.new_reg();
            b.emit(IROpcode::Await, r, {fut}, "", n.span.line);
            return r;
        }

        case NodeKind::AssignExpr: {
            if (n.children.size() < 2) return "%<lowering-error>";
            const ASTNode& lhs_node = *n.children[0];
            const std::string& op = n.value;   // "=", "+=", ...
            const bool compound = op.size() >= 2 && op.back() == '=' && op != "==";
            const std::string base_op = compound ? op.substr(0, 1) : "";
            auto compound_binary = [&](const std::string& cur,
                                       const std::string& rhs) {
                // `x op= v` as a binary op + plain store, so the
                // assignment's VALUE is the new value (the old
                // Store-with-operator form returned the rhs, and
                // had no spelling at all for a flux global, which
                // has no C++ operator+=). Sized operands wrap via
                // the instruction's `ty`, exactly as BinaryOp does.
                std::string binop = base_op;
                if (op == "<<=") binop = "<<";
                if (op == ">>=") binop = ">>";
                IROpcode iop = IROpcode::Add;
                if (binop == "-") iop = IROpcode::Sub;
                else if (binop == "*") iop = IROpcode::Mul;
                else if (binop == "/") iop = IROpcode::Div;
                else if (binop == "%") iop = IROpcode::Mod;
                std::string r = b.new_reg();
                b.emit(iop, r, {cur, rhs}, binop, n.span.line);
                auto ot = n.attrs.find("opty");
                if (ot != n.attrs.end()) b.cur_blk->instrs.back().ty = ot->second;
                return r;
            };
            // String append fast path: `s += rhs` and
            // `s = s + rhs` (pure rhs) lower to a Store tagged
            // "str_append" (or a $str_append_at call for a Vec
            // element), which each backend emits as an in-place
            // append with geometric capacity growth instead of a
            // whole-string copy: the C++ backend as `s += rhs`,
            // the native backend as xprt_str_append_assign. Sound
            // because str copies are independent buffers on every
            // backend and the target is exactly the left
            // operand's slot. The purity restriction on the
            // `s = s + rhs` spelling matches the LLVM backend:
            // the general form reads s before evaluating rhs.
            auto pure_expr = [](const ASTNode& e, auto&& self) -> bool {
                if (e.kind == NodeKind::CallExpr ||
                    e.kind == NodeKind::AssignExpr ||
                    e.kind == NodeKind::ProcExpr ||
                    e.kind == NodeKind::AwaitExpr)
                    return false;
                for (auto& c : e.children)
                    if (c && !self(*c, self)) return false;
                return true;
            };
            auto same_place = [](const ASTNode& a, const ASTNode& b,
                                 auto&& self) -> bool {
                if (a.kind != b.kind) return false;
                if (a.kind == NodeKind::Identifier)
                    return a.value == b.value;
                if (a.kind == NodeKind::MemberExpr)
                    return a.value == b.value &&
                           a.children.size() == 1 && b.children.size() == 1 &&
                           a.children[0] && b.children[0] &&
                           self(*a.children[0], *b.children[0], self);
                if (a.kind == NodeKind::IndexExpr)
                    return a.children.size() == 2 && b.children.size() == 2 &&
                           a.children[0] && b.children[0] &&
                           a.children[1] && b.children[1] &&
                           self(*a.children[0], *b.children[0], self) &&
                           a.children[1]->kind == b.children[1]->kind &&
                           a.children[1]->value == b.children[1]->value &&
                           (a.children[1]->kind == NodeKind::Identifier ||
                            a.children[1]->kind == NodeKind::IntLit);
                return false;
            };
            const ASTNode* append_rhs_node = nullptr;
            if (op == "+=") {
                append_rhs_node = n.children[1].get();
            } else if (op == "=") {
                const ASTNode& r = *n.children[1];
                if (r.kind == NodeKind::BinaryOp && r.value == "+" &&
                    r.children.size() == 2 && r.children[0] &&
                    r.children[1] &&
                    same_place(lhs_node, *r.children[0], same_place) &&
                    pure_expr(*r.children[1], pure_expr))
                    append_rhs_node = r.children[1].get();
            }
            // `v[i] = x` / `v[i] op= x`: write through $coll:set.
            // The old path lowered the lhs IndexExpr to a $coll:get
            // copy and Stored into that temporary, silently losing
            // the write on this backend.
            if (lhs_node.kind == NodeKind::IndexExpr &&
                lhs_node.children.size() >= 2 && lhs_node.children[0] &&
                lhs_node.children[1]) {
                std::string obj_type = resolve_expr_type(*lhs_node.children[0], b);
                std::string bare_obj = fntype::strip_qualifiers(obj_type);
                if (bare_obj == "f32x4" || bare_obj == "f64x2" ||
                    bare_obj == "i32x4" || bare_obj == "i64x2") {
                    // SIMD lane write: with_lane + store back to the
                    // receiver place (see the lane-read case above).
                    std::string rhs = lower_expr(*n.children[1], b);
                    std::string obj_reg = lower_expr(*lhs_node.children[0], b);
                    std::string idx_reg = lower_expr(*lhs_node.children[1], b);
                    std::string value = rhs;
                    if (compound) {
                        std::string cur = b.new_reg();
                        b.emit(IROpcode::Call, cur, {obj_reg, idx_reg},
                               "$simd:lane", n.span.line).ty = bare_obj;
                        value = compound_binary(cur, rhs);
                    }
                    std::string nv = b.new_reg();
                    b.emit(IROpcode::Call, nv, {obj_reg, idx_reg, value},
                           "$simd:with_lane", n.span.line).ty = bare_obj;
                    std::string place = lower_place_base(*lhs_node.children[0], b);
                    b.emit(IROpcode::Store, "", {nv, place}, "", n.span.line);
                    return value;
                }
                if (bare_obj.compare(0, 4, "Vec<") != 0)
                    throw std::runtime_error(
                        "[] assignment is only supported on Vec and SIMD "
                        "lane vectors (use .set(i, x) / .with_lane(i, x))");
                std::string elem_type = fntype::strip_qualifiers(
                    resolve_expr_type(lhs_node, b));
                bool str_append = append_rhs_node &&
                    (elem_type == "str" || elem_type == "string");
                std::string rhs = lower_expr(
                    str_append ? *append_rhs_node : *n.children[1], b);
                auto& obj_node = lhs_node.children[0];
                std::string obj_reg;
                bool obj_is_ptr = false;
                if (obj_node->kind == NodeKind::MemberExpr &&
                    !obj_node->children.empty() && obj_node->children[0]) {
                    std::string base_reg = lower_place_base(*obj_node->children[0], b);
                    obj_reg = b.new_reg();
                    b.emit(IROpcode::GEPAddr, obj_reg, {base_reg},
                           obj_node->value, n.span.line);
                    obj_is_ptr = true;
                } else {
                    obj_reg = lower_expr(*obj_node, b);
                }
                std::string idx_reg = lower_expr(*lhs_node.children[1], b);
                if (str_append) {
                    std::string r = b.new_reg();
                    b.emit(IROpcode::Call, r, {obj_reg, idx_reg, rhs},
                           obj_is_ptr ? "$str_append_at_ptr"
                                      : "$str_append_at",
                           n.span.line);
                    return r;
                }
                std::string value = rhs;
                if (compound) {
                    std::string cur = b.new_reg();
                    b.emit(IROpcode::Call, cur, {obj_reg, idx_reg},
                           (obj_is_ptr ? "$collptr:" : "$coll:") +
                               std::string("get"), n.span.line).ty =
                        fntype::strip_qualifiers(obj_type);
                    value = compound_binary(cur, rhs);
                }
                std::string r = b.new_reg();
                b.emit(IROpcode::Call, r, {obj_reg, idx_reg, value},
                       (obj_is_ptr ? "$collptr:" : "$coll:") +
                           std::string("set"), n.span.line);
                return r;
            }
            {
                std::string lhs_type = fntype::strip_qualifiers(
                    resolve_expr_type(lhs_node, b));
                if (append_rhs_node &&
                    (lhs_type == "str" || lhs_type == "string") &&
                    (lhs_node.kind == NodeKind::Identifier ||
                     lhs_node.kind == NodeKind::MemberExpr)) {
                    std::string rhs = lower_expr(*append_rhs_node, b);
                    std::string lhs = lower_expr(lhs_node, b);
                    b.emit(IROpcode::Store, "", {rhs, lhs},
                           "str_append", n.span.line);
                    return lhs;
                }
            }
            std::string rhs = lower_expr(*n.children[1], b);
            // `self = value` writes through the receiver pointer:
            // the destination is the %self place, not the loaded
            // snapshot a value use of bare `self` produces.
            std::string lhs = lower_place_base(lhs_node, b);
            if (compound) {
                std::string value = compound_binary(lhs, rhs);
                b.emit(IROpcode::Store, "", {value, lhs}, "", n.span.line);
                return value;
            }
            b.emit(IROpcode::Store, "", {rhs, lhs}, "", n.span.line);
            return rhs;
        }

        case NodeKind::CastExpr: {
            // cast(x, T): a call of the pseudo-function `$cast`; the emitter picks
            // the conversion from the SOURCE type (sign/zero-extend, float -> int
            // saturates) and the target `ty`. Previously fell to a placeholder register.
            if (n.children.empty()) return "%<lowering-error>";
            std::string V = lower_expr(*n.children[0], b);
            std::string r = b.new_reg();
            b.emit(IROpcode::Call, r, {V}, "$cast", n.span.line);
            auto& ins = b.cur_blk->instrs.back();
            ins.ty = n.extra;
            auto f = n.attrs.find("from");
            if (f != n.attrs.end()) ins.from_ty = f->second;
            return r;
        }

        case NodeKind::SpawnExpr: {
            // Previously fell through to the default case and lowered
            // to the literal placeholder register name — struct
            // construction had no XIL representation at all.
            //
            // Lowering strategy (mirrors the AST transpiler's model):
            //   1. allocate a temporary struct register, tagged with
            //      the concrete type name so later GEP/type-inference
            //      passes know what it is;
            //   2. for each field initializer, compute the value and
            //      store it into a GEP'd member of the temp register;
            //   3. yield the temp register as the expression result.
            std::string r = b.new_reg();
            // `extra` on the Alloca carries the concrete struct type
            // name (e.g. "Result", "AppConfig") so the C++ emitter's
            // pre-declaration pass can size/type this register
            // correctly instead of defaulting to int via bare `auto`.
            std::string spawn_type = b.qualify_type_here(n.value);
            b.emit(IROpcode::Alloca, r, {}, "struct:" + spawn_type, n.span.line);
            for (auto& child : n.children) {
                if (!child) continue;
                std::string fname = child->attrs.count("field")
                                   ? child->attrs.at("field") : "";
                std::string val = lower_expr(*child, b);
                std::string field_reg = b.new_reg();
                b.emit(IROpcode::GEP, field_reg, {r}, fname, child->span.line);
                b.emit(IROpcode::Store, "", {val, field_reg}, fname, child->span.line);
            }
            // Fields the spawn did not mention take their declared default.
            auto ord = b.known_struct_field_order.find(spawn_type);
            if (ord != b.known_struct_field_order.end()) {
                std::unordered_set<std::string> given;
                for (auto& child : n.children)
                    if (child && child->attrs.count("field")) given.insert(child->attrs.at("field"));
                for (auto& fname : ord->second) {
                    if (given.count(fname)) continue;
                    auto dit = b.known_struct_defaults.find(spawn_type + "::" + fname);
                    if (dit == b.known_struct_defaults.end()) continue;
                    // The default was written in the forge's scope,
                    // not the spawn site's: lower it isolated from
                    // spawn-site locals/parameters/captures, with
                    // bare names resolving against the forge's
                    // realm. Without this, `shadow counter = 999`
                    // at the spawn site leaked into a default
                    // closure (snapshot-capturing the local) and
                    // into plain default reads, while the
                    // transpiler's struct-scope initializer reads
                    // the live global.
                    auto saved_aliases = b.binding_aliases;
                    auto saved_var_types = b.var_types;
                    auto saved_live = b.live_global_aliases;
                    auto saved_frames = b.scope_frames;
                    bool saved_isolation = b.name_isolation;
                    std::string saved_realm = b.isolated_realm;
                    bool saved_self_ptr = b.self_is_ptr;
                    b.binding_aliases.clear();
                    b.var_types.clear();
                    b.live_global_aliases.clear();
                    b.scope_frames.clear();
                    b.name_isolation = true;
                    auto rit = b.known_struct_default_realms.find(
                        spawn_type + "::" + fname);
                    b.isolated_realm = rit != b.known_struct_default_realms.end()
                        ? rit->second
                        : IRBuilder::realm_prefix_of(spawn_type);
                    b.self_is_ptr = false;
                    std::string val = lower_expr(*dit->second, b);
                    b.binding_aliases = std::move(saved_aliases);
                    b.var_types = std::move(saved_var_types);
                    b.live_global_aliases = std::move(saved_live);
                    b.scope_frames = std::move(saved_frames);
                    b.name_isolation = saved_isolation;
                    b.isolated_realm = std::move(saved_realm);
                    b.self_is_ptr = saved_self_ptr;
                    std::string field_reg = b.new_reg();
                    b.emit(IROpcode::GEP, field_reg, {r}, fname, n.span.line);
                    b.emit(IROpcode::Store, "", {val, field_reg}, fname, n.span.line);
                }
            }
            return r;
        }

        case NodeKind::TupleExpr: {
            // (e0, e1, ...) — construct via IROpcode::Spawn tagged
            // "tuple" (distinct from the "EnumName::Variant" and
            // "struct:TypeName" uses of the same opcode elsewhere in
            // this file — Spawn is a general "construct a value via
            // means other than a plain literal/arithmetic op"
            // opcode, disambiguated by its extra string's prefix).
            // Unlike SpawnExpr, a tuple's element types aren't named
            // anywhere in the source (no field names, no declared
            // struct) — they're inferred purely from each operand's
            // own value, the same way the C++ emitter already infers
            // types for Add/arithmetic results from their operands.
            // Passing every element as a Spawn operand (rather than
            // the Alloca+GEP+Store-per-field pattern SpawnExpr uses)
            // keeps this a single instruction the emitter can turn
            // directly into `std::make_tuple(e0, e1, ...)`.
            std::vector<std::string> elems;
            for (auto& child : n.children) {
                if (child) elems.push_back(lower_expr(*child, b));
            }
            std::string r = b.new_reg();
            b.emit(IROpcode::Spawn, r, elems, "tuple", n.span.line);
            return r;
        }

        default:
            return "%<lowering-undef>";
    }
}

// ── Statement lowering ────────────────────────────────────────
// XPhage type of an initializer expression, for tracking a declared
// variable's type (so `atom f = make_adder(5); f(1)` and
// `atom ks = m.keys(); ks.len()` dispatch correctly). This is just
// resolve_expr_type, which now covers calls, methods, collections,
// closures and propagation uniformly.
std::string init_type_of(const ASTNode& e, const IRBuilder& b) {
    return resolve_expr_type(e, const_cast<IRBuilder&>(b));
}

void lower_stmt(const ASTNode& n, IRBuilder& b);

void lower_block(const ASTNode& blk, IRBuilder& b) {
    b.push_scope();
    for (auto& child : blk.children) {
        if (child) lower_stmt(*child, b);
    }
    b.pop_scope();
}

// Inline every finally copy an exit crosses, innermost first,
// interleaved with the capsule exits it crosses in the same
// order: capsules entered inside a vortex exit before its
// finally copy runs, capsules entered outside it exit after.
// `min_loop_depth` selects the crossed finally blocks: 0 for
// return/`?` (all of them), loop_stack.size() for break/
// continue (only those entered inside the target loop).
// `capsule_target` is the capsule depth the exit lands at.
// Each copy is lowered with the name-resolution snapshot taken
// at vortex entry, so it sees the enclosing scope exactly as
// the fallthrough copy does. The builder state is restored
// afterwards: the exit is one alternative path, and lowering
// of the enclosing statement continues on the others.
void lower_finally_exits(IRBuilder& b, size_t min_loop_depth,
                         int capsule_target, uint32_t line) {
    int capsule_here = b.capsule_depth;
    auto emit_capsules_to = [&](int to_depth) {
        for (int d = capsule_here; d > to_depth; d--)
            b.emit(IROpcode::CapsuleExit, "", {}, "", line);
        if (capsule_here > to_depth) capsule_here = to_depth;
    };
    // Copy the crossed entries: lowering a copy can push/pop the
    // live stack (a nested vortex inside the finally block).
    std::vector<IRBuilder::FinallyCtx> crossed;
    for (auto& ctx : b.finally_stack)
        if (ctx.loop_depth >= min_loop_depth) crossed.push_back(ctx);
    for (auto it = crossed.rbegin(); it != crossed.rend(); ++it) {
        emit_capsules_to(std::max(it->capsule_depth, capsule_target));
        auto saved_var_types = b.var_types;
        auto saved_aliases = b.binding_aliases;
        auto saved_live = b.live_global_aliases;
        auto saved_frames = b.scope_frames;
        auto saved_finally = b.finally_stack;
        int saved_capsule_depth = b.capsule_depth;
        b.var_types = it->var_types;
        b.binding_aliases = it->binding_aliases;
        b.live_global_aliases = it->live_global_aliases;
        b.scope_frames = it->scope_frames;
        // Transfers inside the copy belong to the copy: sema
        // (XP2079) already rejected any that would escape it, so
        // the outer entries must not be inlined again from here.
        b.finally_stack.clear();
        b.capsule_depth = it->capsule_depth;
        lower_block(*it->block, b);
        b.var_types = std::move(saved_var_types);
        b.binding_aliases = std::move(saved_aliases);
        b.live_global_aliases = std::move(saved_live);
        b.scope_frames = std::move(saved_frames);
        b.finally_stack = std::move(saved_finally);
        b.capsule_depth = saved_capsule_depth;
    }
    emit_capsules_to(capsule_target);
}

void lower_stmt(const ASTNode& n, IRBuilder& b) {
    switch (n.kind) {
        case NodeKind::AtomDecl:
        case NodeKind::ShadowDecl:
        case NodeKind::ConstDecl: {
            // The initializer is lowered BEFORE the new binding is
            // declared, so `shadow n = n + 1` (and a closure
            // capturing an outer `n`) reads the outer n.
            std::string type = b.qualify_type_here(n.extra);
            if (type.empty() && !n.children.empty() && n.children[0]) {
                if (n.children[0]->kind == NodeKind::SpawnExpr)
                    type = b.qualify_type_here(n.children[0]->value);
                else
                    type = init_type_of(*n.children[0], b);
            }
            std::string val;
            bool has_init = !n.children.empty() && n.children[0];
            if (has_init) val = lower_expr(*n.children[0], b);
            std::string uniq = b.declare_local(
                n.value, fntype::strip_qualifiers(type));
            std::string r = "%" + uniq;
            b.emit(IROpcode::Alloca, r, {}, type, n.span.line);
            if (has_init)
                b.emit(IROpcode::Store, "", {val, r}, n.value, n.span.line);
            break;
        }

        case NodeKind::TupleDestructure: {
            // atom (lo, hi) = min_max(numbers) — children[0..n-2] are
            // the bound Identifier names, children[n-1] is the
            // initializer. Evaluate the initializer once into a temp
            // register, then Alloca+GEP+Store each bound name (a
            // unique IR name per binding, like every local) from the
            // corresponding tuple element.
            if (n.children.empty()) break;
            size_t init_idx = n.children.size() - 1;
            std::string init_type = init_type_of(*n.children[init_idx], b);
            std::vector<std::string> elem_types;
            if (init_type.size() >= 2 && init_type.front() == '(' &&
                init_type.back() == ')')
                elem_types = fntype::split_top_level(
                    init_type.substr(1, init_type.size() - 2));
            std::string tuple_val = lower_expr(*n.children[init_idx], b);
            std::string tmp = b.new_reg();
            b.emit(IROpcode::Alloca, tmp, {}, init_type, n.span.line);
            b.emit(IROpcode::Store, "", {tuple_val, tmp},
                   "tuple_destructure_init", n.span.line);
            for (size_t i = 0; i < init_idx; i++) {
                if (!n.children[i]) continue;
                const std::string& bound_name = n.children[i]->value;
                std::string et = i < elem_types.size() ? elem_types[i] : "";
                std::string uniq = b.declare_local(bound_name, et);
                std::string r = "%" + uniq;
                b.emit(IROpcode::Alloca, r, {}, et, n.span.line);
                std::string elem = b.new_reg();
                b.emit(IROpcode::GEP, elem, {tmp}, std::to_string(i),
                       n.span.line);
                b.emit(IROpcode::Store, "", {elem, r}, bound_name,
                       n.span.line);
            }
            break;
        }

        case NodeKind::FluxDecl: {
            // Flux<T> in statement position: alloca + store + mark
            // reactive. (Top-level flux is an IRGlobal; see
            // lower_top.) The initializer reads the outer binding
            // of the same name, if any, before this one is declared.
            std::string val;
            bool has_init = !n.children.empty() && n.children[0];
            if (has_init) val = lower_expr(*n.children[0], b);
            std::string ftype = b.qualify_type_here(n.extra);
            std::string uniq = b.declare_local(
                n.value, fntype::strip_qualifiers(ftype));
            std::string r = "%" + uniq;
            b.emit(IROpcode::Alloca, r, {}, "flux:" + ftype, n.span.line);
            if (has_init)
                b.emit(IROpcode::Store, "", {val, r}, "flux_init", n.span.line);
            break;
        }

        case NodeKind::BeamStmt: {
            std::string val = n.children.empty() ? "\"\"" :
                              lower_expr(*n.children[0], b);
            b.emit(IROpcode::Beam, "", {val}, "", n.span.line);
            break;
        }

        case NodeKind::BypassStmt: {
            std::string cmd = n.children.empty() ? "\"\"" :
                              lower_expr(*n.children[0], b);
            b.emit(IROpcode::Bypass, "", {cmd}, "", n.span.line);
            break;
        }

        case NodeKind::ReturnStmt: {
            // The return value is evaluated first, then the
            // finally copies run, then the return — a finally
            // block that mutates the returned variable does not
            // change the value already computed.
            std::string val = n.children.empty() ? "void" :
                              lower_expr(*n.children[0], b);
            lower_finally_exits(b, 0, 0, n.span.line);
            b.emit(IROpcode::Ret, "", {val}, "", n.span.line);
            break;
        }

        case NodeKind::BreakStmt:
            if (!b.loop_stack.empty()) {
                lower_finally_exits(b, b.loop_stack.size(),
                                    b.loop_capsule_depths.back(), n.span.line);
                b.emit(IROpcode::Br, "", {b.loop_stack.back().second}, "", n.span.line);
            } else b.emit(IROpcode::Br, "", {}, "break", n.span.line);
            break;

        case NodeKind::ContinueStmt:
            if (!b.loop_stack.empty()) {
                lower_finally_exits(b, b.loop_stack.size(),
                                    b.loop_capsule_depths.back(), n.span.line);
                b.emit(IROpcode::Br, "", {b.loop_stack.back().first}, "", n.span.line);
            } else b.emit(IROpcode::Br, "", {}, "continue", n.span.line);
            break;

        case NodeKind::IfStmt: {
            if (n.children.size() < 2) break;
            std::string cond = lower_expr(*n.children[0], b);
            std::string lbl_then = b.new_lbl("then");
            std::string lbl_else = b.new_lbl("else");
            std::string lbl_end  = b.new_lbl("end");
            b.emit(IROpcode::BrCond, "", {cond, lbl_then, lbl_else}, "", n.span.line);

            b.cur_blk = &b.cur_fn->new_block(lbl_then);
            lower_block(*n.children[1], b);
            b.emit(IROpcode::Br, "", {lbl_end});

            b.cur_blk = &b.cur_fn->new_block(lbl_else);
            for (size_t i = 2; i < n.children.size(); i++) {
                if (!n.children[i]) continue;
                if (n.children[i]->kind == NodeKind::ElifStmt) {
                    std::string c2 = lower_expr(*n.children[i]->children[0], b);
                    std::string lt2 = b.new_lbl("elif_then");
                    std::string le2 = b.new_lbl("elif_else");
                    b.emit(IROpcode::BrCond, "", {c2, lt2, le2});
                    b.cur_blk = &b.cur_fn->new_block(lt2);
                    lower_block(*n.children[i]->children[1], b);
                    b.emit(IROpcode::Br, "", {lbl_end});
                    b.cur_blk = &b.cur_fn->new_block(le2);
                } else if (n.children[i]->kind == NodeKind::ElseStmt) {
                    lower_block(*n.children[i]->children[0], b);
                }
            }
            b.emit(IROpcode::Br, "", {lbl_end});
            b.cur_blk = &b.cur_fn->new_block(lbl_end);
            break;
        }

        case NodeKind::WhileStmt: {
            if (n.children.size() < 2) break;
            std::string lbl_cond = b.new_lbl("while_cond");
            std::string lbl_body = b.new_lbl("while_body");
            std::string lbl_end  = b.new_lbl("while_end");
            b.emit(IROpcode::Br, "", {lbl_cond});
            b.cur_blk = &b.cur_fn->new_block(lbl_cond);
            std::string cond = lower_expr(*n.children[0], b);
            b.emit(IROpcode::BrCond, "", {cond, lbl_body, lbl_end});
            b.cur_blk = &b.cur_fn->new_block(lbl_body);
            b.loop_stack.push_back({lbl_cond, lbl_end});
            b.loop_capsule_depths.push_back(b.capsule_depth);
            lower_block(*n.children[1], b);
            b.loop_stack.pop_back();
            b.loop_capsule_depths.pop_back();
            b.emit(IROpcode::Br, "", {lbl_cond});
            b.cur_blk = &b.cur_fn->new_block(lbl_end);
            break;
        }

        case NodeKind::ForStmt: {
            if (n.children.size() < 2) break;
            // The iterable is lowered in the OUTER scope first, so
            // `for v in v` reads the outer v; then the loop variable
            // is declared (unique IR name, scoped to the loop).
            const bool is_range = n.children[0] &&
                n.children[0]->kind == NodeKind::RangeExpr;
            std::string iter_type = is_range ? "int"
                : fntype::strip_qualifiers(resolve_expr_type(*n.children[0], b));
            std::string start_val, end_val, vec_reg, elem_type = "int";
            if (is_range) {
                auto& range = *n.children[0];
                start_val = range.children.size() > 0 && range.children[0]
                          ? lower_expr(*range.children[0], b) : "0";
                end_val   = range.children.size() > 1 && range.children[1]
                          ? lower_expr(*range.children[1], b) : "0";
            } else if (iter_type.compare(0, 4, "Vec<") == 0 &&
                       iter_type.back() == '>') {
                // `for x in v`: snapshot the Vec once, then index
                // through the snapshot. (This shape previously fell
                // into the range path and produced invalid C++.)
                auto args = fntype::split_top_level(
                    iter_type.substr(4, iter_type.size() - 5));
                if (args.size() == 1) elem_type = args[0];
                vec_reg = lower_expr(*n.children[0], b);
                std::string snap = b.new_reg();
                b.emit(IROpcode::Alloca, snap, {}, iter_type, n.span.line);
                b.emit(IROpcode::Store, "", {vec_reg, snap},
                       "for_snapshot", n.span.line);
                vec_reg = snap;
                start_val = "0";
                end_val = b.new_reg();
                b.emit(IROpcode::Call, end_val, {vec_reg}, "$coll:len",
                       n.span.line).ty =
                    fntype::strip_qualifiers(iter_type);
            } else {
                throw std::runtime_error(
                    "for loop iterable of type '" +
                    (iter_type.empty() ? std::string("unknown") : iter_type) +
                    "' is not supported (iterate a Vec or a range a..b)");
            }
            std::string lbl_cond = b.new_lbl("for_cond");
            std::string lbl_body = b.new_lbl("for_body");
            std::string lbl_end  = b.new_lbl("for_end");
            std::string lbl_step = b.new_lbl("for_step");
            b.push_scope();
            std::string var_uniq = b.declare_local(n.value, elem_type);
            std::string var = "%" + var_uniq;
            b.emit(IROpcode::Alloca, var, {}, elem_type, n.span.line);
            std::string idx_uniq = b.declare_local("$for_idx", "int");
            std::string idx = "%" + idx_uniq;
            if (!is_range) {
                b.emit(IROpcode::Alloca, idx, {}, "int", n.span.line);
                b.emit(IROpcode::Store, "", {start_val, idx},
                       "for_init", n.span.line);
            } else {
                b.emit(IROpcode::Store, "", {start_val, var},
                       "for_init", n.span.line);
            }
            b.emit(IROpcode::Br, "", {lbl_cond});
            b.cur_blk = &b.cur_fn->new_block(lbl_cond);
            std::string cond = b.new_reg();
            b.emit(IROpcode::Call, cond,
                   {is_range ? var : idx, end_val},
                   "iter_has_next", n.span.line);
            b.emit(IROpcode::BrCond, "", {cond, lbl_body, lbl_end});
            b.cur_blk = &b.cur_fn->new_block(lbl_body);
            if (!is_range) {
                std::string elem = b.new_reg();
                b.emit(IROpcode::Call, elem, {vec_reg, idx},
                       "$coll:get", n.span.line).ty =
                    fntype::strip_qualifiers(iter_type);
                b.emit(IROpcode::Store, "", {elem, var},
                       "for_elem", n.span.line);
            }
            // `continue` must still advance the loop variable, so it
            // targets the step block between body and condition.
            b.loop_stack.push_back({lbl_step, lbl_end});
            b.loop_capsule_depths.push_back(b.capsule_depth);
            lower_block(*n.children[1], b);
            b.loop_stack.pop_back();
            b.loop_capsule_depths.pop_back();
            b.emit(IROpcode::Br, "", {lbl_step});
            b.cur_blk = &b.cur_fn->new_block(lbl_step);
            {
                std::string counter = is_range ? var : idx;
                std::string next = b.new_reg();
                b.emit(IROpcode::Add, next, {counter, "1"}, "+",
                       n.span.line);
                b.emit(IROpcode::Store, "", {next, counter},
                       "for_step", n.span.line);
            }
            b.emit(IROpcode::Br, "", {lbl_cond});
            b.cur_blk = &b.cur_fn->new_block(lbl_end);
            b.pop_scope();
            break;
        }

        case NodeKind::QuantumStmt: {
            if (!n.children.empty() && n.children[0]) {
                // Capture body instrs in IR
                b.emit(IROpcode::Quantum, b.new_reg(), {}, "thread_spawn", n.span.line);
                lower_block(*n.children[0], b);
            }
            break;
        }

        case NodeKind::EmitStmt: {
            // n.value is the raw event-name string (e.g. `login`,
            // from `emit "login" {}`) — it must be rendered as a C++
            // string literal, not a bare identifier reference, or the
            // generated call `EventBus::global().emit(login)` fails
            // to compile since no variable named `login` exists.
            std::string ev_lit = "\"" + n.value + "\"";
            b.emit(IROpcode::Emit, "", {ev_lit}, n.value, n.span.line);
            break;
        }

        case NodeKind::AbsorbStmt: {
            // `absorb "event" { body }` registers a handler. Two bugs
            // fixed here vs. the previous version:
            //   1. n.value (the event name) was passed unquoted as an
            //      Absorb operand, so the emitter rendered it as a
            //      bare (nonexistent) C++ identifier instead of a
            //      string literal.
            //   2. The handler body (children[0]) was never lowered
            //      at all — `absorb "login" { beam f"..." }` silently
            //      dropped its entire body, registering a handler
            //      that does nothing.
            // XIL doesn't have a natural way to lower an inline C++
            // lambda body from block-structured IR instructions (the
            // body may itself contain gotos/labels, which can't
            // legally nest inside a lambda the way this emitter
            // currently structures function bodies). Rather than
            // silently drop the body (the old, wrong behavior) or
            // half-implement lambda-scoped codegen here, lower the
            // absorb body as its own top-level handler function and
            // register *that* with EventBus, which reuses all of the
            // existing function-lowering machinery correctly.
            std::string ev_lit = "\"" + n.value + "\"";
            std::string handler_name = b.new_lbl("absorb_handler");
            if (!n.children.empty() && n.children[0]) {
                // Lower the handler body as an independent void()
                // function, then swap back to the original
                // cur_fn/cur_blk so the enclosing statement stream
                // (e.g. more top-level statements, or the rest of
                // main) isn't disrupted.
                IRFunction* saved_fn  = b.cur_fn;
                IRBlock*    saved_blk = b.cur_blk;
                auto saved_var_types = b.var_types;
                auto saved_aliases = b.binding_aliases;
                auto saved_loops = b.loop_stack;
                int saved_capsule_depth = b.capsule_depth;
                auto saved_loop_capsule = b.loop_capsule_depths;
                auto saved_finally = b.finally_stack;
                auto saved_frames = b.scope_frames;
                auto saved_live = b.live_global_aliases;
                bool saved_isolation = b.name_isolation;
                std::string saved_realm = b.isolated_realm;
                bool saved_self_ptr = b.self_is_ptr;
                b.var_types.clear();
                b.binding_aliases.clear();
                b.live_global_aliases.clear();
                b.name_isolation = false;
                b.loop_stack.clear();
                b.capsule_depth = 0;
                b.loop_capsule_depths.clear();
                b.finally_stack.clear();
                b.scope_frames.clear();
                b.self_is_ptr = false;
                b.begin_function(handler_name, IRType::Void, {});
                lower_block(*n.children[0], b);
                b.emit(IROpcode::Ret, "", {"void"});
                b.cur_fn  = saved_fn;
                b.cur_blk = saved_blk;
                b.var_types = std::move(saved_var_types);
                b.binding_aliases = std::move(saved_aliases);
                b.live_global_aliases = std::move(saved_live);
                b.name_isolation = saved_isolation;
                b.isolated_realm = std::move(saved_realm);
                b.loop_stack = std::move(saved_loops);
                b.capsule_depth = saved_capsule_depth;
                b.loop_capsule_depths = std::move(saved_loop_capsule);
                b.finally_stack = std::move(saved_finally);
                b.scope_frames = std::move(saved_frames);
                b.self_is_ptr = saved_self_ptr;
            }
            b.emit(IROpcode::Absorb, b.new_reg(), {ev_lit}, handler_name, n.span.line);
            break;
        }

        case NodeKind::VortexStmt: {
            // try/catch/finally. The IR has no exception
            // unwinding, so the catch block is not lowered here
            // (catch is transpiler-only today; the LLVM backend
            // rejects it loudly). The finally block is real on
            // this backend: it is pushed while the try block
            // lowers, so return/break/continue/`?` inline a copy
            // on their way out, and the fallthrough copy runs
            // here, after the try block.
            ASTNodePtr finally_block;
            for (size_t i = 1; i < n.children.size(); i++)
                if (n.children[i] &&
                    n.children[i]->kind == NodeKind::FinallyStmt &&
                    !n.children[i]->children.empty())
                    finally_block = n.children[i]->children[0];
            if (finally_block) {
                IRBuilder::FinallyCtx ctx;
                ctx.block = finally_block;
                ctx.loop_depth = b.loop_stack.size();
                ctx.capsule_depth = b.capsule_depth;
                ctx.var_types = b.var_types;
                ctx.binding_aliases = b.binding_aliases;
                ctx.live_global_aliases = b.live_global_aliases;
                ctx.scope_frames = b.scope_frames;
                b.finally_stack.push_back(std::move(ctx));
            }
            if (!n.children.empty()) lower_block(*n.children[0], b);
            if (finally_block) {
                b.finally_stack.pop_back();
                lower_block(*finally_block, b);
            }
            break;
        }

        case NodeKind::YieldStmt: {
            std::string val = n.children.empty() ? "void" :
                              lower_expr(*n.children[0], b);
            b.emit(IROpcode::Yield, "", {val}, "", n.span.line);
            break;
        }

        case NodeKind::ChronosStmt: {
            std::string ms = n.children.empty() ? "0" :
                             lower_expr(*n.children[0], b);
            b.emit(IROpcode::Chronos, "", {ms}, "", n.span.line);
            break;
        }

        case NodeKind::ProbeStmt: {
            if (n.children.empty()) break;
            std::string subj = lower_expr(*n.children[0], b);
            std::string lbl_end = b.new_lbl("probe_end");
            for (size_t i = 1; i < n.children.size(); i++) {
                auto& arm = n.children[i];
                if (!arm || arm->kind != NodeKind::ProbeArm) continue;
                std::string lbl_arm  = b.new_lbl("arm");
                std::string lbl_next = b.new_lbl("arm_next");
                // An enum-qualified pattern ("EnumName.Variant",
                // optionally with bindings attrs["bindings"] for a
                // data-carrying variant — see parse_probe_stmt) needs
                // a tag comparison against the subject's concrete
                // enum representation, not a plain value-equality
                // check the way a literal/identifier pattern uses.
                // Detected by checking whether the pattern's prefix
                // (before the first '.') names a known enum — the
                // same known_enums lookup CallExpr/MemberExpr use for
                // variant construction.
                // Per-binding scoped state for this arm (payload type in
                // var_types + unique-name alias), restored after the arm
                // body is lowered.
                struct SavedBind { std::string src; bool had_type; std::string prev_type;
                                   bool had_alias; std::string prev_alias; };
                std::vector<SavedBind> saved_binds;
                size_t dot = arm->value.find('.');
                bool is_enum_pattern = false;
                if (dot != std::string::npos) {
                    std::string enum_name = arm->value.substr(0, dot);
                    if (b.known_enums.count(enum_name)) is_enum_pattern = true;
                }
                if (is_enum_pattern) {
                    std::string cond = b.new_reg();
                    // Wire through EVERY binding of the pattern, not just
                    // the first: a multi-field variant (`Point(x, y)`)
                    // used to bind only x (to the whole payload — see the
                    // XIL emitter's EnumMatch case) and never declare y
                    // at all. One EnumMatch is emitted per binding; the
                    // third operand is the binding's payload FIELD index
                    // so the emitter can extract that field (the first
                    // field for the single-binding instructions `?`
                    // emits, which carry no third operand). Only the
                    // first EnumMatch's condition drives the branch —
                    // the rest recompute the same tag test purely to
                    // perform their guarded extraction.
                    std::vector<std::string> binds;
                    auto bit = arm->attrs.find("bindings");
                    if (bit != arm->attrs.end() && !bit->second.empty()) {
                        const std::string& joined = bit->second;
                        size_t start = 0;
                        while (start <= joined.size()) {
                            size_t comma = joined.find(',', start);
                            std::string nm = joined.substr(start, comma == std::string::npos
                                    ? std::string::npos : comma - start);
                            size_t b0 = nm.find_first_not_of(" \t");
                            size_t b1 = nm.find_last_not_of(" \t");
                            binds.push_back(b0 == std::string::npos ? "" : nm.substr(b0, b1 - b0 + 1));
                            if (comma == std::string::npos) break;
                            start = comma + 1;
                        }
                    }
                    // The matched variant's AST node, for payload types.
                    const ASTNode* variant_node = nullptr;
                    {
                        std::string en = qualify_enum_name(arm->value.substr(0, dot), b),
                                    vn = arm->value.substr(dot + 1);
                        auto eit = b.known_enums.find(en);
                        if (eit != b.known_enums.end()) {
                            for (auto& vv : eit->second->children) {
                                if (vv && vv->kind == NodeKind::EnumVariant && vv->value == vn) {
                                    variant_node = vv.get(); break;
                                }
                            }
                        }
                    }
                    bool first_emitted = true;
                    for (size_t j = 0; j < binds.size(); j++) {
                        if (binds[j].empty() || binds[j] == "_") continue;
                        // Fresh IR name per binding occurrence (see
                        // IRBuilder::binding_aliases for why reusing the
                        // source name breaks when two probes in one
                        // function bind it to different payload types).
                        std::string ir_name = binds[j] + "__pb" + std::to_string(++b.probe_bind_counter);
                        std::string c = first_emitted ? cond : b.new_reg();
                        first_emitted = false;
                        b.emit(IROpcode::EnumMatch, c, {subj, ir_name, std::to_string(j)},
                               qualify_enum_name(arm->value.substr(0, dot), b) +
                                   arm->value.substr(dot),
                               arm->span.line);
                        SavedBind sb; sb.src = binds[j];
                        auto prev = b.var_types.find(binds[j]);
                        sb.had_type = prev != b.var_types.end();
                        if (sb.had_type) sb.prev_type = prev->second;
                        auto pa = b.binding_aliases.find(binds[j]);
                        sb.had_alias = pa != b.binding_aliases.end();
                        if (sb.had_alias) sb.prev_alias = pa->second;
                        saved_binds.push_back(sb);
                        b.binding_aliases[binds[j]] = ir_name;
                        // The binding takes the payload type of its
                        // field of the matched variant, for the duration
                        // of this arm — so `v.len()` on an
                        // `Option.Some(v)` whose payload is a Vec<int>
                        // is recognised as a Vec method. Restored after
                        // the arm so the name cannot outlive it.
                        if (variant_node && j < variant_node->children.size() &&
                            variant_node->children[j] && !variant_node->children[j]->extra.empty())
                            b.var_types[binds[j]] = variant_node->children[j]->extra;
                    }
                    if (first_emitted) {
                        // No bindings at all: still need the tag test.
                        b.emit(IROpcode::EnumMatch, cond, {subj, ""},
                               qualify_enum_name(arm->value.substr(0, dot), b) +
                                   arm->value.substr(dot), arm->span.line);
                    }
                    b.emit(IROpcode::BrCond, "", {cond, lbl_arm, lbl_next});
                    b.cur_blk = &b.cur_fn->new_block(lbl_arm);
                } else if (arm->value != "_") {
                    std::string cond = b.new_reg();
                    b.emit(IROpcode::Eq, cond, {subj, arm->value}, "==", arm->span.line);
                    b.emit(IROpcode::BrCond, "", {cond, lbl_arm, lbl_next});
                    b.cur_blk = &b.cur_fn->new_block(lbl_arm);
                } else {
                    b.cur_blk = &b.cur_fn->new_block(lbl_arm);
                }
                if (!arm->children.empty()) {
                    if (arm->children[0]->kind == NodeKind::Block)
                        lower_block(*arm->children[0], b);
                    else lower_expr(*arm->children[0], b);
                }
                for (auto sb = saved_binds.rbegin(); sb != saved_binds.rend(); ++sb) {
                    if (sb->had_type) b.var_types[sb->src] = sb->prev_type;
                    else              b.var_types.erase(sb->src);
                    if (sb->had_alias) b.binding_aliases[sb->src] = sb->prev_alias;
                    else               b.binding_aliases.erase(sb->src);
                }
                b.emit(IROpcode::Br, "", {lbl_end});
                b.cur_blk = &b.cur_fn->new_block(lbl_next);
            }
            b.cur_blk = &b.cur_fn->new_block(lbl_end);
            break;
        }

        case NodeKind::ExprStmt:
            if (!n.children.empty() && n.children[0])
                lower_expr(*n.children[0], b);
            break;

        case NodeKind::Block:
            lower_block(n, b);
            break;

        // Skip linkage/import stmts in IR
        case NodeKind::LinkStmt:
        case NodeKind::UseDecl:
            break;

        // unsafe { ... } is transparent to IR — lower the inner block
        // as if the unsafe wrapper weren't there at all.
        case NodeKind::UnsafeBlock:
            if (!n.children.empty() && n.children[0])
                lower_block(*n.children[0], b);
            break;

        // Capsule arena region (Lysogen Phase 2).
        case NodeKind::CapsuleBlock: {
            b.emit(IROpcode::CapsuleEnter, "", {}, n.value, n.span.line);
            b.capsule_depth++;
            if (!n.children.empty() && n.children[0])
                lower_block(*n.children[0], b);
            b.capsule_depth--;
            b.emit(IROpcode::CapsuleExit, "", {}, n.value, n.span.line);
            break;
        }

        // extern "C" pulse decls carry no body to lower here; they are
        // registered as external function declarations during the
        // top-level pass (see lower_top_level), so a bare statement-
        // position occurrence (e.g. inside a realm) is a no-op.
        case NodeKind::ExternDecl:
            break;

        default:
            b.emit(IROpcode::Nop, "", {}, "unknown_stmt", n.span.line);
            break;
    }
}

// ── Closures (Stage 4) ────────────────────────────────────────
// A lambda is lifted to a real IRFunction whose first parameter is
// the environment; captures are snapshot BY VALUE at creation into
// that environment (MakeClosure operands), and every copy of the
// closure value shares the one environment — so mutating a captured
// shadow persists across calls through any copy, while the original
// local is untouched. See include/xphage/fn_type.hpp for the type
// syntax and ir.hpp for the MakeClosure/CallClosure encoding.
//
// Module-level globals (flux or otherwise) are the exception:
// they are LIVE inside closures, not snapshot captures. They
// already have module storage every copy of the closure can
// reach, so sema listing one in a lambda's captures must not
// build an env slot for it — the body resolves the name to the
// global itself (matching the transpiler). A local, parameter or
// outer capture of the same name is a real capture and snapshots
// as usual.


} // namespace detail
} // namespace xphage::middle
