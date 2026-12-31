// xphage_middle — lambda/pulse lowering + module entry (split from ir_lower.cpp, structural refactor 2026-12-22)
#include "middle_detail.hpp"

namespace xphage::middle {
namespace detail {

std::string lower_lambda(const ASTNode& n, IRBuilder& b) {
    auto ft = n.attrs.find("fn_type");
    if (ft == n.attrs.end())
        throw std::runtime_error(
            "closure reached XIL lowering without a signature "
            "(semantic analysis should have annotated or rejected it)");
    const std::string fn_type = fntype::canonical(ft->second);
    std::vector<std::string> param_types;
    std::string ret_type;
    if (!fntype::split_fn_type(fn_type, param_types, ret_type))
        throw std::runtime_error("malformed closure type '" + fn_type + "'");
    auto all_captures = fntype::parse_captures(
        n.attrs.count("captures") ? n.attrs.at("captures") : "");
    for (auto& c : all_captures) c.second = fntype::strip_qualifiers(c.second);

    // Parameter names from the FieldDecl children (body is last).
    std::vector<std::string> param_names;
    for (size_t i = 0; i + 1 < n.children.size(); i++)
        if (n.children[i] && n.children[i]->kind == NodeKind::FieldDecl)
            param_names.push_back(n.children[i]->value);
    if (param_names.size() != param_types.size())
        throw std::runtime_error(
            "closure parameter count does not match its type '" +
            fn_type + "'");

    // Partition sema's capture list: a name that resolves to a
    // module-level global here — and is not shadowed by a local,
    // parameter or outer capture, and is not the closure's own
    // parameter — is live, not captured. It gets no env slot and
    // no MakeClosure operand; the body aliases it straight to the
    // qualified global (below). Everything else snapshots.
    std::vector<std::pair<std::string, std::string>> captures;
    // (bare name, qualified global, declared type)
    std::vector<std::tuple<std::string, std::string, std::string>> live_globals;
    for (auto& c : all_captures) {
        std::string qualified;
        if (c.first != "self" && !b.is_locally_bound(c.first) &&
            std::find(param_names.begin(), param_names.end(), c.first) ==
                param_names.end())
            qualified = b.resolve_module_global(c.first);
        if (!qualified.empty())
            live_globals.push_back({c.first, qualified, c.second});
        else
            captures.push_back(c);
    }

    // Capture values are read in the OUTER context, before the
    // lifted function's scope exists. Capturing `self` inside a
    // method snapshots *self (the receiver value), not the pointer.
    std::vector<std::string> capture_regs;
    for (auto& c : captures) {
        if (c.first == "self" && b.self_is_ptr) {
            std::string r = b.new_reg();
            b.emit(IROpcode::Load, r, {"%self"}, "", n.span.line);
            capture_regs.push_back(r);
        } else {
            capture_regs.push_back(lower_name_ref(c.first, b));
        }
    }

    // Environment parameter name must not collide with a capture or
    // parameter of the closure itself.
    std::string env_name = "_xp_env";
    auto name_taken = [&](const std::string& nm) {
        for (auto& c : captures) if (c.first == nm) return true;
        for (auto& g : live_globals) if (std::get<0>(g) == nm) return true;
        for (auto& pn : param_names) if (pn == nm) return true;
        return false;
    };
    while (name_taken(env_name)) env_name += "_";

    std::string lifted = fresh_closure_name(b, "xp_closure");
    std::vector<IRParam> params;
    {
        IRParam env;
        env.name = env_name;
        env.type = IRType::Ptr;
        env.type_name = "$env:";
        for (size_t i = 0; i < captures.size(); i++) {
            if (i) env.type_name += ";";
            env.type_name += captures[i].second;
        }
        params.push_back(std::move(env));
    }
    for (size_t i = 0; i < param_names.size(); i++) {
        IRParam prm;
        prm.name = param_names[i];
        prm.type = map_type(fntype::strip_qualifiers(param_types[i]));
        prm.type_name = preserved_type_name(prm.type, param_types[i]);
        params.push_back(std::move(prm));
    }
    IRType ret = map_type(fntype::strip_qualifiers(ret_type));

    BuilderState saved = save_state(b);
    b.var_types.clear();
    b.binding_aliases.clear();
    b.live_global_aliases.clear();
    b.name_isolation = false;
    b.loop_stack.clear();
    b.capsule_depth = 0;
    b.loop_capsule_depths.clear();
    b.finally_stack.clear(); // a return inside the lambda is its own
    b.scope_frames.clear();
    b.self_is_ptr = false;
    for (auto& c : captures) {
        b.binding_aliases[c.first] = c.first;  // env slot, by name
        b.var_types[c.first] = c.second;
    }
    for (auto& g : live_globals) {
        // Live global: every reference lowers to the qualified
        // global itself (%Geo::counter), so reads, writes and
        // method calls act on module storage. The declared type
        // is registered so method dispatch still resolves; the
        // global's own recorded type wins when it has one (the
        // capture type is the same declaration's, realm-qualified
        // here where the capture spelling may be bare).
        b.binding_aliases[std::get<0>(g)] = std::get<1>(g);
        b.live_global_aliases[std::get<0>(g)] = std::get<1>(g);
        auto git = b.global_types.find(std::get<1>(g));
        b.var_types[std::get<0>(g)] =
            git != b.global_types.end() && !git->second.empty()
                ? git->second : std::get<2>(g);
    }
    for (size_t i = 0; i < param_names.size(); i++)
        b.var_types[param_names[i]] =
            fntype::strip_qualifiers(param_types[i]);

    b.begin_function(lifted, ret, params, false,
                     preserved_type_name(ret, ret_type));
    b.cur_fn->captures = fntype::encode_captures(captures);
    if (!n.children.empty() && n.children.back()) {
        const ASTNode& body = *n.children.back();
        if (body.kind == NodeKind::Block) {
            lower_block(body, b);
            if (ret == IRType::Void)
                b.emit(IROpcode::Ret, "", {"void"}, "", n.span.line);
        } else if (ret == IRType::Void) {
            lower_expr(body, b);
            b.emit(IROpcode::Ret, "", {"void"}, "", n.span.line);
        } else {
            std::string v = lower_expr(body, b);
            b.emit(IROpcode::Ret, "", {v}, "", n.span.line);
        }
    } else if (ret == IRType::Void) {
        b.emit(IROpcode::Ret, "", {"void"}, "", n.span.line);
    }
    restore_state(b, std::move(saved));

    std::string r = b.new_reg();
    b.emit(IROpcode::MakeClosure, r, capture_regs,
           lifted + "\n" + fn_type + "\n" +
               fntype::encode_captures(captures),
           n.span.line);
    return r;
}

// A named pulse used as a closure value: a cached wrapper lifted
// function (environment ignored) that forwards to the pulse, then
// an ordinary MakeClosure with no captures. An associated function
// `Type::fn` was hoisted by lower_assoc_functions to the free
// function `Type__fn` (realm-qualified `Realm::Type__fn`).
std::string lower_pulse_value(const ASTNode& n, IRBuilder& b) {
    const std::string fn_type =
        fntype::canonical(n.attrs.at("pulse_value"));
    std::string name = n.attrs.count("pulse_name")
                           ? n.attrs.at("pulse_name") : n.value;
    const bool assoc = n.attrs.count("pulse_kind") &&
                       n.attrs.at("pulse_kind") == "assoc";
    std::string target = name;
    if (assoc) {
        std::vector<std::string> segs;
        size_t pos = 0;
        while (true) {
            size_t cc = name.find("::", pos);
            if (cc == std::string::npos) { segs.push_back(name.substr(pos)); break; }
            segs.push_back(name.substr(pos, cc - pos));
            pos = cc + 2;
        }
        if (segs.size() >= 2) {
            target = "";
            for (size_t i = 0; i + 2 < segs.size(); i++)
                target += segs[i] + "::";
            target += segs[segs.size() - 2] + "__" + segs.back();
        }
    } else if (name.find("::") == std::string::npos) {
        auto uit = b.use_aliases.find(name);
        if (uit != b.use_aliases.end()) target = uit->second;
    }

    std::string key = target + "|" + fn_type;
    auto wit = b.pulse_value_wrappers.find(key);
    std::string wrapper;
    if (wit != b.pulse_value_wrappers.end()) {
        wrapper = wit->second;
    } else {
        std::vector<std::string> param_types;
        std::string ret_type;
        if (!fntype::split_fn_type(fn_type, param_types, ret_type))
            throw std::runtime_error("malformed closure type '" +
                                     fn_type + "'");
        wrapper = fresh_closure_name(b, "xp_pulse_value");
        std::vector<IRParam> params;
        {
            IRParam env;
            env.name = "_xp_env";
            env.type = IRType::Ptr;
            env.type_name = "$env:";
            params.push_back(std::move(env));
        }
        std::vector<std::string> arg_regs;
        for (size_t i = 0; i < param_types.size(); i++) {
            IRParam prm;
            prm.name = "_xp_a" + std::to_string(i);
            prm.type = map_type(fntype::strip_qualifiers(param_types[i]));
            prm.type_name = preserved_type_name(prm.type, param_types[i]);
            params.push_back(std::move(prm));
            arg_regs.push_back("%_xp_a" + std::to_string(i));
        }
        IRType ret = map_type(fntype::strip_qualifiers(ret_type));
        BuilderState saved = save_state(b);
        b.begin_function(wrapper, ret, params, false,
                         preserved_type_name(ret, ret_type));
        std::string r = b.new_reg();
        b.emit(IROpcode::Call, r, arg_regs, target, n.span.line);
        if (ret == IRType::Void) b.emit(IROpcode::Ret, "", {"void"});
        else b.emit(IROpcode::Ret, "", {r});
        restore_state(b, std::move(saved));
        b.pulse_value_wrappers[key] = wrapper;
    }
    std::string r = b.new_reg();
    b.emit(IROpcode::MakeClosure, r, {}, wrapper + "\n" + fn_type + "\n",
           n.span.line);
    return r;
}

// ── Proof-based bounds-check elimination (Lysogen Phase 5) ────
// A $coll:get / $collptr:get (Vec index read) is rewritten to
// the *_unchecked form only when this pass PROVES
// 0 <= index < len(vec) at that point; otherwise the checked
// form — and its panic contract — stays. No proof, no removal.
//
// Proof sources (all conservative, intra-procedural):
//   * a dominating guard compare against $coll:len of the same
//     vec identity (`if i >= v.len() { return } ... v[i]`,
//     `while i < v.len() { v[i] }`), combined with a lower-bound
//     guard (`i < 0` early-return) or a non-negative index
//     (constant, len(), or a slot only ever stored non-negative
//     values such as a counted loop variable);
//   * an earlier checked get of the same (vec, index) pair on
//     every path (the check that already succeeded is the proof).
// Identities normalise field accesses: two gep/gepaddr temps of
// `w.slots` are the same vec, two gep temps of `h.index` the
// same index. Facts are killed by a store to the index/vec (or
// a field of either), by a shrinking container operation
// (pop/remove_at/clear), and by capsule exit. Calls kill
// selectively (summary survival): a call to a known pulse whose
// summary proves it cannot mutate globals keeps facts about
// caller locals, except facts about identities passed by
// ref/mut_ref; unknown/extern/closure calls kill everything.
// Loop check propagation (Gupta; Wuerthinger et al.): a counted
// loop guard `k < 100` plus a dominating `100 <= v.len()` proof
// (or a checked v[99]) eliminates v[k] inside the loop — the
// check is hoisted into the two dominating facts, and the
// panic contract is preserved exactly. push/set keep the upper
// fact: len only grows or stays. The analysis is a
// must-analysis over the block CFG (intersection at joins), so
// a fact holds only when every path establishes it.

} // namespace detail

using namespace detail;

IRModule lower_to_ir(const Program& ast, const std::string& module_name) {
    IRBuilder builder(module_name);

    // Pre-pass: collect every `use Realm::member` alias in the whole
    // program (including inside nested realms, though `use` normally
    // appears at top level) before any real lowering happens, so
    // Identifier lowering can always resolve an alias regardless of
    // where `use` appears relative to its call sites.
    std::function<void(const ASTNodePtr&)> collect_uses;
    collect_uses = [&](const ASTNodePtr& node) {
        if (!node) return;
        if (node->kind == NodeKind::UseDecl) {
            const std::string& path = node->value;
            bool is_wildcard = path.size() >= 3 && path.substr(path.size()-3) == "::*";
            if (!is_wildcard) {
                size_t last = path.rfind("::");
                if (last != std::string::npos) {
                    std::string bare = path.substr(last + 2);
                    if (!bare.empty()) builder.use_aliases[bare] = path;
                }
            }
            // Wildcard `use Realm::*` isn't resolvable without a full
            // symbol table of the realm's members at this point in
            // lowering; left unhandled here deliberately rather than
            // guessed at, since a wrong guess (e.g. silently matching
            // the wrong overload) is worse than a clear compile error
            // pointing at the missing qualification.
        }
        for (auto& c : node->children) collect_uses(c);
    };
    for (auto& top : ast) collect_uses(top);

    // Pre-pass: record every `enum Name { ... }` declaration in the
    // whole program (walking into realms too, since an enum can be
    // declared inside one) before any expression lowering happens —
    // see IRBuilder::known_enums for why this needs to run first.
    {
        std::vector<std::string> tp;
        std::function<void(const ASTNodePtr&)> collect_types;
        collect_types = [&](const ASTNodePtr& node) {
            if (!node) return;
            if ((node->kind == NodeKind::ForgeDecl ||
                 node->kind == NodeKind::EnumDecl) && !node->value.empty()) {
                std::string q;
                for (auto& r : tp) q += r + "::";
                builder.known_types.insert(node->value);
                builder.known_types.insert(q + node->value);
            }
            const bool is_realm = node->kind == NodeKind::RealmDecl;
            if (is_realm) tp.push_back(node->value);
            for (auto& c : node->children) collect_types(c);
            if (is_realm) tp.pop_back();
        };
        for (auto& top : ast) collect_types(top);
    }
    std::vector<std::string> enum_realm_path;
    std::function<void(const ASTNodePtr&)> collect_enums;
    collect_enums = [&](const ASTNodePtr& node) {
        if (!node) return;
        if (node->kind == NodeKind::EnumDecl && !node->value.empty()) {
            if (builder.known_enums.find(node->value) == builder.known_enums.end())
                builder.known_enums[node->value] = node;
            if (!enum_realm_path.empty()) {
                std::string q;
                for (auto& r : enum_realm_path) q += r + "::";
                builder.known_enums[q + node->value] = node;
            }
        }
        if ((node->kind == NodeKind::ConstDecl || node->kind == NodeKind::AtomDecl ||
             node->kind == NodeKind::ShadowDecl || node->kind == NodeKind::FluxDecl ||
             node->kind == NodeKind::GlobalDecl) && !node->value.empty()) {
            std::string q;
            for (auto& r : enum_realm_path) q += r + "::";
            if (!q.empty()) builder.known_globals.insert(q + node->value);
            std::string gt = node->kind == NodeKind::GlobalDecl
                                 ? std::string("str")
                                 : builder.qualify_type(
                                       node->extra,
                                       q.empty() ? q : q.substr(0, q.size() - 2));
            if (!gt.empty()) {
                builder.global_types[q + node->value] = gt;
                if (!builder.global_types.count(node->value))
                    builder.global_types[node->value] = gt;
            }
        }
        if ((node->kind == NodeKind::PulseDecl || node->kind == NodeKind::AsyncPulseDecl ||
             node->kind == NodeKind::ExternDecl) &&
            !node->value.empty()) {
            builder.known_fns.insert(node->value);
            std::string q;
            for (auto& r : enum_realm_path) q += r + "::";
            if (!q.empty()) builder.known_fns.insert(q + node->value);
            if (!node->extra2.empty()) {
                std::string rt = builder.qualify_type(
                    node->extra2, q.empty() ? q : q.substr(0, q.size() - 2));
                builder.fn_ret_types[node->value] = rt;
                if (!q.empty()) builder.fn_ret_types[q + node->value] = rt;
            }
        }
        const bool is_realm = node->kind == NodeKind::RealmDecl;
        if (is_realm) enum_realm_path.push_back(node->value);
        for (auto& c : node->children) collect_enums(c);
        if (is_realm) enum_realm_path.pop_back();
    };
    for (auto& top : ast) collect_enums(top);

    // Pre-pass: the module-level globals (see
    // IRBuilder::module_globals). Only declarations at module or
    // realm scope count — a local atom/shadow/flux inside a pulse
    // is not global storage, however the global_types walk above
    // records it — so this walk descends into realms (and a
    // top-level unsafe block, which lower_top re-dispatches) and
    // nowhere else. The atom/shadow rule mirrors sema's
    // is_global_storage: scalar/str type, pure-literal or absent
    // initializer; flux/const/global always have real storage.
    {
        std::function<bool(const ASTNodePtr&)> pure_literal =
            [&](const ASTNodePtr& e) -> bool {
            if (!e) return true;
            switch (e->kind) {
                case NodeKind::IntLit: case NodeKind::FloatLit:
                case NodeKind::BoolLit: case NodeKind::StringLit:
                case NodeKind::CharLit: case NodeKind::NullLit:
                    return true;
                case NodeKind::UnaryOp:
                    return !e->children.empty() && pure_literal(e->children[0]);
                case NodeKind::BinaryOp:
                    return e->children.size() == 2 &&
                           pure_literal(e->children[0]) &&
                           pure_literal(e->children[1]);
                default:
                    return false;
            }
        };
        std::function<void(const ASTNodePtr&, const std::string&)>
            collect_module_globals;
        collect_module_globals = [&](const ASTNodePtr& node,
                                     const std::string& prefix) {
            if (!node || node->value.empty()) {
                if (node && node->kind == NodeKind::UnsafeBlock &&
                    !node->children.empty() && node->children[0])
                    for (auto& inner : node->children[0]->children)
                        collect_module_globals(inner, prefix);
                return;
            }
            switch (node->kind) {
                case NodeKind::RealmDecl: {
                    std::string inner = prefix.empty()
                        ? node->value : prefix + "::" + node->value;
                    for (auto& c : node->children)
                        collect_module_globals(c, inner);
                    break;
                }
                case NodeKind::UnsafeBlock:
                    if (!node->children.empty() && node->children[0])
                        for (auto& inner : node->children[0]->children)
                            collect_module_globals(inner, prefix);
                    break;
                case NodeKind::FluxDecl:
                case NodeKind::ConstDecl:
                case NodeKind::GlobalDecl:
                    builder.module_globals.insert(
                        prefix.empty() ? node->value
                                       : prefix + "::" + node->value);
                    break;
                case NodeKind::AtomDecl:
                case NodeKind::ShadowDecl: {
                    std::string bt = fntype::strip_qualifiers(node->extra);
                    if (bt.empty() && !node->children.empty() &&
                        node->children[0]) {
                        // Un-annotated: sema infers the literal's type.
                        switch (node->children[0]->kind) {
                            case NodeKind::StringLit:
                            case NodeKind::FStringLit: bt = "str"; break;
                            case NodeKind::IntLit:   bt = "int"; break;
                            case NodeKind::FloatLit: bt = "float"; break;
                            case NodeKind::BoolLit:  bt = "bool"; break;
                            case NodeKind::CharLit:  bt = "char"; break;
                            default: break;
                        }
                    }
                    bool scalar = bt == "int" || bt == "float" ||
                        bt == "bool" || bt == "str" || bt == "char" ||
                        bt == "i8" || bt == "i16" || bt == "i32" ||
                        bt == "isize" || bt == "u8" || bt == "u16" ||
                        bt == "u32" || bt == "u64" || bt == "usize" ||
                        bt == "f32";
                    if (scalar && (node->children.empty() ||
                                   pure_literal(node->children[0])))
                        builder.module_globals.insert(
                            prefix.empty() ? node->value
                                           : prefix + "::" + node->value);
                    break;
                }
                default:
                    break;
            }
        };
        for (auto& top : ast) collect_module_globals(top, "");
    }

    // Pre-pass: record every `impl Type { ... }` / `impl Nexus for
    // Type { ... }` block's method names into known_methods, keyed
    // "Type::method" — see IRBuilder::known_methods for why. Also
    // walks into realms.
    std::vector<std::string> impl_realm_path;
    std::function<void(const ASTNodePtr&)> collect_impls;
    collect_impls = [&](const ASTNodePtr& node) {
        if (!node) return;
        if (node->kind == NodeKind::ImplDecl && !node->extra.empty()) {
            // A method of a realm member is called through the qualified
            // receiver type (`Zoo::Lion::sound`) while the declaration only
            // carries `Lion`; register both spellings, or a method call inside
            // (or onto) a realm type is not recognised as a method at all.
            std::vector<std::string> recvs = {node->extra};
            if (!impl_realm_path.empty()) {
                std::string q;
                for (auto& r : impl_realm_path) q += r + "::";
                recvs.push_back(q + node->extra);
            }
            for (auto& recv : recvs) {
                for (auto& method : node->children) {
                    if (method && !method->value.empty()) {
                        builder.known_methods.insert(recv + "::" + method->value);
                        if (!method->extra2.empty())
                            builder.method_ret_types[recv + "::" + method->value] =
                                builder.qualify_type(
                                    method->extra2,
                                    IRBuilder::realm_prefix_of(recv));
                    }
                }
            }
        }
        const bool is_realm = node->kind == NodeKind::RealmDecl;
        if (is_realm) impl_realm_path.push_back(node->value);
        for (auto& c : node->children) collect_impls(c);
        if (is_realm) impl_realm_path.pop_back();
    };
    for (auto& top : ast) collect_impls(top);

    // Pre-pass: record every `forge Type { field: FieldType, ... }`
    // declaration's field types into known_struct_fields, keyed
    // "Type::field" — see IRBuilder::known_struct_fields for why.
    // Also walks into realms, matching collect_enums/collect_impls.
    std::vector<std::string> struct_realm_path;
    std::function<void(const ASTNodePtr&)> collect_struct_fields;
    collect_struct_fields = [&](const ASTNodePtr& node) {
        if (!node) return;
        if (node->kind == NodeKind::ForgeDecl && !node->value.empty()) {
            // Register under the bare name AND the realm-qualified one: a
            // spawn/type reference to a realm member is written
            // `Realm::Type`, while the declaration node itself only
            // carries `Type`.
            std::vector<std::string> names = {node->value};
            if (!struct_realm_path.empty()) {
                std::string q;
                for (auto& r : struct_realm_path) q += r + "::";
                names.push_back(q + node->value);
            }
            for (auto& nm : names) {
                for (auto& field : node->children) {
                    if (!field || field->kind != NodeKind::FieldDecl || field->value.empty()) continue;
                    if (!field->extra.empty())
                        builder.known_struct_fields[nm + "::" + field->value] =
                            builder.qualify_type(
                                field->extra,
                                IRBuilder::realm_prefix_of(nm));
                    builder.known_struct_field_order[nm].push_back(field->value);
                    if (!field->children.empty() && field->children[0]) {
                        builder.known_struct_defaults[nm + "::" + field->value] = field->children[0].get();
                        std::string realm;
                        for (size_t ri = 0; ri < struct_realm_path.size(); ri++) {
                            if (ri) realm += "::";
                            realm += struct_realm_path[ri];
                        }
                        builder.known_struct_default_realms[nm + "::" + field->value] = realm;
                    }
                }
            }
        }
        const bool is_realm = node->kind == NodeKind::RealmDecl;
        if (is_realm) struct_realm_path.push_back(node->value);
        for (auto& c : node->children) collect_struct_fields(c);
        if (is_realm) struct_realm_path.pop_back();
    };
    for (auto& top : ast) collect_struct_fields(top);

    std::function<void(const ASTNodePtr&)> lower_top;
    lower_top = [&](const ASTNodePtr& top) {
        if (!top) return;

        switch (top->kind) {

            case NodeKind::LinkStmt:
                builder.mod.imports.push_back(top->value);
                break;

            case NodeKind::GlobalDecl: {
                IRGlobal g;
                g.name      = top->value;
                g.type      = IRType::String;
                g.is_const  = false;
                if (!top->children.empty() && top->children[0])
                    g.init_value = top->children[0]->value;
                builder.mod.globals.push_back(g);
                break;
            }

            // Top-level ConstDecl/AtomDecl/ShadowDecl were previously
            // missing from this switch entirely, so they fell into the
            // `default:` branch below and got wrapped in an implicit
            // main(). That silently reordered the program (declarations
            // got hoisted ahead of/interleaved with real top-level
            // functions depending on section-splitter grouping) and, in
            // the worst case, caused a *second* implicit main() to be
            // created once a real PulseDecl/executable statement reset
            // cur_fn afterward — a hard "redefinition of int main()"
            // compile failure. Math constants (PI, E, PHI, ...) in
            // library/*.xh are exactly this shape: top-level AtomDecls.
            case NodeKind::ConstDecl:
            case NodeKind::AtomDecl:
            case NodeKind::ShadowDecl: {
                bool has_init = !top->children.empty() && top->children[0];
                bool is_pure_literal = has_init && (
                    top->children[0]->kind == NodeKind::IntLit   ||
                    top->children[0]->kind == NodeKind::FloatLit ||
                    top->children[0]->kind == NodeKind::BoolLit  ||
                    top->children[0]->kind == NodeKind::StringLit ||
                    top->children[0]->kind == NodeKind::NullLit  ||
                    // A unary/binary op over only literals (e.g. -1,
                    // 1e308) is still safely a global initializer —
                    // it doesn't call into any not-yet-defined
                    // function or read runtime state.
                    top->children[0]->kind == NodeKind::UnaryOp  ||
                    top->children[0]->kind == NodeKind::BinaryOp
                );

                if (!has_init || is_pure_literal) {
                    // Pure literal (or no initializer at all): safe to
                    // emit as a real global rather than a statement
                    // inside main.
                    IRGlobal g;
                    g.name     = top->value;
                    std::string qextra = builder.qualify_type(
                        top->extra, IRBuilder::realm_prefix_of(top->value));
                    if (qextra.empty() && has_init)
                        qextra = infer_literal_type(*top->children[0]);
                    g.type     = map_type(qextra);
                    g.type_name = preserved_type_name(g.type, qextra);
                    g.is_const = (top->kind == NodeKind::ConstDecl);
                    if (has_init) {
                        // init_value is literal text: a unary/binary
                        // op node carries only the operator in
                        // ->value, so render the whole literal
                        // expression (e.g. -1, not "-"). FluxDecl
                        // below folds the sign the same way; without
                        // this, `shadow x: int = -1` emitted
                        // `= -;` on XIL and hard-errored on
                        // Lysogen while transpiler/LLVM worked.
                        std::function<std::string(const ASTNode&)> lit =
                            [&](const ASTNode& n) -> std::string {
                            if (n.kind == NodeKind::UnaryOp &&
                                !n.children.empty() && n.children[0])
                                return n.value + lit(*n.children[0]);
                            if (n.kind == NodeKind::BinaryOp &&
                                n.children.size() == 2 &&
                                n.children[0] && n.children[1])
                                return "(" + lit(*n.children[0]) + " " +
                                       n.value + " " +
                                       lit(*n.children[1]) + ")";
                            return n.value;
                        };
                        g.init_value = lit(*top->children[0]);
                    }
                    builder.mod.globals.push_back(g);
                } else {
                    // Computed atom: initializer depends on executable
                    // function calls / runtime state, so it can't be a
                    // plain C++ global initializer. Route it through
                    // the normal implicit-main statement path instead
                    // of silently misclassifying it as a global.
                    if (builder.cur_fn == nullptr ||
                        builder.cur_fn->name != "main") {
                        builder.begin_implicit_main();
                    }
                    lower_stmt(*top, builder);
                }
                break;
            }

            case NodeKind::TupleDestructure: {
                // atom (lo, hi) = min_max(numbers) at the top level —
                // always routed through the implicit-main statement
                // path (never treated as a global the way a plain
                // AtomDecl with a pure-literal initializer can be),
                // since a tuple destructure's initializer is
                // effectively always a real expression (a function
                // call in every current use), not a literal.
                if (builder.cur_fn == nullptr ||
                    builder.cur_fn->name != "main") {
                    builder.begin_implicit_main();
                }
                lower_stmt(*top, builder);
                break;
            }

            case NodeKind::FluxDecl: {
                IRGlobal g;
                g.name     = top->value;
                std::string qextra = builder.qualify_type(
                    top->extra, IRBuilder::realm_prefix_of(top->value));
                if (qextra.empty() && !top->children.empty() && top->children[0])
                    qextra = infer_literal_type(*top->children[0]);
                g.type     = map_type(qextra);
                g.type_name = preserved_type_name(g.type, qextra);
                g.is_flux  = true;
                if (!top->children.empty() && top->children[0]) {
                    const ASTNode& init = *top->children[0];
                    bool pure_literal =
                        init.kind == NodeKind::IntLit ||
                        init.kind == NodeKind::FloatLit ||
                        init.kind == NodeKind::BoolLit ||
                        init.kind == NodeKind::StringLit ||
                        init.kind == NodeKind::CharLit ||
                        init.kind == NodeKind::NullLit ||
                        (init.kind == NodeKind::UnaryOp &&
                         !init.children.empty() && init.children[0] &&
                         (init.children[0]->kind == NodeKind::IntLit ||
                          init.children[0]->kind == NodeKind::FloatLit));
                    if (pure_literal) {
                        // Unary minus: init_value holds the literal
                        // text only, so fold the sign in here.
                        g.init_value = init.kind == NodeKind::UnaryOp
                            ? init.value + init.children[0]->value
                            : init.value;
                    } else {
                        // Aggregate/computed initializer: run it at
                        // main entry (see pending_global_inits).
                        builder.pending_global_inits.push_back(
                            {top->value, qextra, top->children[0]});
                    }
                }
                builder.mod.globals.push_back(g);
                break;
            }

            case NodeKind::ForgeDecl: {
                IRTypeDecl td;
                td.name        = top->value;
                td.is_abstract = false;
                for (auto& field : top->children) {
                    if (!field) continue;
                    IRParam f;
                    f.name = field->value;
                    std::string qf = builder.qualify_type(
                        field->extra, IRBuilder::realm_prefix_of(top->value));
                    f.type = map_type(qf);
                    // Preserve the concrete struct name for nested
                    // struct fields (e.g. a field of type Address
                    // inside a Person forge) — IRType::Struct alone
                    // is lossy and left GEP-based member access unable
                    // to infer the right C++ type further down the
                    // chain.
                    f.type_name = preserved_type_name(f.type, qf);
                    td.fields.push_back(std::move(f));
                }
                builder.mod.types.push_back(td);
                break;
            }

            case NodeKind::EnumDecl: {
                IREnumDecl ed;
                ed.name = top->value;
                for (auto& variant : top->children) {
                    if (!variant || variant->kind != NodeKind::EnumVariant) continue;
                    IREnumVariant v;
                    v.name = variant->value;
                    for (auto& payload_type : variant->children) {
                        if (!payload_type) continue;
                        IRParam p;
                        std::string qp = builder.qualify_type(
                            payload_type->extra,
                            IRBuilder::realm_prefix_of(top->value));
                        // Payload slots are positional (no source-
                        // level name — a variant declares only
                        // types, e.g. `Error(str)`), so name them
                        // _0, _1, ... matching the struct-field
                        // naming the C++ emitter uses for variant
                        // payload storage.
                        p.name = "_" + std::to_string(v.payload.size());
                        p.type = map_type(qp);
                        p.type_name = preserved_type_name(p.type, qp);
                        v.payload.push_back(std::move(p));
                    }
                    ed.variants.push_back(std::move(v));
                }
                builder.mod.enums.push_back(std::move(ed));
                break;
            }

            case NodeKind::NexusDecl: {
                IRTypeDecl td;
                td.name        = top->value;
                td.is_abstract = true;
                for (auto& method : top->children) {
                    if (!method) continue;
                    td.methods.push_back(method->value);
                }
                builder.mod.types.push_back(td);
                break;
            }

            case NodeKind::RealmDecl: {
                // realm Name { members... } — a namespace. Previously
                // this only recorded a "marker" IRTypeDecl listing
                // member names as strings (for --emit=ir inspection),
                // but never actually lowered the realm's real members
                // (forge/pulse/const/flux/nested realm) into the
                // module at all — every type, function, and constant
                // declared inside any `realm` block was silently
                // absent from compiled output entirely.
                //
                // Fix: recursively re-dispatch each member through
                // this same top-level lowering pass, after qualifying
                // its declared name with "RealmName::" — since
                // parse_type_name() already produces fully-qualified
                // "Realm::Type" strings for any *reference* to a
                // qualified type (see the parser's IDENTIFIER +
                // COLON_COLON handling), the only rewriting needed
                // here is on the *declaration* site itself. A nested
                // `realm` recurses naturally, since re-dispatching a
                // nested RealmDecl through lower_top hits this same
                // case again and prefixes one more level (producing
                // e.g. "App::Models::User" for a doubly-nested realm).
                //
                // `const` handling: NOTE that a `const` declared
                // inside a realm (e.g. Geometry::PI) is referenced
                // unqualified from other pulses *in the same realm*
                // (`circle_area` uses bare `PI`, not `Geometry::PI`)
                // per the source grammar — so the const is qualified
                // for its own declaration (so App::Models nesting
                // doesn't collide with a same-named const elsewhere),
                // but call sites inside the realm still resolve via
                // the unqualified global lookup the emitter already
                // does. To keep both working, the const is emitted
                // under its qualified name only when a genuinely
                // nested/duplicate name exists; for the common case
                // (single realm, no name collision) leaving the
                // unqualified name intact keeps in-realm references
                // working without extra resolution machinery.
                std::string prefix = top->value;
                for (auto& member : top->children) {
                    if (!member) continue;
                    if (member->kind == NodeKind::ConstDecl ||
                        member->kind == NodeKind::AtomDecl   ||
                        member->kind == NodeKind::FluxDecl ||
                        member->kind == NodeKind::GlobalDecl) {
                        // Qualified declaration (Geo::LIMIT vs
                        // Physics::LIMIT are distinct globals; the
                        // old unqualified lowering emitted two C++
                        // globals with one name on XIL and silently
                        // aliased them on native). Bare references
                        // inside the realm resolve back through
                        // known_globals in lower_name_ref, and
                        // qualified references (Geo::LIMIT) name
                        // the same global directly.
                        auto qualified = std::make_shared<ASTNode>(*member);
                        qualified->value = prefix + "::" + member->value;
                        lower_top(qualified);
                        continue;
                    }
                    if (member->kind == NodeKind::ForgeDecl ||
                        member->kind == NodeKind::NexusDecl ||
                        member->kind == NodeKind::EnumDecl) {
                        auto qualified = std::make_shared<ASTNode>(*member);
                        qualified->value = prefix + "::" + member->value;
                        lower_top(qualified);
                        continue;
                    }
                    if (member->kind == NodeKind::PulseDecl ||
                        member->kind == NodeKind::AsyncPulseDecl) {
                        auto qualified = std::make_shared<ASTNode>(*member);
                        qualified->value = prefix + "::" + member->value;
                        lower_top(qualified);
                        continue;
                    }
                    if (member->kind == NodeKind::RealmDecl) {
                        // Nested realm: qualify its own name with the
                        // outer prefix, then let the recursive call
                        // qualify its members with the combined name.
                        auto qualified = std::make_shared<ASTNode>(*member);
                        qualified->value = prefix + "::" + member->value;
                        lower_top(qualified);
                        continue;
                    }
                    if (member->kind == NodeKind::ImplDecl) {
                        // impl Type { ... } inside a realm: qualify
                        // the receiver type name so methods land under
                        // e.g. "Geometry::Vector2::method" matching
                        // how the type itself was declared above.
                        auto qualified = std::make_shared<ASTNode>(*member);
                        if (member->extra.find("::") == std::string::npos)
                            qualified->extra = prefix + "::" + member->extra;
                        lower_top(qualified);
                        continue;
                    }
                    // LinkStmt/UseDecl/other: no declaration to
                    // qualify, dispatch as-is (most are no-ops at the
                    // top-level switch already).
                    lower_top(member);
                }
                break;
            }

            case NodeKind::PulseDecl:
            case NodeKind::AsyncPulseDecl: {
                std::string   fn_name   = top->value.empty() ? "main" : top->value;
                std::string   fn_prefix = IRBuilder::realm_prefix_of(fn_name);
                std::string   qret      = builder.qualify_type(top->extra2, fn_prefix);
                IRType        ret       = map_type(qret);
                std::vector<IRParam> params;
                bool has_body = false;
                for (auto& c : top->children) {
                    if (!c) continue;
                    if (c->kind == NodeKind::FieldDecl) {
                        IRParam p;
                        p.name = c->value;
                        std::string qp = builder.qualify_type(c->extra, fn_prefix);
                        p.type = map_type(qp);
                        p.type_name = preserved_type_name(p.type, qp);
                        params.push_back(std::move(p));
                    } else if (c->kind == NodeKind::Block) {
                        has_body = true;
                    }
                }
                bool is_async = (top->kind == NodeKind::AsyncPulseDecl);
                std::string ret_type_name = preserved_type_name(ret, qret);
                builder.begin_function(fn_name, ret, params, is_async, ret_type_name);

                if (!has_body) {
                    // Body-less pulse decl: this is a stdlib/runtime
                    // signature declaration (e.g. `pulse abs(x: float)
                    // -> float` in library/math/math.xh), NOT a real
                    // extern "C" FFI symbol. Marking these is_extern
                    // previously caused generated C++ to redeclare
                    // functions like abs() with a conflicting extern
                    // "C" signature, colliding with <cstdlib>. The
                    // implementation is supplied by the injected
                    // runtime, so the C++ emitter must skip emitting
                    // any declaration or body for it.
                    builder.cur_fn->is_signature_only = true;
                    builder.cur_fn  = nullptr;
                    builder.cur_blk = nullptr;
                    break;
                }

                // Typed parameters are variables with a known type too. var_types
                // used to be filled only from atom/shadow declarations, so inside
                // `pulse total(v: Vec<int>)` the receiver `v` had no tracked type
                // and `v.get(i)` / `v.len()` were not recognised as Vec methods
                // (lowered as ordinary calls, which left an unresolved register
                // and failed in C++). Register them before the body is lowered
                // and put the previous map back afterwards so one function's
                // parameter names never leak into the next.
                auto saved_var_types = builder.var_types;
                auto saved_aliases = builder.binding_aliases;
                auto saved_loops = builder.loop_stack;
                auto saved_frames = builder.scope_frames;
                auto saved_live = builder.live_global_aliases;
                bool saved_isolation = builder.name_isolation;
                bool saved_self_ptr = builder.self_is_ptr;
                builder.binding_aliases.clear();
                builder.live_global_aliases.clear();
                builder.name_isolation = false;
                builder.loop_stack.clear();
                builder.scope_frames.clear();
                builder.self_is_ptr = false;
                for (auto& c : top->children) {
                    if (!c || c->kind != NodeKind::FieldDecl || c->value.empty() || c->extra.empty()) continue;
                    std::string pty = builder.qualify_type(
                        c->extra, IRBuilder::realm_prefix_of(fn_name));
                    for (;;) {   // ownership qualifiers change passing, not the type
                        if (pty.compare(0, 4, "own ") == 0)          pty = pty.substr(4);
                        else if (pty.compare(0, 4, "ref ") == 0)     pty = pty.substr(4);
                        else if (pty.compare(0, 8, "mut_ref ") == 0) pty = pty.substr(8);
                        else break;
                    }
                    if (pty != "auto") builder.var_types[c->value] = pty;
                }
                // Lower body block
                for (auto& c : top->children) {
                    if (c && c->kind == NodeKind::Block) {
                        lower_block(*c, builder);
                    }
                }
                // Implicit return void if no return stmt
                if (ret == IRType::Void)
                    builder.emit(IROpcode::Ret, "", {"void"});
                builder.var_types = std::move(saved_var_types);
                builder.binding_aliases = std::move(saved_aliases);
                builder.live_global_aliases = std::move(saved_live);
                builder.name_isolation = saved_isolation;
                builder.loop_stack = std::move(saved_loops);
                builder.scope_frames = std::move(saved_frames);
                builder.self_is_ptr = saved_self_ptr;
                // Reset so the next top-level node (if it's a bare
                // statement, not another declaration) correctly
                // triggers creation of its own implicit main() rather
                // than silently appending into this function's last
                // block — that was a real bug: top-level statements
                // following any pulse decl would leak into whichever
                // function happened to be lowered immediately before
                // them, since cur_fn/cur_blk were never cleared.
                builder.cur_fn  = nullptr;
                builder.cur_blk = nullptr;
                break;
            }

            case NodeKind::ExternDecl: {
                // FFI declaration: register the symbol so callers can
                // reference it, but emit no blocks/body — the actual
                // definition lives in an externally linked object
                // (C library, Rust cdylib, etc.), not in this module.
                IRFunction fn;
                fn.name      = top->value;
                fn.ret_type  = map_type(top->extra2);
                fn.ret_type_name = preserved_type_name(fn.ret_type, top->extra2);
                fn.is_extern = true;
                // top->extra carries the ABI string parsed after the
                // `extern` keyword (see parse_extern_decl / extra =
                // abi), defaulting to "C" there already — mirror that
                // default here too rather than leaving it empty.
                fn.extern_abi = top->extra.empty() ? "C" : top->extra;
                for (auto& c : top->children) {
                    if (!c || c->kind != NodeKind::FieldDecl) continue;
                    IRParam p;
                    p.name = c->value;
                    p.type = map_type(c->extra);
                    p.type_name = preserved_type_name(p.type, c->extra);
                    fn.params.push_back(std::move(p));
                }
                builder.mod.functions.push_back(std::move(fn));
                break;
            }

            case NodeKind::UnsafeBlock: {
                // Top-level unsafe block: lower its contents as if the
                // wrapper weren't there. Declarations inside (e.g. an
                // extern decl wrapped in unsafe{}) are re-dispatched
                // through this same top-level pass.
                if (!top->children.empty() && top->children[0]) {
                    for (auto& inner : top->children[0]->children) {
                        if (inner) lower_top(inner);
                    }
                }
                break;
            }

            case NodeKind::ImplDecl: {
                for (auto& method : top->children) {
                    if (!method) continue;
                    std::string mname = top->extra + "::" + method->value;
                    std::string mprefix = IRBuilder::realm_prefix_of(top->extra);
                    std::string qmret = builder.qualify_type(method->extra2, mprefix);
                    IRType      mret  = map_type(qmret);
                    std::string mret_type_name = preserved_type_name(mret, qmret);
                    std::vector<IRParam> mparams;
                    IRParam self_p; self_p.name = "self"; self_p.type = IRType::Ptr;
                    self_p.type_name = top->extra; // implicit self, receiver's realm/type name
                    mparams.push_back(std::move(self_p));
                    for (auto& p : method->children) {
                        if (!p || p->kind != NodeKind::FieldDecl) continue;
                        // An explicit `self` parameter (now parseable
                        // — see parse_field_decl's SELF handling) is
                        // already covered by the implicit self_p
                        // injected above; including it a second time
                        // here would produce a method taking self
                        // twice. Whether the method was written with
                        // an explicit `self` or without one (both are
                        // valid — see the nexus method-declaration
                        // convention, which never writes it), exactly
                        // one self parameter should exist in the
                        // lowered signature.
                        if (p->value == "self") continue;
                        IRParam mp;
                        mp.name = p->value;
                        std::string qp = builder.qualify_type(p->extra, mprefix);
                        mp.type = map_type(qp);
                        mp.type_name = preserved_type_name(mp.type, qp);
                        mparams.push_back(std::move(mp));
                    }
                    builder.begin_function(mname, mret, mparams, false, mret_type_name);
                    auto saved_var_types = builder.var_types;
                    auto saved_aliases = builder.binding_aliases;
                    auto saved_loops = builder.loop_stack;
                    auto saved_frames = builder.scope_frames;
                    auto saved_live = builder.live_global_aliases;
                    bool saved_isolation = builder.name_isolation;
                    bool saved_self_ptr = builder.self_is_ptr;
                    builder.binding_aliases.clear();
                    builder.live_global_aliases.clear();
                    builder.name_isolation = false;
                    builder.loop_stack.clear();
                    builder.scope_frames.clear();
                    builder.self_is_ptr = true;
                    builder.var_types["self"] = top->extra; // for obj.method() resolution inside this method's own body
                    for (auto& prm : mparams) {
                        if (prm.name == "self" || prm.type_name.empty()) continue;
                        builder.var_types[prm.name] =
                            fntype::strip_qualifiers(prm.type_name);
                    }
                    for (auto& c : method->children) {
                        if (c && c->kind == NodeKind::Block) lower_block(*c, builder);
                    }
                    if (mret == IRType::Void) builder.emit(IROpcode::Ret, "", {"void"});
                    builder.var_types = std::move(saved_var_types);
                    builder.binding_aliases = std::move(saved_aliases);
                    builder.live_global_aliases = std::move(saved_live);
                    builder.name_isolation = saved_isolation;
                    builder.loop_stack = std::move(saved_loops);
                    builder.scope_frames = std::move(saved_frames);
                    builder.self_is_ptr = saved_self_ptr;
                    builder.cur_fn  = nullptr;
                    builder.cur_blk = nullptr;
                }
                break;
            }

            case NodeKind::Block: {
                // The only shape of top-level Block the parser
                // produces is the `extern "C" { pulse a(...)  pulse
                // b(...)  ... }` block form (see parse_extern_decl's
                // L_BRACE branch) — each child is its own ExternDecl.
                // This case was previously missing entirely from
                // lower_top, so a block-form extern group fell into
                // the generic `default:` branch below and got wrapped
                // in an implicit main() instead of being registered
                // as real function declarations — every symbol
                // declared inside `extern "C" { ... }` silently
                // vanished from compiled output (an unqualified call
                // to any of them then failed with "was not declared
                // in this scope", since no forward declaration for it
                // ever got emitted). The semantic analyzer already
                // had the equivalent unwrap logic (see its own
                // `case NodeKind::Block` in collect_one_declaration);
                // this brings IR lowering in line with it.
                for (auto& c : top->children) {
                    if (c && c->kind == NodeKind::ExternDecl) lower_top(c);
                }
                break;
            }

            // Top-level statements → wrap in implicit main
            default: {
                if (builder.cur_fn == nullptr ||
                    builder.cur_fn->name != "main") {
                    builder.begin_implicit_main();
                }
                lower_stmt(*top, builder);
                break;
            }
        }
    };

    for (auto& top : ast) {
        lower_top(top);
    }

    // Flux globals with aggregate/computed initializers: lower
    // them into __xp_init_globals() in declaration order and call
    // it first thing in main (explicit or implicit), so every
    // backend (XIL C++, native) initializes them before user code
    // runs — the same contract the LLVM backend's pending-init
    // prologue and the transpiler's deferred global emission give.
    if (!builder.pending_global_inits.empty()) {
        auto pending = builder.pending_global_inits;
        builder.pending_global_inits.clear();
        builder.begin_function("__xp_init_globals", IRType::Void, {}, false);
        auto saved_var_types = builder.var_types;
        auto saved_aliases = builder.binding_aliases;
        auto saved_live = builder.live_global_aliases;
        bool saved_isolation = builder.name_isolation;
        builder.binding_aliases.clear();
        builder.live_global_aliases.clear();
        builder.name_isolation = false;
        for (auto& p : pending) {
            // Bare references in the initializer resolve against
            // the global's own realm, as they would in source.
            std::string saved_name = builder.cur_fn->name;
            size_t cc = p.name.rfind("::");
            if (cc != std::string::npos)
                builder.cur_fn->name = p.name.substr(0, cc) + "::__xp_init_globals";
            std::string v = lower_expr(*p.init, builder);
            builder.cur_fn->name = saved_name;
            builder.emit(IROpcode::Store, "", {v, "%" + p.name},
                         "global_init");
        }
        builder.emit(IROpcode::Ret, "", {"void"});
        builder.var_types = std::move(saved_var_types);
        builder.binding_aliases = std::move(saved_aliases);
        builder.live_global_aliases = std::move(saved_live);
        builder.name_isolation = saved_isolation;
        builder.cur_fn = nullptr;
        builder.cur_blk = nullptr;
        // Call it at main entry; create the implicit main if the
        // program has none (declarations only).
        IRFunction* main_fn = nullptr;
        for (auto& f : builder.mod.functions)
            if (f.name == "main" && !f.blocks.empty()) { main_fn = &f; break; }
        if (!main_fn) {
            builder.begin_implicit_main();
            main_fn = builder.cur_fn;
            builder.cur_fn = nullptr;
            builder.cur_blk = nullptr;
        }
        IRInstr call;
        call.op = IROpcode::Call;
        call.dest = "%__xp_init_result";
        call.extra = "__xp_init_globals";
        main_fn->blocks[0].instrs.insert(
            main_fn->blocks[0].instrs.begin(), call);
    }

    // Implicit main return 0 (resumed even when a pulse declaration
    // was the last top-level node lowered).
    if (builder.implicit_main_idx >= 0) {
        builder.begin_implicit_main();
        builder.emit(IROpcode::Ret, "", {"0"});
    }

    eliminate_proven_bounds_checks(builder.mod);
    return builder.mod;
}

// ── IR Text Dump ─────────────────────────────────────────────
std::string dump_ir(const IRModule& mod) {
    std::ostringstream out;
    out << "; XPhage IR Module: " << mod.name << "\n";
    out << "; Generated by xphage_middle v" << xphage::VERSION << "\n\n";

    // Imports
    for (auto& imp : mod.imports)
        out << "@import \"" << imp << "\"\n";
    if (!mod.imports.empty()) out << "\n";

    // Types
    for (auto& td : mod.types) {
        out << (td.is_abstract ? "nexus " : "forge ") << td.name << " {\n";
        for (auto& f : td.fields)
            out << "  field " << ir_type_str(f.type) << " " << f.name << "\n";
        for (auto& m : td.methods)
            out << "  method " << m << "\n";
        out << "}\n\n";
    }

    // Globals
    for (auto& g : mod.globals) {
        out << (g.is_const ? "@const " : "@global ")
            << (g.is_flux ? "flux " : "")
            << ir_type_str(g.type) << " @" << g.name;
        if (!g.init_value.empty()) out << " = " << g.init_value;
        out << "\n";
    }
    if (!mod.globals.empty()) out << "\n";

    // Functions
    for (auto& fn : mod.functions) {
        out << (fn.is_async ? "async " : "") << "fn @" << fn.name << "(";
        bool first = true;
        for (auto& p : fn.params) {
            if (!first) out << ", ";
            out << ir_type_str(p.type) << " %" << p.name;
            first = false;
        }
        out << ") -> " << ir_type_str(fn.ret_type) << " {\n";

        for (auto& blk : fn.blocks) {
            out << blk.label << ":\n";
            for (auto& ins : blk.instrs) {
                out << "  ";
                if (!ins.dest.empty()) out << ins.dest << " = ";
                out << ir_opcode_name(ins.op);
                for (auto& op : ins.operands) out << " " << op;
                if (!ins.ty.empty()) out << " ; ty=" << ins.ty;
                if (!ins.from_ty.empty()) out << " ; from=" << ins.from_ty;
                if (!ins.extra.empty()) out << " ; " << ins.extra;
                out << "\n";
            }
        }
        out << "}\n\n";
    }
    return out.str();
}


} // namespace xphage::middle
