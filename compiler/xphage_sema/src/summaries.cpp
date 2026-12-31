// xphage_sema — summaries (split from semantic_analyzer.cpp, structural refactor 2026-12-22)
#include <cctype>
#include <climits>
#include "trait_expand.hpp"
#include "semantic_analyzer.hpp"
#include "sema_detail.hpp"
#include "xphage/fn_type.hpp"
#include <sstream>
#include <unordered_set>
#include <algorithm>
#include <functional>
#include <fstream>

namespace xphage::sema {

using diag::Diagnostic;
using diag::Severity;
using namespace detail;


// ── Lysogen summaries ─────────────────────────────────────────────
// Computed from pulse/method bodies before body checking, by
// fixpoint iteration over the whole program (summaries only grow,
// so recursion and mutual recursion converge). The walker is
// purely syntactic over the AST plus the declaration tables: it
// emits no diagnostics and touches no moved state. It records
// return-borrow sources, parameter mutation/escape/move, method
// self-mutation, and a thread-share class for Echo (recorded
// only in Phase 1; structured-concurrency checking is a later
// phase, so no new error is raised from thread_share).
namespace {

struct LysSources {
    std::set<int> params;
    std::set<int> value_params; // by-value/own param copies
    bool self = false;
    bool global = false;
    bool local = false;
    bool unknown = false;
    void merge(const LysSources& o) {
        params.insert(o.params.begin(), o.params.end());
        value_params.insert(o.value_params.begin(), o.value_params.end());
        self = self || o.self;
        global = global || o.global;
        local = local || o.local;
        unknown = unknown || o.unknown;
    }
    bool empty() const {
        return params.empty() && !self && !global && !local && !unknown;
    }
};

struct LysBinding {
    enum Kind { Param, Self, Global, Local, Borrow } kind = Local;
    int param_idx = -1;
    std::string type;
    LysSources sources; // for Borrow bindings
    // Region sources of a by-value local's initializer, so a
    // returned local keeps the region it was built from
    // (`shadow w = v` returns in v's region, not the caller's).
    LysSources value_sources;
    // Let-bound lambda literal for region-summary inference;
    // cleared on reassignment.
    ASTNodePtr lambda;
    // Closure-typed fields initialised from a visible
    // lambda (spawn literal, a let-bound lambda, another
    // field, or a maker's closure return summary), by
    // field name; a field reassignment erases its entry,
    // a whole-binding reassignment clears the map. This
    // is what lets `return h.score` carry the field
    // closure's summary across the return boundary —
    // closures and records are both region values
    // (Tofte & Talpin, POPL 1994).
    std::map<std::string, ASTNodePtr> field_lambdas;
    // Closure field of a parameter this binding holds
    // (`shadow f = h.score`, `h` a parameter): parameter
    // index + field name, -1 when none. Cleared with the
    // lambda summary on reassignment.
    int param_field_param = -1;
    std::string param_field_name;
    // Closure field of `self` this binding holds
    // (`shadow f = self.score` in a method); empty when
    // none. Cleared with the lambda summary on
    // reassignment.
    std::string self_field_name;
    // Returned-receiver source this binding holds:
    // -1 = self, >= 0 = parameter index, -2 = none.
    // Cleared on reassignment like the lambda summary.
    int receiver_source = -2;
};

struct LysDecl {
    ASTNodePtr node;
    std::string key;       // pulse_summaries_ key
    std::string alias_key; // bare-name key (first declaration wins)
    std::string method_key; // method_sigs_ key, when a method/assoc
    std::string realm_prefix;
    bool is_method = false;
};

template <typename Summary>
bool lys_summary_equal(const Summary& a, const Summary& b) {
    return a.known == b.known && a.returns_borrow == b.returns_borrow &&
           a.return_param_sources == b.return_param_sources &&
           a.return_self == b.return_self &&
           a.return_global == b.return_global &&
           a.return_local == b.return_local &&
           a.return_unknown == b.return_unknown &&
           a.mutates_params == b.mutates_params &&
           a.escapes_params == b.escapes_params &&
           a.stores_params == b.stores_params &&
           a.moves_params == b.moves_params &&
           a.mutates_self == b.mutates_self &&
           a.thread_share == b.thread_share &&
           a.allocates_aggregate == b.allocates_aggregate &&
           a.calls_unknown == b.calls_unknown &&
           a.stores_self == b.stores_self &&
           a.stores_params_into == b.stores_params_into &&
           a.stores_params_via_closure ==
               b.stores_params_via_closure &&
           a.return_lambda == b.return_lambda &&
           a.return_lambda_unknown ==
               b.return_lambda_unknown &&
           a.return_param_field_param ==
               b.return_param_field_param &&
           a.return_param_field_name ==
               b.return_param_field_name &&
           a.return_self_field_name ==
               b.return_self_field_name &&
           a.return_receiver == b.return_receiver &&
           a.return_receiver_unknown ==
               b.return_receiver_unknown &&
           a.return_region_caller == b.return_region_caller &&
           a.return_region_params == b.return_region_params &&
           a.return_region_self == b.return_region_self &&
           a.return_region_global == b.return_region_global &&
           a.return_region_unknown == b.return_region_unknown &&
           a.param_types == b.param_types &&
           a.return_type == b.return_type;
}



} // namespace

void SemanticAnalyzer::compute_summaries(const Program& prog) {
    pulse_summaries_.clear();
    std::vector<LysDecl> decls;
    std::function<void(const ASTNodePtr&, const std::string&)> collect =
        [&](const ASTNodePtr& n, const std::string& realm_prefix) {
            if (!n) return;
            if (n->kind == NodeKind::RealmDecl) {
                std::string q = realm_prefix + n->value + "::";
                for (auto& c : n->children) collect(c, q);
                return;
            }
            if (n->kind == NodeKind::ImplDecl && !n->extra.empty()) {
                std::string recv_full = n->extra.substr(0, n->extra.find('<'));
                if (recv_full.find("::") == std::string::npos &&
                    !realm_prefix.empty())
                    recv_full = realm_prefix + recv_full;
                std::string recv = recv_full;
                size_t cc = recv.rfind("::");
                if (cc != std::string::npos) recv = recv.substr(cc + 2);
                for (auto& m : n->children) {
                    if (!m || (m->kind != NodeKind::PulseDecl &&
                               m->kind != NodeKind::MethodDecl) ||
                        m->value.empty())
                        continue;
                    bool has_self = false;
                    for (auto& c : m->children)
                        if (c && c->kind == NodeKind::FieldDecl &&
                            c->value == "self")
                            has_self = true;
                    LysDecl d;
                    d.node = m;
                    d.key = recv_full + "::" + m->value;
                    d.alias_key = recv + "::" + m->value;
                    d.method_key = d.key;
                    d.realm_prefix = realm_prefix;
                    d.is_method = !(m->kind == NodeKind::PulseDecl && !has_self);
                    decls.push_back(std::move(d));
                }
                return;
            }
            if ((n->kind == NodeKind::PulseDecl ||
                 n->kind == NodeKind::AsyncPulseDecl) && !n->value.empty()) {
                LysDecl d;
                d.node = n;
                d.key = realm_prefix + n->value;
                d.alias_key = n->value;
                d.realm_prefix = realm_prefix;
                decls.push_back(std::move(d));
                return;
            }
            if (n->kind == NodeKind::ExternDecl && !n->value.empty()) {
                PulseSummary sum;
                std::string q = qualifier_of(n->extra2);
                sum.returns_borrow = (q == "ref" || q == "mut_ref");
                sum.return_unknown = sum.returns_borrow;
                // Extern: unknown region boundary by definition.
                sum.calls_unknown = true;
                sum.return_type = n->extra2.empty() ? "void" : n->extra2;
                sum.decl_file = n->span.file;
                for (auto& c : n->children)
                    if (c && c->kind == NodeKind::FieldDecl &&
                        !c->value.empty() && c->value != "self")
                        sum.param_types.push_back(
                            c->extra.empty() ? "auto" : c->extra);
                pulse_summaries_[realm_prefix + n->value] = sum;
                if (!pulse_summaries_.count(n->value))
                    pulse_summaries_[n->value] = sum;
                return;
            }
            if (n->kind == NodeKind::Block) {
                for (auto& c : n->children) collect(c, realm_prefix);
            }
        };
    for (auto& n : prog) collect(n, "");

    // One summary computation for one declaration, reading the
    // current summaries of callees.
    auto compute_one = [&](const LysDecl& decl) -> PulseSummary {
        PulseSummary sum;
        const ASTNodePtr& node = decl.node;
        std::string ret_type = node->extra2.empty() ? "void" : node->extra2;
        std::string rq = qualifier_of(ret_type);
        sum.returns_borrow = (rq == "ref" || rq == "mut_ref");
        sum.return_type = ret_type;
        sum.decl_file = node->span.file;
        bool has_body = false;
        for (auto& c : node->children)
            if (c && c->kind == NodeKind::Block) has_body = true;
        if (!has_body) {
            sum.return_unknown = sum.returns_borrow;
            return sum;
        }
        sum.known = true;

        using Env = std::unordered_map<std::string, LysBinding>;
        Env base_env;
        std::vector<std::pair<std::string, std::string>> params;
        for (auto& c : node->children) {
            if (!c || c->kind != NodeKind::FieldDecl || c->value.empty())
                continue;
            if (c->value == "self") continue;
            params.push_back({c->value, c->extra.empty() ? "auto" : c->extra});
            sum.param_types.push_back(params.back().second);
        }
        for (size_t i = 0; i < params.size(); i++) {
            LysBinding b;
            b.kind = LysBinding::Param;
            b.param_idx = (int)i;
            b.receiver_source = (int)i;
            b.type = params[i].second;
            base_env[params[i].first] = b;
        }
        if (decl.is_method) {
            LysBinding b;
            b.kind = LysBinding::Self;
            b.receiver_source = -1;
            // Receiver type from the method key ("Geo::Vec2::sum").
            std::string mk = decl.method_key;
            size_t cc = mk.rfind("::");
            b.type = cc == std::string::npos ? "auto" : mk.substr(0, cc);
            base_env["self"] = b;
        }

        std::function<const PulseSummary*(const ASTNodePtr&)> callee_summary =
            [&](const ASTNodePtr& callee) -> const PulseSummary* {
            if (!callee) return nullptr;
            if (callee->kind == NodeKind::Identifier) {
                if (!decl.realm_prefix.empty()) {
                    auto it = pulse_summaries_.find(decl.realm_prefix +
                                                    callee->value);
                    if (it != pulse_summaries_.end()) return &it->second;
                }
                auto it = pulse_summaries_.find(callee->value);
                return it == pulse_summaries_.end() ? nullptr : &it->second;
            }
            if (callee->kind == NodeKind::PathExpr) {
                auto it = pulse_summaries_.find(callee->value);
                if (it != pulse_summaries_.end()) return &it->second;
                size_t cc = callee->value.rfind("::");
                if (cc != std::string::npos) {
                    std::string head = bare_type_name(callee->value.substr(0, cc));
                    std::string last = callee->value.substr(cc + 2);
                    auto mit = method_sigs_.find(head + "::" + last);
                    if (mit != method_sigs_.end()) return &mit->second.summary;
                    auto pit = pulse_summaries_.find(head + "::" + last);
                    if (pit != pulse_summaries_.end()) return &pit->second;
                }
            }
            return nullptr;
        };

        std::function<std::string(const ASTNodePtr&, const Env&)> type_of;
        std::function<LysSources(const ASTNodePtr&, const Env&)> classify;
        std::function<void(const ASTNodePtr&, Env&)> walk;

        auto lookup_binding = [&](const Env& env,
                                  const std::string& name) -> const LysBinding* {
            auto it = env.find(name);
            return it == env.end() ? nullptr : &it->second;
        };
        // Visible lambda behind a closure-field read
        // `h.score`, when `h`'s spawn initialised that
        // field from a visible lambda and it was not
        // reassigned since.
        std::function<ASTNodePtr(const ASTNodePtr&,
                                 const Env&)>
            visible_lambda;
        auto field_lambda_of =
            [&](const ASTNodePtr& e, const Env& env)
            -> ASTNodePtr {
            auto [root, path] = lys_member_path(e);
            if (root.empty()) return nullptr;
            const LysBinding* src =
                lookup_binding(env, root);
            if (!src) return nullptr;
            auto fit = src->field_lambdas.find(path);
            return fit == src->field_lambdas.end()
                       ? nullptr
                       : fit->second;
        };
        // Visible lambda at a field path of a spawn
        // literal, navigating nested spawns
        // (`spawn Outer { inner: spawn Handler { ... } }`
        // at path `inner.score`).
        std::function<ASTNodePtr(const ASTNodePtr&,
                                 const std::string&,
                                 const Env&)>
            spawn_field_lambda =
                [&](const ASTNodePtr& spawn,
                    const std::string& path,
                    const Env& env) -> ASTNodePtr {
            if (!spawn ||
                spawn->kind != NodeKind::SpawnExpr)
                return nullptr;
            size_t dot = path.find('.');
            std::string head = path.substr(0, dot);
            for (auto& child : spawn->children) {
                if (!child) continue;
                auto fit = child->attrs.find("field");
                if (fit == child->attrs.end() ||
                    fit->second != head)
                    continue;
                if (dot == std::string::npos)
                    return visible_lambda(child, env);
                return spawn_field_lambda(
                    child, path.substr(dot + 1), env);
            }
            return nullptr;
        };
        // Summary of a call's callee, resolving a method
        // callee through the receiver's type (the same
        // resolution `sig_of` uses) so a method's
        // self-field summary is visible to forwarding.
        auto call_summary =
            [&](const ASTNodePtr& e, const Env& env)
            -> const PulseSummary* {
            if (!e || e->kind != NodeKind::CallExpr ||
                e->children.empty() || !e->children[0])
                return nullptr;
            const ASTNodePtr& callee = e->children[0];
            if (const PulseSummary* cs =
                    callee_summary(callee))
                return cs;
            if (callee->kind == NodeKind::MemberExpr &&
                !callee->children.empty() &&
                callee->children[0]) {
                std::string recv_type =
                    type_of(callee->children[0], env);
                std::string base;
                split_type_args(
                    fntype::strip_qualifiers(recv_type), base);
                std::string bare = bare_type_name(base);
                auto mit = method_sigs_.find(
                    base + "::" + callee->value);
                if (mit == method_sigs_.end())
                    mit = method_sigs_.find(
                        bare + "::" + callee->value);
                if (mit != method_sigs_.end() &&
                    !mit->second.is_assoc)
                    return &mit->second.summary;
            }
            return nullptr;
        };
        // Returned-receiver source of an expression:
        // -1 = self, >= 0 = parameter, -2 = not exactly
        // a supplied value (fresh, mixed, unknown).
        std::function<int(const ASTNodePtr&, const Env&)>
            receiver_source_of =
                [&](const ASTNodePtr& e, const Env& env)
            -> int {
            if (!e) return -2;
            if (e->kind == NodeKind::Identifier) {
                const LysBinding* src =
                    lookup_binding(env, e->value);
                return src ? src->receiver_source : -2;
            }
            if (e->kind == NodeKind::CallExpr &&
                !e->children.empty())
                if (const PulseSummary* cs =
                        call_summary(e, env))
                    if (cs->known &&
                        !cs->return_receiver_unknown &&
                        cs->return_receiver >= -1) {
                        if (cs->return_receiver == -1) {
                            if (e->children[0]->kind ==
                                    NodeKind::MemberExpr &&
                                !e->children[0]->children
                                     .empty())
                                return receiver_source_of(
                                    e->children[0]
                                        ->children[0],
                                    env);
                            return -2;
                        }
                        int pi = cs->return_receiver;
                        if ((size_t)pi + 1 <
                            e->children.size())
                            return receiver_source_of(
                                e->children[pi + 1], env);
                    }
            return -2;
        };
        // Visible lambda behind any closure-valued
        // expression shape the summary tracks: a literal,
        // a let-bound binding, a closure field, or a
        // maker's closure return summary.
        visible_lambda =
            [&](const ASTNodePtr& e, const Env& env)
            -> ASTNodePtr {
            if (!e) return nullptr;
            if (e->kind == NodeKind::LambdaExpr) return e;
            if (e->kind == NodeKind::Identifier) {
                const LysBinding* src =
                    lookup_binding(env, e->value);
                return src ? src->lambda : nullptr;
            }
            if (e->kind == NodeKind::MemberExpr)
                return field_lambda_of(e, env);
            if (e->kind == NodeKind::CallExpr &&
                !e->children.empty())
                if (const PulseSummary* cs =
                        call_summary(e, env))
                    if (cs->known &&
                        !cs->return_lambda_unknown) {
                        if (cs->return_lambda)
                            return cs->return_lambda;
                        // Self-field summary resolved
                        // against the receiver: a binding
                        // whose field lambda is visible, or
                        // a spawn literal.
                        if (!cs->return_self_field_name
                                 .empty() &&
                            e->children[0]->kind ==
                                NodeKind::MemberExpr &&
                            !e->children[0]->children
                                 .empty()) {
                            const ASTNodePtr& recv =
                                e->children[0]->children[0];
                            if (recv &&
                                recv->kind ==
                                    NodeKind::Identifier) {
                                if (const LysBinding* src =
                                        lookup_binding(
                                            env, recv->value)) {
                                    auto fit =
                                        src->field_lambdas.find(
                                            cs->return_self_field_name);
                                    if (fit !=
                                        src->field_lambdas.end())
                                        return fit->second;
                                }
                            } else if (recv &&
                                       recv->kind ==
                                           NodeKind::SpawnExpr) {
                                if (ASTNodePtr lam =
                                        spawn_field_lambda(
                                            recv,
                                            cs->return_self_field_name,
                                            env))
                                    return lam;
                            }
                        }
                        // Parameter-field summary resolved
                        // against the supplied argument: a
                        // binding whose field lambda is
                        // visible, or a spawn literal.
                        int pi = cs->return_param_field_param;
                        if (pi >= 0 &&
                            (size_t)pi + 1 < e->children.size()) {
                            const ASTNodePtr& arg =
                                e->children[pi + 1];
                            if (arg &&
                                arg->kind ==
                                    NodeKind::Identifier) {
                                if (const LysBinding* src =
                                        lookup_binding(
                                            env, arg->value)) {
                                    auto fit =
                                        src->field_lambdas.find(
                                            cs->return_param_field_name);
                                    if (fit !=
                                        src->field_lambdas.end())
                                        return fit->second;
                                }
                            } else if (arg &&
                                       arg->kind ==
                                           NodeKind::SpawnExpr) {
                                if (ASTNodePtr lam =
                                        spawn_field_lambda(
                                            arg,
                                            cs->return_param_field_name,
                                            env))
                                    return lam;
                            }
                        }
                    }
            return nullptr;
        };
        // Parameter-field source of a closure-valued
        // expression: `h.score` with `h` a parameter, a
        // let-bound copy of one, or a call forwarding
        // another pulse's parameter-field summary from a
        // parameter argument. {-1, ""} when none.
        std::function<std::pair<int, std::string>(
            const ASTNodePtr&, const Env&)>
            param_field_source =
                [&](const ASTNodePtr& e, const Env& env)
            -> std::pair<int, std::string> {
            if (!e) return {-1, ""};
            if (e->kind == NodeKind::MemberExpr) {
                auto [root, path] = lys_member_path(e);
                if (!root.empty()) {
                    const LysBinding* src =
                        lookup_binding(env, root);
                    // A parameter itself, or a let-bound
                    // returned receiver of one
                    // (`shadow a = pick(h)`, then
                    // `return a.score`).
                    if (src && src->receiver_source >= 0 &&
                        !src->field_lambdas.count(path))
                        return {src->receiver_source, path};
                    return {-1, ""};
                }
                // Direct returned receiver:
                // `return pick(h).score`.
                if (!e->children.empty() && e->children[0] &&
                    e->children[0]->kind ==
                        NodeKind::CallExpr) {
                    int rs = receiver_source_of(
                        e->children[0], env);
                    if (rs >= 0) return {rs, e->value};
                }
                return {-1, ""};
            }
            if (e->kind == NodeKind::Identifier) {
                const LysBinding* src =
                    lookup_binding(env, e->value);
                if (src && src->param_field_param >= 0)
                    return {src->param_field_param,
                            src->param_field_name};
                return {-1, ""};
            }
            if (e->kind == NodeKind::CallExpr &&
                !e->children.empty())
                if (const PulseSummary* cs =
                        call_summary(e, env))
                    if (cs->known &&
                        !cs->return_lambda_unknown &&
                        cs->return_param_field_param >= 0 &&
                        (size_t)cs->return_param_field_param +
                                1 <
                            e->children.size()) {
                        const ASTNodePtr& arg = e->children
                            [cs->return_param_field_param + 1];
                        if (arg &&
                            arg->kind ==
                                NodeKind::Identifier) {
                            const LysBinding* src =
                                lookup_binding(env,
                                               arg->value);
                            if (src &&
                                src->kind ==
                                    LysBinding::Param &&
                                !src->field_lambdas.count(
                                    cs->return_param_field_name))
                                return {src->param_idx,
                                        cs->return_param_field_name};
                        }
                    } else if (cs->known &&
                               !cs->return_lambda_unknown &&
                               !cs->return_self_field_name
                                    .empty() &&
                               e->children[0]->kind ==
                                   NodeKind::MemberExpr &&
                               !e->children[0]->children
                                    .empty() &&
                               e->children[0]->children[0] &&
                               e->children[0]->children[0]
                                       ->kind ==
                                   NodeKind::Identifier) {
                        // `return h.extract()`: the
                        // method's self-field summary
                        // forwarded from a parameter
                        // receiver is this pulse's
                        // parameter-field summary.
                        const LysBinding* src =
                            lookup_binding(
                                env,
                                e->children[0]->children[0]
                                    ->value);
                        if (src &&
                            src->kind ==
                                LysBinding::Param &&
                            !src->field_lambdas.count(
                                cs->return_self_field_name))
                            return {src->param_idx,
                                    cs->return_self_field_name};
                    }
            return {-1, ""};
        };
        // Self-field source of a closure-valued
        // expression in a method: `self.score`, a let-bound
        // copy of one, or a call forwarding another
        // method's self-field summary on `self`
        // (`return self.extract()`). "" when none.
        std::function<std::string(const ASTNodePtr&,
                                  const Env&)>
            self_field_source =
                [&](const ASTNodePtr& e, const Env& env)
            -> std::string {
            if (!e) return "";
            if (e->kind == NodeKind::MemberExpr) {
                auto [root, path] = lys_member_path(e);
                if (!root.empty()) {
                    const LysBinding* src =
                        lookup_binding(env, root);
                    // `self` itself, or a let-bound
                    // returned receiver of it
                    // (`shadow a = self.me()`, then
                    // `return a.score`).
                    if (src &&
                        src->receiver_source == -1 &&
                        !src->field_lambdas.count(path))
                        return path;
                    return "";
                }
                // Direct returned receiver:
                // `return self.me().score`.
                if (!e->children.empty() && e->children[0] &&
                    e->children[0]->kind ==
                        NodeKind::CallExpr &&
                    receiver_source_of(e->children[0],
                                       env) == -1)
                    return e->value;
                return "";
            }
            if (e->kind == NodeKind::Identifier) {
                const LysBinding* src =
                    lookup_binding(env, e->value);
                return src ? src->self_field_name
                           : std::string("");
            }
            if (e->kind == NodeKind::CallExpr &&
                !e->children.empty())
                if (const PulseSummary* cs =
                        call_summary(e, env))
                    if (cs->known &&
                        !cs->return_lambda_unknown &&
                        !cs->return_self_field_name.empty() &&
                        e->children[0]->kind ==
                            NodeKind::MemberExpr &&
                        !e->children[0]->children.empty() &&
                        e->children[0]->children[0] &&
                        e->children[0]->children[0]->kind ==
                            NodeKind::Identifier) {
                        const LysBinding* src =
                            lookup_binding(
                                env,
                                e->children[0]->children[0]
                                    ->value);
                        if (src &&
                            src->kind == LysBinding::Self &&
                            !src->field_lambdas.count(
                                cs->return_self_field_name))
                            return cs->return_self_field_name;
                    }
            return "";
        };
        // Field lambdas of a spawn literal / copied
        // binding, for a new binding's field map.
        std::function<void(
            const ASTNodePtr&, const std::string&,
            const Env&, std::map<std::string, ASTNodePtr>&)>
            collect_field_lambdas =
                [&](const ASTNodePtr& spawn,
                    const std::string& prefix,
                    const Env& env,
                    std::map<std::string, ASTNodePtr>& out) {
            for (auto& child : spawn->children) {
                if (!child) continue;
                auto fit = child->attrs.find("field");
                if (fit == child->attrs.end() ||
                    fit->second.empty())
                    continue;
                std::string path = prefix.empty()
                                       ? fit->second
                                       : prefix + "." +
                                             fit->second;
                if (ASTNodePtr lam =
                        visible_lambda(child, env))
                    out[path] = lam;
                // One nesting level: `inner.score` beside
                // the direct fields.
                if (prefix.empty() &&
                    child->kind == NodeKind::SpawnExpr)
                    collect_field_lambdas(child, path, env,
                                          out);
            }
        };
        std::function<std::map<std::string, ASTNodePtr>(
            const ASTNodePtr&, const Env&)>
            field_lambdas_of =
            [&](const ASTNodePtr& init, const Env& env)
            -> std::map<std::string, ASTNodePtr> {
            std::map<std::string, ASTNodePtr> out;
            if (!init) return out;
            if (init->kind == NodeKind::SpawnExpr) {
                collect_field_lambdas(init, "", env, out);
            } else if (init->kind ==
                       NodeKind::Identifier) {
                if (const LysBinding* src =
                        lookup_binding(env, init->value))
                    out = src->field_lambdas;
            } else if (init->kind == NodeKind::CallExpr &&
                       !init->children.empty()) {
                // Returned receiver: `shadow a = h.me()` /
                // `shadow b = pick(h)` holds the supplied
                // value, closure fields included, when the
                // supplied value is a binding or a spawn.
                if (const PulseSummary* cs =
                        call_summary(init, env))
                    if (cs->known &&
                        !cs->return_receiver_unknown &&
                        cs->return_receiver >= -1) {
                        ASTNodePtr supplied;
                        if (cs->return_receiver == -1) {
                            if (init->children[0]->kind ==
                                    NodeKind::MemberExpr &&
                                !init->children[0]->children
                                     .empty())
                                supplied = init->children[0]
                                               ->children[0];
                        } else if ((size_t)cs
                                           ->return_receiver +
                                       1 <
                                   init->children.size()) {
                            supplied = init->children
                                [cs->return_receiver + 1];
                        }
                        if (supplied)
                            out = field_lambdas_of(supplied,
                                                   env);
                    }
            }
            return out;
        };
        // A reassignment inside a branch/loop/block may
        // install a different closure on only some paths:
        // after the construct, the pre-construct lambda /
        // field summaries of every assigned root binding
        // no longer apply (the branch environments are
        // copies, so without this kill a return after the
        // join would keep the stale summary). Lambda
        // bodies capture by snapshot and are not scanned.
        auto kill_assigned_summaries =
            [&](const ASTNodePtr& n, Env& env) {
            std::function<void(const ASTNodePtr&)> scan =
                [&](const ASTNodePtr& m) {
                if (!m ||
                    m->kind == NodeKind::LambdaExpr ||
                    m->kind == NodeKind::PulseDecl)
                    return;
                if (m->kind == NodeKind::AssignExpr &&
                    !m->children.empty() && m->children[0]) {
                    const ASTNode* t = m->children[0].get();
                    while (t &&
                           (t->kind ==
                                NodeKind::MemberExpr ||
                            t->kind ==
                                NodeKind::IndexExpr) &&
                           !t->children.empty() &&
                           t->children[0])
                        t = t->children[0].get();
                    if (t && t->kind ==
                                 NodeKind::Identifier) {
                        auto it = env.find(t->value);
                        if (it != env.end()) {
                            it->second.lambda = nullptr;
                            it->second.field_lambdas.clear();
                            it->second.param_field_param = -1;
                            it->second.param_field_name.clear();
                            it->second.self_field_name.clear();
                            it->second.receiver_source = -2;
                        }
                    }
                }
                for (auto& c : m->children) scan(c);
            };
            scan(n);
        };
        auto is_global_name = [&](const std::string& name) {
            auto* sym = symtab_.lookup(name);
            return sym && sym->kind == SymbolKind::Variable &&
                   sym->is_global_storage;
        };
        // Root binding of a place chain, or nullptr.
        std::function<const LysBinding*(const ASTNodePtr&, const Env&)> root_binding =
            [&](const ASTNodePtr& n, const Env& env) -> const LysBinding* {
            if (!n) return nullptr;
            if (n->kind == NodeKind::Identifier)
                return lookup_binding(env, n->value);
            if ((n->kind == NodeKind::MemberExpr ||
                 n->kind == NodeKind::IndexExpr) && !n->children.empty())
                return root_binding(n->children[0], env);
            return nullptr;
        };
        auto root_is_global = [&](const ASTNodePtr& n, const Env& env) {
            const ASTNode* r = n.get();
            while (r && (r->kind == NodeKind::MemberExpr ||
                         r->kind == NodeKind::IndexExpr) &&
                   !r->children.empty() && r->children[0])
                r = r->children[0].get();
            if (!r) return false;
            if (r->kind == NodeKind::PathExpr) return true;
            return r->kind == NodeKind::Identifier &&
                   !lookup_binding(env, r->value) && is_global_name(r->value);
        };

        struct SigInfo {
            bool have = false;
            std::vector<std::string> param_types;
            std::string return_type;
            const PulseSummary* summary = nullptr;
            bool is_method = false;
            bool mutates_self = false;
            bool is_enum_ctor = false;
        };
        std::function<SigInfo(const ASTNodePtr&, const Env&)> sig_of =
            [&](const ASTNodePtr& call, const Env& env) -> SigInfo {
            SigInfo info;
            if (!call || call->children.empty() || !call->children[0])
                return info;
            auto& callee = call->children[0];
            info.summary = callee_summary(callee);
            if (info.summary) info.mutates_self = info.summary->mutates_self;
            if (callee->kind == NodeKind::Identifier) {
                Symbol* sym = nullptr;
                if (!decl.realm_prefix.empty())
                    sym = symtab_.lookup(decl.realm_prefix + callee->value);
                if (!sym) sym = symtab_.lookup(callee->value);
                if (sym && sym->fn_sig) {
                    info.have = true;
                    info.param_types = sym->fn_sig->param_types;
                    info.return_type = sym->fn_sig->return_type;
                } else if (const LysBinding* b = lookup_binding(env, callee->value)) {
                    if (fntype::is_fn_type(b->type))
                        info.have = fntype::split_fn_type(
                            b->type, info.param_types, info.return_type);
                } else if (sym && fntype::is_fn_type(sym->type)) {
                    info.have = fntype::split_fn_type(
                        sym->type, info.param_types, info.return_type);
                }
                return info;
            }
            if (callee->kind == NodeKind::PathExpr) {
                size_t cc = callee->value.rfind("::");
                std::string last = cc == std::string::npos
                    ? callee->value : callee->value.substr(cc + 2);
                std::string head = cc == std::string::npos
                    ? "" : bare_type_name(callee->value.substr(0, cc));
                auto mit = method_sigs_.find(head + "::" + last);
                if (mit != method_sigs_.end() && mit->second.is_assoc) {
                    info.have = true;
                    info.param_types = mit->second.sig.param_types;
                    info.return_type = mit->second.sig.return_type;
                    info.summary = &mit->second.summary;
                    return info;
                }
                if (auto* sym = symtab_.lookup(callee->value)
                                    ? symtab_.lookup(callee->value)
                                    : symtab_.lookup(last)) {
                    if (sym->fn_sig) {
                        info.have = true;
                        info.param_types = sym->fn_sig->param_types;
                        info.return_type = sym->fn_sig->return_type;
                        return info;
                    }
                }
                if (cc != std::string::npos) {
                    std::string enum_name = callee->value.substr(0, cc);
                    auto eit = enum_decl_nodes_.find(enum_name);
                    if (eit != enum_decl_nodes_.end()) {
                        info.have = true;
                        info.is_enum_ctor = true;
                        info.return_type = enum_name;
                        for (auto& v : eit->second->children)
                            if (v && v->kind == NodeKind::EnumVariant &&
                                v->value == last)
                                for (auto& p : v->children)
                                    info.param_types.push_back(p ? p->extra : "auto");
                    }
                }
                return info;
            }
            if (callee->kind == NodeKind::MemberExpr &&
                !callee->children.empty()) {
                info.is_method = true;
                auto& obj = callee->children[0];
                if ((obj->kind == NodeKind::Identifier ||
                     obj->kind == NodeKind::PathExpr)) {
                    auto eit = enum_decl_nodes_.find(obj->value);
                    auto* osym = symtab_.lookup(obj->value);
                    if (eit != enum_decl_nodes_.end() &&
                        (!osym || osym->kind == SymbolKind::Enum)) {
                        info.have = true;
                        info.is_method = false;
                        info.is_enum_ctor = true;
                        info.return_type = obj->value;
                        for (auto& v : eit->second->children)
                            if (v && v->kind == NodeKind::EnumVariant &&
                                v->value == callee->value)
                                for (auto& p : v->children)
                                    info.param_types.push_back(p ? p->extra : "auto");
                        return info;
                    }
                }
                std::string recv_type = type_of(obj, env);
                std::string base;
                auto targs = split_type_args(fntype::strip_qualifiers(recv_type), base);
                std::string bare = bare_type_name(base);
                auto mit = method_sigs_.find(base + "::" + callee->value);
                if (mit == method_sigs_.end())
                    mit = method_sigs_.find(bare + "::" + callee->value);
                if (mit != method_sigs_.end() && !mit->second.is_assoc) {
                    info.have = true;
                    info.param_types = mit->second.sig.param_types;
                    for (auto& pt : info.param_types)
                        pt = substitute_type_words(pt, mit->second.type_params, targs);
                    info.return_type = substitute_type_words(
                        mit->second.sig.return_type, mit->second.type_params, targs);
                    info.summary = &mit->second.summary;
                    info.mutates_self = mit->second.summary.mutates_self;
                    return info;
                }
                const std::string& m = callee->value;
                if (bare == "Vec" && targs.size() == 1) {
                    info.have = true;
                    if (m == "get" || m == "at" || m == "pop" ||
                        m == "remove_at" || m == "first" || m == "last" ||
                        m == "set")
                        info.return_type = targs[0];
                    else if (m == "len" || m == "size") info.return_type = "int";
                    else if (m == "is_empty") info.return_type = "bool";
                    else if (m == "push" || m == "clear" || m == "reserve") info.return_type = "void";
                    else info.have = false;
                    if (m == "push") info.param_types = {targs[0]};
                    if (m == "reserve") info.param_types = {"int"};
                    if (m == "set") info.param_types = {"int", targs[0]};
                } else if (bare == "Map" && targs.size() == 2) {
                    info.have = true;
                    if (m == "get" || m == "get_or" || m == "set")
                        info.return_type = targs[1];
                    else if (m == "has" || m == "is_empty") info.return_type = "bool";
                    else if (m == "len" || m == "size" || m == "remove")
                        info.return_type = "int";
                    else if (m == "keys") info.return_type = "Vec<" + targs[0] + ">";
                    else if (m == "values") info.return_type = "Vec<" + targs[1] + ">";
                    else if (m == "clear") info.return_type = "void";
                    else info.have = false;
                    if (m == "set") info.param_types = {targs[0], targs[1]};
                } else if (bare == "Set" && targs.size() == 1) {
                    info.have = true;
                    if (m == "add" || m == "has" || m == "is_empty")
                        info.return_type = "bool";
                    else if (m == "len" || m == "size" || m == "remove")
                        info.return_type = "int";
                    else if (m == "to_vec") info.return_type = "Vec<" + targs[0] + ">";
                    else if (m == "clear") info.return_type = "void";
                    else info.have = false;
                    if (m == "add") info.param_types = {targs[0]};
                } else if (fntype::strip_qualifiers(recv_type) == "str") {
                    info.have = true;
                    if (m == "len" || m == "char_len_at") info.return_type = "int";
                    else if (m == "byte_at") info.return_type = "u8";
                    else if (m == "char_at") info.return_type = "char";
                    else if (m == "slice") info.return_type = "str";
                    else info.have = false;
                }
                return info;
            }
            std::string callee_type = type_of(callee, env);
            if (fntype::is_fn_type(callee_type))
                info.have = fntype::split_fn_type(
                    callee_type, info.param_types, info.return_type);
            return info;
        };

        type_of = [&](const ASTNodePtr& n, const Env& env) -> std::string {
            if (!n) return "auto";
            switch (n->kind) {
                case NodeKind::Identifier: {
                    if (const LysBinding* b = lookup_binding(env, n->value))
                        return b->type;
                    if (auto* sym = symtab_.lookup(n->value))
                        if (sym->kind == SymbolKind::Variable) return sym->type;
                    return "auto";
                }
                case NodeKind::PathExpr: {
                    size_t cc = n->value.rfind("::");
                    std::string last = cc == std::string::npos
                        ? n->value : n->value.substr(cc + 2);
                    if (auto* sym = symtab_.lookup(n->value)
                                        ? symtab_.lookup(n->value)
                                        : symtab_.lookup(last))
                        if (sym->kind == SymbolKind::Variable) return sym->type;
                    return "auto";
                }
                case NodeKind::MemberExpr: {
                    if (n->children.empty()) return "auto";
                    auto& obj = n->children[0];
                    if ((obj->kind == NodeKind::Identifier ||
                         obj->kind == NodeKind::PathExpr) &&
                        enum_decl_nodes_.count(obj->value))
                        return obj->value;
                    std::string obj_type = type_of(obj, env);
                    bool is_index = !n->value.empty() &&
                        std::all_of(n->value.begin(), n->value.end(),
                                    [](unsigned char c) { return std::isdigit(c); });
                    if (is_index) {
                        auto elems = tuple_elem_types(obj_type);
                        size_t idx = (size_t)std::stoul(n->value);
                        return idx < elems.size() ? elems[idx] : "auto";
                    }
                    std::string base;
                    auto targs = split_type_args(fntype::strip_qualifiers(obj_type), base);
                    std::string bare = bare_type_name(base);
                    auto fit = forge_fields_.find(base);
                    if (fit == forge_fields_.end()) fit = forge_fields_.find(bare);
                    if (fit != forge_fields_.end()) {
                        auto it = fit->second.find(n->value);
                        if (it != fit->second.end()) {
                            std::vector<std::string> tparams;
                            auto tpit = forge_tparams_.find(bare);
                            if (tpit != forge_tparams_.end()) tparams = tpit->second;
                            return substitute_type_words(it->second, tparams, targs);
                        }
                    }
                    return "auto";
                }
                case NodeKind::IndexExpr: {
                    if (n->children.empty()) return "auto";
                    std::string rt = type_of(n->children[0], env);
                    std::string base;
                    auto args = split_type_args(fntype::strip_qualifiers(rt), base);
                    if (base == "Vec" && args.size() == 1) return args[0];
                    return "auto";
                }
                case NodeKind::SpawnExpr:
                    return n->value.empty() ? "auto" : n->value;
                case NodeKind::CallExpr: {
                    SigInfo info = sig_of(n, env);
                    return info.have && !info.return_type.empty()
                        ? info.return_type : "auto";
                }
                case NodeKind::IntLit: return "int";
                case NodeKind::FloatLit: return "float";
                case NodeKind::BoolLit: return "bool";
                case NodeKind::CharLit: return "char";
                case NodeKind::StringLit:
                case NodeKind::FStringLit: return "str";
                case NodeKind::CastExpr:
                    return n->extra.empty() ? "auto" : n->extra;
                case NodeKind::UnaryOp:
                    if (n->value == "!" || n->value == "not") return "bool";
                    return n->children.empty() ? "auto" : type_of(n->children[0], env);
                case NodeKind::BinaryOp: {
                    const std::string& op = n->value;
                    if (op == "==" || op == "!=" || op == "<" || op == "<=" ||
                        op == ">" || op == ">=" || op == "&&" || op == "||" ||
                        op == "and" || op == "or")
                        return "bool";
                    if (n->children.size() < 2) return "auto";
                    std::string lt = type_of(n->children[0], env);
                    std::string rt = type_of(n->children[1], env);
                    if (lt == "str" && rt == "str" && op == "+") return "str";
                    return lt != "auto" ? lt : rt;
                }
                default:
                    return "auto";
            }
        };

        classify = [&](const ASTNodePtr& n, const Env& env) -> LysSources {
            LysSources out;
            if (!n) { out.unknown = true; return out; }
            switch (n->kind) {
                case NodeKind::Identifier: {
                    if (const LysBinding* b = lookup_binding(env, n->value)) {
                        switch (b->kind) {
                            case LysBinding::Param: {
                                std::string q = qualifier_of(b->type);
                                if (q == "ref" || q == "mut_ref")
                                    out.params.insert(b->param_idx);
                                else {
                                    out.local = true; // own/by-value copy dies here
                                    out.value_params.insert(b->param_idx);
                                }
                                return out;
                            }
                            case LysBinding::Self: out.self = true; return out;
                            case LysBinding::Global: out.global = true; return out;
                            case LysBinding::Borrow: return b->sources;
                            case LysBinding::Local:
                                if (!b->value_sources.empty())
                                    return b->value_sources;
                                out.local = true; return out;
                        }
                    }
                    if (is_global_name(n->value)) { out.global = true; return out; }
                    out.unknown = true;
                    return out;
                }
                case NodeKind::PathExpr:
                    out.global = true; // realm global/const storage
                    return out;
                case NodeKind::MemberExpr:
                    return n->children.empty() ? out
                                               : classify(n->children[0], env);
                case NodeKind::IndexExpr:
                    // Element read is a value copy: a ref to it
                    // borrows a temporary in this pulse, never
                    // the container's storage. An aggregate
                    // element copy may still share the
                    // container's region, so keep both sources.
                    out.local = true;
                    if (!n->children.empty())
                        out.merge(classify(n->children[0], env));
                    return out;
                case NodeKind::CallExpr: {
                    // Summarised lambda literal: result region
                    // is fresh and/or a forwarded argument.
                    if (!n->children.empty() && n->children[0]) {
                        ASTNodePtr lambda_node;
                        auto& c0 = n->children[0];
                        if (c0->kind == NodeKind::LambdaExpr)
                            lambda_node = c0;
                        else if (c0->kind == NodeKind::Identifier)
                            if (const LysBinding* b =
                                    lookup_binding(env, c0->value))
                                lambda_node = b->lambda;
                        if (lambda_node) {
                            LambdaRegion lr =
                                lambda_region_summary(lambda_node);
                            if (lr.return_fresh) out.local = true;
                            for (int idx : lr.return_params)
                                if (idx >= 0 &&
                                    (size_t)idx + 1 < n->children.size())
                                    out.merge(classify(
                                        n->children[idx + 1], env));
                            if (out.empty()) out.local = true;
                            return out;
                        }
                    }
                    SigInfo info = sig_of(n, env);
                    if (!info.have) { out.unknown = true; return out; }
                    std::string q = qualifier_of(info.return_type);
                    if (q != "ref" && q != "mut_ref") {
                        // Aggregate result: its region is the
                        // callee's inferred return region. A
                        // fresh value lives in the caller's
                        // region; a forwarded parameter keeps
                        // that argument's region; an unknown
                        // callee's result region is unknown,
                        // never guessed caller-local.
                        if (lys_is_scalar(info.return_type)) {
                            out.local = true;
                            return out;
                        }
                        if (info.is_enum_ctor) {
                            out.local = true;
                            for (size_t i = 1; i < n->children.size(); i++)
                                out.merge(classify(n->children[i], env));
                            return out;
                        }
                        if (info.summary && info.summary->known) {
                            const PulseSummary& cs = *info.summary;
                            if (cs.return_region_caller) out.local = true;
                            if (cs.return_region_global) out.global = true;
                            if (cs.return_region_unknown) out.unknown = true;
                            auto& ccallee = n->children[0];
                            if (cs.return_region_self && info.is_method &&
                                ccallee->kind == NodeKind::MemberExpr &&
                                !ccallee->children.empty())
                                out.merge(classify(ccallee->children[0], env));
                            for (int idx : cs.return_region_params)
                                if (idx >= 0 &&
                                    (size_t)idx + 1 < n->children.size())
                                    out.merge(classify(n->children[idx + 1], env));
                            if (out.empty()) out.local = true;
                            return out;
                        }
                        // Builtin collection/str method: fresh
                        // value in the caller's region.
                        if (info.is_method && !n->children.empty() &&
                            n->children[0]->kind == NodeKind::MemberExpr) {
                            std::string rt = type_of(
                                n->children[0]->children.empty()
                                    ? nullptr : n->children[0]->children[0],
                                env);
                            std::string rbase;
                            split_type_args(fntype::strip_qualifiers(rt), rbase);
                            std::string rbare = bare_type_name(rbase);
                            if (rbare == "Vec" || rbare == "Map" ||
                                rbare == "Set" ||
                                fntype::strip_qualifiers(rt) == "str") {
                                out.local = true;
                                return out;
                            }
                        }
                        out.unknown = true;
                        return out;
                    }
                    auto& callee = n->children[0];
                    if (info.summary && info.summary->known &&
                        !info.summary->return_unknown) {
                        const PulseSummary& s = *info.summary;
                        if (s.return_local) out.local = true;
                        if (s.return_global) out.global = true;
                        if (s.return_self && info.is_method &&
                            callee->kind == NodeKind::MemberExpr &&
                            !callee->children.empty())
                            out.merge(classify(callee->children[0], env));
                        for (int idx : s.return_param_sources)
                            if (idx >= 0 && (size_t)idx + 1 < n->children.size())
                                out.merge(classify(n->children[idx + 1], env));
                        return out;
                    }
                    // Conservative: any borrow argument may be forwarded.
                    if (info.is_method && callee->kind == NodeKind::MemberExpr &&
                        !callee->children.empty())
                        out.merge(classify(callee->children[0], env));
                    for (size_t i = 0; i < info.param_types.size() &&
                                       i + 1 < n->children.size(); i++) {
                        std::string pq = qualifier_of(info.param_types[i]);
                        if (pq == "ref" || pq == "mut_ref")
                            out.merge(classify(n->children[i + 1], env));
                    }
                    if (out.empty()) out.unknown = true;
                    return out;
                }
                case NodeKind::AssignExpr:
                    return n->children.size() >= 2
                        ? classify(n->children[1], env) : out;
                case NodeKind::CastExpr:
                case NodeKind::AwaitExpr:
                case NodeKind::PropagateExpr:
                    out.local = true;
                    if (!n->children.empty())
                        out.merge(classify(n->children[0], env));
                    return out;
                case NodeKind::SpawnExpr:
                case NodeKind::TupleExpr:
                    // Fresh aggregate in the caller's region,
                    // holding its fields/elements by value: a
                    // parameter field keeps its region too.
                    out.local = true;
                    for (auto& c : n->children)
                        out.merge(classify(c, env));
                    return out;
                default:
                    out.local = true; // literal/binary: fresh value
                    return out;
            }
        };

        // Record a store of `src` beyond the current expression.
        // With a known target region (self, or one parameter)
        // the store is region-relative: it is safe exactly
        // when the target outlives the argument. A fresh
        // spawn/tuple/enum target defers the decision to where
        // that aggregate itself flows (value_sources tracks it).
        auto note_escape = [&](const LysSources& src, int share,
                               const LysSources* target = nullptr,
                               bool fresh_target = false) {
            if (src.self && !fresh_target) sum.stores_self = true;
            for (int idx : src.params) sum.escapes_params.insert(idx);
            if (!fresh_target) {
                int target_idx = -2; // -2 none, -1 self, else param
                if (target && !target->global && !target->unknown) {
                    std::set<int> tp = target->params;
                    tp.insert(target->value_params.begin(),
                              target->value_params.end());
                    if (target->self && tp.empty()) target_idx = -1;
                    else if (!target->self && tp.size() == 1)
                        target_idx = *tp.begin();
                }
                auto record = [&](int idx) {
                    if (target_idx != -2 && target_idx != idx)
                        sum.stores_params_into[idx].insert(target_idx);
                    else
                        sum.stores_params.insert(idx);
                };
                for (int idx : src.params) record(idx);
                for (int idx : src.value_params) record(idx);
            }
            if (!src.params.empty() || src.self || src.global)
                sum.thread_share = std::max(sum.thread_share, share);
        };
        auto note_mutation_of = [&](const ASTNodePtr& place, const Env& env) {
            if (const LysBinding* b = root_binding(place, env)) {
                if (b->kind == LysBinding::Param &&
                    qualifier_of(b->type) == "mut_ref")
                    sum.mutates_params.insert(b->param_idx);
                else if (b->kind == LysBinding::Self)
                    sum.mutates_self = true;
                else if (b->kind == LysBinding::Borrow)
                    for (int idx : b->sources.params)
                        sum.mutates_params.insert(idx);
            } else if (root_is_global(place, env)) {
                sum.thread_share = std::max(sum.thread_share, 2);
            }
        };

        walk = [&](const ASTNodePtr& n, Env& env) {
            if (!n) return;
            switch (n->kind) {
                case NodeKind::Block: {
                    Env inner = env;
                    for (auto& c : n->children) walk(c, inner);
                    kill_assigned_summaries(n, env);
                    return;
                }
                case NodeKind::AtomDecl:
                case NodeKind::ShadowDecl: {
                    ASTNodePtr init = n->children.empty() ? nullptr
                                                          : n->children[0];
                    if (init) walk(init, env);
                    if (n->value.empty()) return;
                    LysBinding b;
                    std::string declared = n->extra;
                    std::string init_type = init ? type_of(init, env) : "auto";
                    b.type = !declared.empty() ? declared : init_type;
                    std::string dq = qualifier_of(declared);
                    std::string iq = qualifier_of(init_type);
                    if (init && (dq == "ref" || dq == "mut_ref" ||
                                 iq == "ref" || iq == "mut_ref")) {
                        b.kind = LysBinding::Borrow;
                        b.sources = classify(init, env);
                    } else {
                        b.kind = LysBinding::Local;
                        if (init) b.value_sources = classify(init, env);
                    }
                    if (init && dq == "own") {
                        if (const LysBinding* rb = root_binding(init, env);
                            rb && rb->kind == LysBinding::Param)
                            sum.moves_params.insert(rb->param_idx);
                    }
                    // Visible lambda summary: a literal, a
                    // copy, a closure-field extraction
                    // (`shadow f = h.score`), or a maker's
                    // closure return summary
                    // (`shadow f = make_reader()`).
                    if (init) {
                        b.lambda = visible_lambda(init, env);
                        b.field_lambdas =
                            field_lambdas_of(init, env);
                        auto pf =
                            param_field_source(init, env);
                        b.param_field_param = pf.first;
                        b.param_field_name = pf.second;
                        b.self_field_name =
                            self_field_source(init, env);
                        b.receiver_source =
                            receiver_source_of(init, env);
                    }
                    env[n->value] = b;
                    return;
                }
                case NodeKind::TupleDestructure: {
                    if (n->children.empty()) return;
                    walk(n->children.back(), env);
                    for (size_t i = 0; i + 1 < n->children.size(); i++) {
                        if (!n->children[i] || n->children[i]->value.empty())
                            continue;
                        LysBinding b;
                        b.kind = LysBinding::Local;
                        b.type = "auto";
                        env[n->children[i]->value] = b;
                    }
                    return;
                }
                case NodeKind::ReturnStmt: {
                    if (n->children.empty() || !n->children[0]) return;
                    walk(n->children[0], env);
                    // Closure return summary (see PulseSummary):
                    // every return path must yield the same
                    // visible lambda literal.
                    if (fntype::is_fn_type(
                            fntype::strip_qualifiers(ret_type))) {
                        auto& rexpr = n->children[0];
                        // Every visible shape counts: a
                        // literal, a let-bound binding, a
                        // closure field (`return h.score`
                        // — the field-return summary), or
                        // a forwarded maker call.
                        ASTNodePtr lam =
                            visible_lambda(rexpr, env);
                        auto pf =
                            param_field_source(rexpr, env);
                        std::string sf =
                            self_field_source(rexpr, env);
                        // Every path must agree: the same
                        // visible lambda, the same
                        // parameter field, or the same
                        // self field. Mixing shapes, or
                        // differing paths, is unknown.
                        bool ok = false;
                        if (lam && pf.first < 0 && sf.empty())
                            ok = !sum.return_lambda ||
                                 sum.return_lambda == lam;
                        else if (!lam && pf.first >= 0 &&
                                 sf.empty())
                            ok = sum.return_param_field_param <
                                     0 ||
                                 (sum.return_param_field_param ==
                                      pf.first &&
                                  sum.return_param_field_name ==
                                      pf.second);
                        else if (!lam && pf.first < 0 &&
                                 !sf.empty())
                            ok = sum.return_self_field_name
                                     .empty() ||
                                 sum.return_self_field_name ==
                                     sf;
                        if (!ok ||
                            (lam &&
                             (sum.return_param_field_param >=
                                  0 ||
                              !sum.return_self_field_name
                                   .empty())) ||
                            (pf.first >= 0 &&
                             (sum.return_lambda ||
                              !sum.return_self_field_name
                                   .empty())) ||
                            (!sf.empty() &&
                             (sum.return_lambda ||
                              sum.return_param_field_param >=
                                  0))) {
                            sum.return_lambda = nullptr;
                            sum.return_param_field_param = -1;
                            sum.return_param_field_name.clear();
                            sum.return_self_field_name.clear();
                            sum.return_lambda_unknown = true;
                        } else if (!sum.return_lambda_unknown) {
                            if (lam) sum.return_lambda = lam;
                            if (pf.first >= 0) {
                                sum.return_param_field_param =
                                    pf.first;
                                sum.return_param_field_name =
                                    pf.second;
                            }
                            if (!sf.empty())
                                sum.return_self_field_name = sf;
                        }
                    }
                    // Returned-receiver agreement: every
                    // return path yields exactly the same
                    // supplied value, or the summary is
                    // unknown and callers stay conservative.
                    {
                        int rs = receiver_source_of(
                            n->children[0], env);
                        if (rs < -1) {
                            sum.return_receiver = -2;
                            sum.return_receiver_unknown = true;
                        } else if (sum.return_receiver == -2 &&
                                   !sum
                                        .return_receiver_unknown) {
                            sum.return_receiver = rs;
                        } else if (sum.return_receiver != rs) {
                            sum.return_receiver = -2;
                            sum.return_receiver_unknown = true;
                        }
                    }
                    LysSources src = classify(n->children[0], env);
                    if (sum.returns_borrow) {
                        sum.return_param_sources.insert(src.params.begin(),
                                                        src.params.end());
                        sum.return_self = sum.return_self || src.self;
                        sum.return_global = sum.return_global || src.global;
                        sum.return_local = sum.return_local || src.local;
                        sum.return_unknown = sum.return_unknown || src.unknown;
                    }
                    // Aggregate return region, inferred from the
                    // body (no annotation): fresh/local values
                    // live in the caller's region, a forwarded
                    // parameter/self/global keeps its region,
                    // anything unprovable stays unknown.
                    if (!lys_is_scalar(ret_type)) {
                        sum.return_region_caller =
                            sum.return_region_caller || src.local;
                        sum.return_region_params.insert(
                            src.params.begin(), src.params.end());
                        sum.return_region_params.insert(
                            src.value_params.begin(),
                            src.value_params.end());
                        sum.return_region_self =
                            sum.return_region_self || src.self;
                        sum.return_region_global =
                            sum.return_region_global || src.global;
                        sum.return_region_unknown =
                            sum.return_region_unknown || src.unknown;
                    }
                    return;
                }
                case NodeKind::IfStmt:
                case NodeKind::ElifStmt: {
                    if (!n->children.empty()) walk(n->children[0], env);
                    for (size_t i = 1; i < n->children.size(); i++) {
                        Env branch = env;
                        walk(n->children[i], branch);
                    }
                    kill_assigned_summaries(n, env);
                    return;
                }
                case NodeKind::ElseStmt: {
                    Env branch = env;
                    for (auto& c : n->children) walk(c, branch);
                    kill_assigned_summaries(n, env);
                    return;
                }
                case NodeKind::WhileStmt: {
                    if (!n->children.empty()) walk(n->children[0], env);
                    Env body = env;
                    for (size_t i = 1; i < n->children.size(); i++)
                        walk(n->children[i], body);
                    kill_assigned_summaries(n, env);
                    return;
                }
                case NodeKind::ForStmt: {
                    ASTNodePtr iter = n->children.empty() ? nullptr
                                                          : n->children[0];
                    if (iter) walk(iter, env);
                    Env body = env;
                    if (!n->value.empty()) {
                        LysBinding b;
                        b.kind = LysBinding::Borrow;
                        b.sources = iter ? classify(iter, env) : LysSources{};
                        std::string it = iter ? type_of(iter, env) : "auto";
                        std::string base;
                        auto args = split_type_args(
                            fntype::strip_qualifiers(it), base);
                        b.type = (base == "Vec" && args.size() == 1)
                            ? args[0] : "auto";
                        body[n->value] = b;
                    }
                    for (size_t i = 1; i < n->children.size(); i++)
                        walk(n->children[i], body);
                    kill_assigned_summaries(n, env);
                    return;
                }
                case NodeKind::ProbeStmt: {
                    ASTNodePtr subject = n->children.empty() ? nullptr
                                                             : n->children[0];
                    if (subject) walk(subject, env);
                    LysSources src = subject ? classify(subject, env)
                                             : LysSources{};
                    for (size_t i = 1; i < n->children.size(); i++) {
                        auto& arm = n->children[i];
                        if (!arm) continue;
                        Env body = env;
                        auto bit = arm->attrs.find("bindings");
                        if (bit != arm->attrs.end()) {
                            size_t start = 0;
                            const std::string& joined = bit->second;
                            while (start <= joined.size()) {
                                size_t comma = joined.find(',', start);
                                std::string name = joined.substr(
                                    start, comma == std::string::npos
                                               ? std::string::npos
                                               : comma - start);
                                if (!name.empty()) {
                                    LysBinding b;
                                    b.kind = LysBinding::Borrow;
                                    b.sources = src;
                                    b.type = "auto";
                                    body[name] = b;
                                }
                                if (comma == std::string::npos) break;
                                start = comma + 1;
                            }
                        }
                        for (auto& c : arm->children) walk(c, body);
                    }
                    kill_assigned_summaries(n, env);
                    return;
                }
                case NodeKind::LambdaExpr: {
                    sum.allocates_aggregate = true; // environment box
                    // Captures snapshot by value: a captured
                    // parameter/self escapes into the closure
                    // environment (thread-share class 1), but
                    // mutation inside the closure touches the
                    // snapshot, not the parameter. Do not walk the
                    // body for return/mutation events.
                    std::unordered_set<std::string> bound;
                    for (size_t i = 0; i + 1 < n->children.size(); i++)
                        if (n->children[i]) bound.insert(n->children[i]->value);
                    std::function<void(const ASTNodePtr&,
                                       std::unordered_set<std::string>&)>
                        scan = [&](const ASTNodePtr& m,
                                   std::unordered_set<std::string>& scope) {
                            if (!m) return;
                            if (m->kind == NodeKind::Identifier) {
                                if (scope.count(m->value)) return;
                                if (const LysBinding* b =
                                        lookup_binding(env, m->value)) {
                                    if (b->kind == LysBinding::Param) {
                                        sum.escapes_params.insert(b->param_idx);
                                        // The environment box may
                                        // outlive the call (returned
                                        // or stored closure), so a
                                        // captured aggregate counts
                                        // as stored for region
                                        // purposes.
                                        sum.stores_params.insert(b->param_idx);
                                        sum.thread_share =
                                            std::max(sum.thread_share, 1);
                                    } else if (b->kind == LysBinding::Self ||
                                               b->kind == LysBinding::Borrow) {
                                        if (b->kind == LysBinding::Self)
                                            sum.stores_self = true;
                                        for (int idx : b->sources.params) {
                                            sum.escapes_params.insert(idx);
                                            sum.stores_params.insert(idx);
                                        }
                                        sum.thread_share =
                                            std::max(sum.thread_share, 1);
                                    }
                                } else if (is_global_name(m->value)) {
                                    sum.thread_share =
                                        std::max(sum.thread_share, 2);
                                }
                                return;
                            }
                            if (m->kind == NodeKind::AtomDecl ||
                                m->kind == NodeKind::ShadowDecl) {
                                for (auto& c : m->children) scan(c, scope);
                                if (!m->value.empty()) scope.insert(m->value);
                                return;
                            }
                            if (m->kind == NodeKind::ForStmt) {
                                if (!m->children.empty())
                                    scan(m->children[0], scope);
                                auto inner = scope;
                                if (!m->value.empty()) inner.insert(m->value);
                                for (size_t i = 1; i < m->children.size(); i++)
                                    scan(m->children[i], inner);
                                return;
                            }
                            if (m->kind == NodeKind::MemberExpr) {
                                if (!m->children.empty())
                                    scan(m->children[0], scope);
                                return;
                            }
                            for (auto& c : m->children) scan(c, scope);
                        };
                    if (!n->children.empty()) scan(n->children.back(), bound);
                    return;
                }
                case NodeKind::AssignExpr: {
                    if (n->children.size() < 2) return;
                    auto& target = n->children[0];
                    auto& rhs = n->children[1];
                    walk(rhs, env);
                    // Index expressions in the target are reads.
                    std::function<void(const ASTNodePtr&)> walk_index =
                        [&](const ASTNodePtr& t) {
                            if (!t) return;
                            if (t->kind == NodeKind::IndexExpr &&
                                t->children.size() >= 2) {
                                walk(t->children[1], env);
                                walk_index(t->children[0]);
                            } else if (t->kind == NodeKind::MemberExpr &&
                                       !t->children.empty()) {
                                walk_index(t->children[0]);
                            }
                        };
                    walk_index(target);
                    bool compound = n->value != "=" && !n->value.empty();
                    if (target->kind == NodeKind::Identifier) {
                        if (const LysBinding* b =
                                lookup_binding(env, target->value)) {
                            if (b->kind == LysBinding::Param &&
                                qualifier_of(b->type) == "mut_ref")
                                sum.mutates_params.insert(b->param_idx);
                            else if (b->kind == LysBinding::Self)
                                sum.mutates_self = true;
                            else if (b->kind == LysBinding::Borrow &&
                                     !compound) {
                                // Re-root the borrow binding.
                                LysBinding nb = *b;
                                nb.sources = classify(rhs, env);
                                nb.lambda =
                                    visible_lambda(rhs, env);
                                nb.field_lambdas =
                                    field_lambdas_of(rhs, env);
                                nb.receiver_source = -2;
                                env[target->value] = nb;
                            } else if (b->kind == LysBinding::Local &&
                                       !compound) {
                                LysBinding nb = *b;
                                nb.value_sources = classify(rhs, env);
                                // A straight-line reassignment
                                // installs the new value's
                                // visible summaries (branch
                                // environments are copies and
                                // kill_assigned_summaries
                                // clears them at the join).
                                nb.lambda =
                                    visible_lambda(rhs, env);
                                nb.field_lambdas =
                                    field_lambdas_of(rhs, env);
                                nb.receiver_source = -2;
                                env[target->value] = nb;
                            }
                        } else if (is_global_name(target->value)) {
                            note_escape(classify(rhs, env), 2);
                        }
                        if (!compound &&
                            qualifier_of(type_of(target, env)) == "own") {
                            if (const LysBinding* rb = root_binding(rhs, env);
                                rb && rb->kind == LysBinding::Param)
                                sum.moves_params.insert(rb->param_idx);
                        }
                    } else {
                        // Field/index store: mutates the root, and
                        // the stored value escapes into it. A
                        // closure-field store erases that
                        // field's summary in this environment.
                        if (!compound &&
                            target->kind ==
                                NodeKind::MemberExpr) {
                            auto [root, path] =
                                lys_member_path(target);
                            auto it = root.empty()
                                          ? env.end()
                                          : env.find(root);
                            if (it != env.end()) {
                                lys_erase_field_path(
                                    it->second.field_lambdas,
                                    path);
                                if (ASTNodePtr lam =
                                        visible_lambda(
                                            rhs, env))
                                    it->second.field_lambdas
                                        [path] = lam;
                                else
                                    for (auto& kv :
                                         field_lambdas_of(
                                             rhs, env))
                                        it->second
                                            .field_lambdas
                                            [path + "." +
                                             kv.first] =
                                            kv.second;
                                // A field store may install
                                // a different closure: the
                                // binding no longer holds
                                // exactly the supplied
                                // receiver/parameter value.
                                it->second.receiver_source =
                                    -2;
                            }
                        }
                        note_mutation_of(target, env);
                        LysSources tgt = classify(target, env);
                        note_escape(classify(rhs, env),
                                    root_is_global(target, env) ? 2 : 1,
                                    &tgt);
                    }
                    return;
                }
                case NodeKind::CallExpr: {
                    if (n->children.empty() || !n->children[0]) return;
                    auto& callee = n->children[0];
                    SigInfo info = sig_of(n, env);
                    // Region boundary: a callee with no summarised
                    // body (closure value, extern, unresolved)
                    // may store an argument — or its own arena
                    // allocation — beyond the call. Builtin
                    // collection/str methods and enum
                    // construction are known shapes, as is panic.
                    bool builtin_method = false;
                    if (info.is_method && callee->kind == NodeKind::MemberExpr &&
                        !callee->children.empty()) {
                        std::string rt = type_of(callee->children[0], env);
                        std::string rbase;
                        split_type_args(fntype::strip_qualifiers(rt), rbase);
                        std::string rbare = bare_type_name(rbase);
                        builtin_method = rbare == "Vec" || rbare == "Map" ||
                            rbare == "Set" ||
                            fntype::strip_qualifiers(rt) == "str";
                    }
                    bool panic_call = callee->kind == NodeKind::Identifier &&
                                      callee->value == "panic";
                    bool thread_call = callee->kind == NodeKind::Identifier &&
                        (callee->value == "task_spawn" ||
                         callee->value == "task_with_lock");
                    // Let-bound lambda literal: summarised body,
                    // known region boundary (see
                    // lambda_region_summary).
                    ASTNodePtr lambda_node =
                        visible_lambda(callee, env);
                    LambdaRegion lambda_region;
                    if (lambda_node)
                        lambda_region =
                            lambda_region_summary(lambda_node);
                    // Calling a closure parameter: no visible
                    // body, but the store effect is conditional
                    // on the closure the caller supplies
                    // (stores_params_via_closure), not an
                    // unconditional unknown store.
                    int closure_param_idx = -1;
                    if (!lambda_node &&
                        callee->kind == NodeKind::Identifier)
                        if (const LysBinding* b =
                                lookup_binding(env, callee->value))
                            if (b->kind == LysBinding::Param &&
                                b->type.find("pulse(") !=
                                    std::string::npos)
                                closure_param_idx = b->param_idx;
                    bool known_callee = info.is_enum_ctor || builtin_method ||
                        panic_call || lambda_node ||
                        (info.summary && info.summary->known);
                    if (!known_callee || thread_call)
                        sum.calls_unknown = true;
                    if (info.summary && info.summary->known &&
                        info.summary->allocates_aggregate)
                        sum.allocates_aggregate = true;
                    if (builtin_method &&
                        (callee->value == "clone" || callee->value == "keys" ||
                         callee->value == "values" ||
                         callee->value == "to_vec" ||
                         callee->value == "split" ||
                         callee->value == "upper" ||
                         callee->value == "lower" ||
                         callee->value == "trim" ||
                         callee->value == "replace" ||
                         callee->value == "slice"))
                        sum.allocates_aggregate = true;
                    if (info.is_method && callee->kind == NodeKind::MemberExpr &&
                        !callee->children.empty()) {
                        auto& recv = callee->children[0];
                        walk(recv, env);
                        bool mutating_builtin =
                            lys_mutating_methods().count(callee->value) > 0;
                        if (mutating_builtin || info.mutates_self)
                            note_mutation_of(recv, env);
                        if (mutating_builtin) {
                            // Stored into the container: escapes
                            // into the receiver's region.
                            LysSources tgt = classify(recv, env);
                            for (size_t i = 1; i < n->children.size(); i++)
                                note_escape(classify(n->children[i], env),
                                            1, &tgt);
                        }
                        if (info.summary && info.summary->known &&
                            info.summary->stores_self)
                            note_escape(classify(recv, env),
                                        info.summary->thread_share);
                        if (!known_callee)
                            note_escape(classify(recv, env), 1);
                    } else if (callee->kind != NodeKind::Identifier &&
                               callee->kind != NodeKind::PathExpr) {
                        walk(callee, env);
                    }
                    for (size_t i = 1; i < n->children.size(); i++) {
                        auto& arg = n->children[i];
                        walk(arg, env);
                        size_t pi = i - 1;
                        if (lambda_node) {
                            if (lambda_region.stores_params.count(
                                    (int)pi))
                                note_escape(classify(arg, env), 1);
                            continue;
                        }
                        if (closure_param_idx >= 0) {
                            LysSources src = classify(arg, env);
                            if (src.self) sum.stores_self = true;
                            if (src.global)
                                sum.thread_share =
                                    std::max(sum.thread_share, 1);
                            for (int idx : src.params) {
                                sum.escapes_params.insert(idx);
                                sum.stores_params_via_closure[idx]
                                    .insert({closure_param_idx,
                                             (int)pi});
                            }
                            for (int idx : src.value_params) {
                                sum.escapes_params.insert(idx);
                                sum.stores_params_via_closure[idx]
                                    .insert({closure_param_idx,
                                             (int)pi});
                            }
                            continue;
                        }
                        if (pi >= info.param_types.size()) continue;
                        std::string pq = qualifier_of(info.param_types[pi]);
                        const LysBinding* rb = root_binding(arg, env);
                        if (info.is_enum_ctor) {
                            note_escape(classify(arg, env), 1,
                                        nullptr, true);
                        } else if (!known_callee || thread_call) {
                            // Unknown/thread boundary: the callee
                            // may store the argument beyond the
                            // call, whatever its qualifier.
                            if (!lys_is_scalar(info.param_types[pi]))
                                note_escape(classify(arg, env),
                                            thread_call ? 2 : 1);
                            if (pq == "mut_ref") note_mutation_of(arg, env);
                        } else if (info.summary && info.summary->known &&
                                   (info.summary->stores_params.count((int)pi) ||
                                    info.summary->stores_params_into.count((int)pi) ||
                                    info.summary->stores_params_via_closure.count((int)pi))) {
                            // Region effect propagates: storing
                            // into a storing callee stores here,
                            // into the target argument's region
                            // when the callee stores relatively.
                            if (info.summary->stores_params.count((int)pi))
                                note_escape(classify(arg, env),
                                            info.summary->thread_share);
                            auto iit = info.summary->stores_params_into
                                           .find((int)pi);
                            if (iit != info.summary->stores_params_into.end())
                                for (int tj : iit->second) {
                                    LysSources tgt;
                                    if (tj == -1 && info.is_method &&
                                        callee->kind == NodeKind::MemberExpr &&
                                        !callee->children.empty())
                                        tgt = classify(callee->children[0], env);
                                    else if (tj >= 0 &&
                                             (size_t)tj + 1 < n->children.size())
                                        tgt = classify(n->children[tj + 1], env);
                                    else
                                        tgt.unknown = true;
                                    note_escape(classify(arg, env),
                                                info.summary->thread_share,
                                                &tgt);
                                }
                            // Conditional store via the
                            // callee's closure parameter: the
                            // closure supplied here decides.
                            // A visible literal/bound lambda is
                            // summarised; forwarding this
                            // pulse's own closure parameter
                            // stays conditional; anything else
                            // is an unconditional store.
                            auto vit = info.summary
                                ->stores_params_via_closure
                                .find((int)pi);
                            if (vit != info.summary
                                           ->stores_params_via_closure
                                           .end())
                                for (auto& pr : vit->second) {
                                    int cpi = pr.first;
                                    int pos = pr.second;
                                    ASTNodePtr supplied;
                                    const LysBinding* fwd = nullptr;
                                    if (cpi >= 0 &&
                                        (size_t)cpi + 1 <
                                            n->children.size()) {
                                        auto& cexpr =
                                            n->children[cpi + 1];
                                        if (cexpr &&
                                            cexpr->kind ==
                                                NodeKind::LambdaExpr)
                                            supplied = cexpr;
                                        else if (cexpr &&
                                                 cexpr->kind ==
                                                     NodeKind::Identifier)
                                            if (const LysBinding* b =
                                                    lookup_binding(
                                                        env,
                                                        cexpr->value)) {
                                                supplied = b->lambda;
                                                if (!supplied &&
                                                    b->kind ==
                                                        LysBinding::Param &&
                                                    b->type.find(
                                                        "pulse(") !=
                                                        std::string::npos)
                                                    fwd = b;
                                            }
                                    }
                                    if (supplied) {
                                        LambdaRegion lr =
                                            lambda_region_summary(
                                                supplied);
                                        if (lr.stores_params.count(
                                                pos))
                                            note_escape(
                                                classify(arg, env),
                                                info.summary
                                                    ->thread_share);
                                    } else if (fwd) {
                                        LysSources src =
                                            classify(arg, env);
                                        if (src.self)
                                            sum.stores_self = true;
                                        for (int idx : src.params) {
                                            sum.escapes_params
                                                .insert(idx);
                                            sum.stores_params_via_closure
                                                [idx].insert(
                                                    {fwd->param_idx,
                                                     pos});
                                        }
                                        for (int idx :
                                             src.value_params) {
                                            sum.escapes_params
                                                .insert(idx);
                                            sum.stores_params_via_closure
                                                [idx].insert(
                                                    {fwd->param_idx,
                                                     pos});
                                        }
                                        if (src.params.empty() &&
                                            src.value_params.empty() &&
                                            !src.self)
                                            note_escape(
                                                classify(arg, env),
                                                info.summary
                                                    ->thread_share);
                                    } else {
                                        note_escape(
                                            classify(arg, env),
                                            info.summary
                                                ->thread_share);
                                    }
                                }
                            if (pq == "mut_ref" &&
                                info.summary->mutates_params.count((int)pi))
                                note_mutation_of(arg, env);
                        } else if (pq == "own") {
                            if (rb && rb->kind == LysBinding::Param)
                                sum.moves_params.insert(rb->param_idx);
                            else if (rb && rb->kind == LysBinding::Self)
                                sum.mutates_self = true;
                        } else if (pq == "mut_ref") {
                            bool callee_mutates =
                                !info.summary || !info.summary->known ||
                                info.summary->mutates_params.count((int)pi) > 0;
                            if (callee_mutates) note_mutation_of(arg, env);
                        } else if (pq == "ref") {
                            if (info.summary && info.summary->known &&
                                info.summary->escapes_params.count((int)pi))
                                note_escape(classify(arg, env),
                                            info.summary->thread_share);
                        }
                    }
                    return;
                }
                case NodeKind::SpawnExpr: {
                    sum.allocates_aggregate = true;
                    for (auto& c : n->children) {
                        walk(c, env);
                        note_escape(classify(c, env), 1, nullptr, true);
                    }
                    return;
                }
                case NodeKind::TupleExpr: {
                    for (auto& c : n->children) {
                        walk(c, env);
                        note_escape(classify(c, env), 1, nullptr, true);
                    }
                    return;
                }
                case NodeKind::BinaryOp: {
                    if (n->value == "+" && type_of(n, env) == "str")
                        sum.allocates_aggregate = true;
                    for (auto& c : n->children) walk(c, env);
                    return;
                }
                case NodeKind::PulseDecl:
                case NodeKind::AsyncPulseDecl:
                case NodeKind::AbsorbStmt:
                    return; // separate boundary, summarised on its own
                default: {
                    for (auto& c : n->children) walk(c, env);
                    return;
                }
            }
        };

        Env env = base_env;
        for (auto& c : node->children)
            if (c && c->kind == NodeKind::Block) walk(c, env);
        // A closure-typed return with no visible returned
        // lambda (fallthrough or unresolvable paths) stays
        // unknown; callers keep the conservative summary.
        if (fntype::is_fn_type(
                fntype::strip_qualifiers(ret_type)) &&
            !sum.return_lambda &&
            sum.return_param_field_param < 0 &&
            sum.return_self_field_name.empty())
            sum.return_lambda_unknown = true;
        return sum;
    };

    // Region deepening: mutually recursive pulses generalise
    // by fixpoint over region signatures (Tofte & Talpin
    // region inference, TOPLAS 1998: region variables with
    // generalisation, termination despite polymorphic
    // recursion; Talpin & Jouvelot, JFP 1992). Every
    // declaration starts from a bottom summary (known body,
    // no sources yet) so a not-yet-computed recursive callee
    // contributes nothing instead of polluting the cycle
    // with `unknown`, which summaries-only-grow iteration
    // could never clear. Bare aliases track their claimant
    // every iteration, not only at the end, so a caller
    // through an alias sees the growing signature. The cap
    // bounds iteration; summaries still changing at the cap
    // are widened to unknown rather than trusted.
    std::unordered_map<std::string, size_t> alias_claimant;
    for (size_t i = 0; i < decls.size(); i++) {
        auto& decl = decls[i];
        if (!decl.alias_key.empty() && decl.alias_key != decl.key &&
            !alias_claimant.count(decl.alias_key))
            alias_claimant[decl.alias_key] = i;
        PulseSummary bottom;
        bottom.known = true;
        bottom.return_type =
            decl.node->extra2.empty() ? "void" : decl.node->extra2;
        bottom.decl_file = decl.node->span.file;
        for (auto& c : decl.node->children)
            if (c && c->kind == NodeKind::FieldDecl &&
                !c->value.empty() && c->value != "self")
                bottom.param_types.push_back(
                    c->extra.empty() ? "auto" : c->extra);
        if (!pulse_summaries_.count(decl.key))
            pulse_summaries_[decl.key] = bottom;
        if (!decl.method_key.empty()) {
            auto mit = method_sigs_.find(decl.method_key);
            if (mit != method_sigs_.end() &&
                !mit->second.summary.known)
                mit->second.summary.known = true;
        }
    }
    bool converged = false;
    // The cap must exceed the longest call chain: in
    // caller-first declaration order propagation advances
    // one hop per iteration, so a fixed cap silently
    // truncated summaries of chains deeper than it.
    const int iter_cap =
        std::max(100, (int)decls.size() + 2);
    for (int iter = 0; iter < iter_cap; iter++) {
        bool changed = false;
        for (size_t di = 0; di < decls.size(); di++) {
            auto& decl = decls[di];
            PulseSummary next = compute_one(decl);
            auto it = pulse_summaries_.find(decl.key);
            if (it == pulse_summaries_.end() ||
                !lys_summary_equal(it->second, next)) {
                pulse_summaries_[decl.key] = next;
                changed = true;
            }
            if (!decl.alias_key.empty() &&
                decl.alias_key != decl.key &&
                alias_claimant[decl.alias_key] == di)
                pulse_summaries_[decl.alias_key] = next;
            if (!decl.method_key.empty()) {
                auto mit = method_sigs_.find(decl.method_key);
                if (mit != method_sigs_.end() &&
                    !lys_summary_equal(mit->second.summary, next)) {
                    mit->second.summary = next;
                    changed = true;
                }
                // Bare receiver alias (first declaration wins,
                // mirroring method_sigs_ registration).
                if (!decl.alias_key.empty() &&
                    decl.alias_key != decl.method_key) {
                    auto ait = method_sigs_.find(decl.alias_key);
                    if (ait != method_sigs_.end() &&
                        ait->second.summary.known == false &&
                        next.known) {
                        // Only fill an untouched alias; a same-named
                        // method on another receiver keeps its own.
                        bool alias_is_this = true;
                        for (auto& other : decls)
                            if (other.method_key == decl.alias_key)
                                alias_is_this = false;
                        if (alias_is_this) ait->second.summary = next;
                    }
                }
            }
        }
        if (!changed) { converged = true; break; }
    }
    if (!converged) {
        // Widening: a signature still growing at the bound is
        // not trusted as precise; name it unknown.  Every
        // declaration is widened, not only those changed in
        // the final iteration: a caller of a still-growing
        // callee may itself be several hops from the change
        // (a caller-first chain deeper than the cap), and
        // widening only the last-changed summaries left such
        // a caller precise-looking and silently trusted.
        for (auto& decl : decls) {
            auto widen = [](PulseSummary& sum) {
                sum.return_region_unknown = true;
                sum.calls_unknown = true;
                if (sum.returns_borrow) sum.return_unknown = true;
                // The capsule and loan checks read the store
                // and mutate sets, not calls_unknown, for a
                // known callee: a widened summary must say
                // it may store and mutate every parameter
                // (and self), or the escape it was widened
                // for is still silently trusted.
                for (size_t pi = 0;
                     pi < sum.param_types.size(); pi++) {
                    sum.stores_params.insert((int)pi);
                    sum.escapes_params.insert((int)pi);
                    sum.mutates_params.insert((int)pi);
                }
                sum.stores_self = true;
                sum.mutates_self = true;
            };
            auto it = pulse_summaries_.find(decl.key);
            if (it != pulse_summaries_.end()) widen(it->second);
            if (!decl.method_key.empty()) {
                auto mit = method_sigs_.find(decl.method_key);
                if (mit != method_sigs_.end())
                    widen(mit->second.summary);
            }
        }
    }
    // Bare aliases must reflect the converged summary of the
    // first declaration that claimed them.
    std::unordered_set<std::string> claimed;
    for (auto& decl : decls) {
        if (decl.alias_key.empty() || decl.alias_key == decl.key) continue;
        if (!claimed.insert(decl.alias_key).second) continue;
        auto it = pulse_summaries_.find(decl.key);
        if (it != pulse_summaries_.end())
            pulse_summaries_[decl.alias_key] = it->second;
    }
}



namespace {
} // namespace


} // namespace xphage::sema
