// Lysogen Phase 4 — Tri-Modular Trust Zone analysis.
// See zone.hpp for the model. Ideas are XPhage's own; the
// research basis (capability security, reference capabilities,
// unsafe-surface auditing) is cited in the Lysogen design doc.
#include "../include/zone.hpp"

#include <algorithm>
#include <functional>
#include <map>
#include <set>

namespace xphage::interface {

static std::string normalized(std::string p) {
    for (auto& c : p) if (c == '\\') c = '/';
    // Declarative .xui lowering parses generated source under
    // "<path>.xui.lowered.xp"; attribute it back to the .xui.
    const std::string suffix = ".lowered.xp";
    if (p.size() > suffix.size() &&
        p.compare(p.size() - suffix.size(), suffix.size(), suffix) == 0)
        p = p.substr(0, p.size() - suffix.size());
    return p;
}

Zone zone_of_path(const std::string& path) {
    std::string p = normalized(path);
    auto ends = [&](const char* ext) {
        std::string e = ext;
        return p.size() >= e.size() &&
               p.compare(p.size() - e.size(), e.size(), e) == 0;
    };
    if (ends(".xp0")) return Zone::Engine;
    if (ends(".xh"))  return Zone::Logic;
    if (ends(".xui")) return Zone::UI;
    if (ends(".xp"))  return Zone::Beginner;
    return Zone::Unknown;
}

const char* zone_name(Zone z) {
    switch (z) {
        case Zone::Logic:    return "Logic (.xh)";
        case Zone::UI:       return "UI (.xui)";
        case Zone::Engine:   return "Engine (.xp0)";
        case Zone::Beginner: return "Beginner (.xp)";
        default:             return "Unknown";
    }
}

bool is_stdlib_path(const std::string& path) {
    std::string p = normalized(path);
    if (p.empty() || p[0] != '/') p = "/" + p;
    // .../library/<mod>/<mod>.xh
    const std::string marker = "/library/";
    auto pos = p.rfind(marker);
    if (pos == std::string::npos) return false;
    std::string rest = p.substr(pos + marker.size());
    auto slash = rest.find('/');
    if (slash == std::string::npos) return false;
    std::string mod = rest.substr(0, slash);
    return rest == mod + "/" + mod + ".xh";
}

namespace {

struct FileStats {
    std::string path;
    Zone zone = Zone::Unknown;
    bool stdlib = false;
    int extern_decls = 0, extern_calls = 0, unsafe_blocks = 0;
    int raw_pointers = 0, ambient = 0, flux = 0, quantum = 0;
    int mut_ref_crossings = 0, placement = 0;
    // Phase 6: FFI contracts + Echo/task spawn surface.
    int ffi_contracts = 0, ffi_uncontracted = 0, spawn_sites = 0;
    int surface() const {
        return extern_decls + extern_calls + unsafe_blocks +
               raw_pointers + ambient;
    }
};

bool contains(const std::string& s, const char* needle) {
    return s.find(needle) != std::string::npos;
}
bool is_raw_ptr_type(const std::string& t) {
    return contains(t, "*mut") || contains(t, "*const");
}
bool restricted(Zone z) { return z == Zone::Logic || z == Zone::UI; }

} // namespace

ZoneAnalysis analyze_zones(const Program& prog) {
    ZoneAnalysis out;
    std::map<std::string, FileStats> files; // by normalized path
    auto stats_for = [&](const std::string& raw_path) -> FileStats& {
        std::string p = normalized(raw_path);
        auto& st = files[p];
        if (st.path.empty()) {
            st.path = p;
            st.zone = zone_of_path(p);
            st.stdlib = is_stdlib_path(p);
        }
        return st;
    };

    // Pass 1: extern names + pulse/flux declaration zones, so a
    // call site can be judged against where its target lives.
    // Only user-declared externs are findings at call sites:
    // calling a stdlib extern API (e.g. math `sqrt`, declared
    // extern inside the trusted stdlib) is ordinary API use;
    // that surface is counted on the stdlib file itself.
    std::set<std::string> extern_names, all_extern_names;
    std::map<std::string, Zone> pulse_zone, flux_zone;
    std::function<void(const ASTNodePtr&)> collect = [&](const ASTNodePtr& n) {
        if (!n) return;
        Zone z = zone_of_path(n->span.file);
        if (n->kind == NodeKind::ExternDecl && !n->value.empty()) {
            all_extern_names.insert(n->value);
            if (!is_stdlib_path(n->span.file))
                extern_names.insert(n->value);
        }
        if ((n->kind == NodeKind::PulseDecl ||
             n->kind == NodeKind::AsyncPulseDecl) && !n->value.empty() &&
            !pulse_zone.count(n->value))
            pulse_zone[n->value] = z;
        if (n->kind == NodeKind::FluxDecl && !n->value.empty() &&
            !flux_zone.count(n->value))
            flux_zone[n->value] = z;
        for (auto& c : n->children) collect(c);
    };
    for (auto& n : prog) collect(n);

    auto issue = [&](const char* code, const ASTNodePtr& n, Zone z,
                     const std::string& msg) {
        out.issues.push_back({code, normalized(n->span.file),
                              n->span.line ? n->span.line : 1, z, msg});
    };

    std::map<std::string, int> crossings; // "Logic -> Engine" call counts
    int flux_cross_writes = 0;

    // Pass 2: per-node capability walk. `top` marks program
    // top level for placement checks.
    std::function<void(const ASTNodePtr&, bool)> walk =
        [&](const ASTNodePtr& n, bool top) {
        if (!n) return;
        Zone z = zone_of_path(n->span.file);
        if (z == Zone::Unknown) { // synthesized nodes etc.
            for (auto& c : n->children) walk(c, false);
            return;
        }
        FileStats& st = stats_for(n->span.file);
        // Compiler-generated declarative-.xui lowering
        // (build_<Screen>/absorb_event taking `mut_ref Fusion`,
        // synthesized main's xprt_arg externs) is trusted
        // generated code, not user capability: counted in the
        // report, never a finding. User handler statements
        // inside those bodies are still checked.
        const bool generated =
            n->span.file.find(".lowered.xp") != std::string::npos &&
            ((n->kind == NodeKind::PulseDecl &&
              (n->value.rfind("build_", 0) == 0 ||
               n->value == "absorb_event" || n->value == "main")) ||
             (n->kind == NodeKind::ExternDecl &&
              n->value.rfind("xprt_arg_", 0) == 0));
        const bool trust = st.stdlib || generated;
        // Findings are generated for restricted zones and for the
        // Beginner zone; the caller shows Beginner findings only
        // under --zone=strict, so existing .xp projects stay silent.
        const bool restr = (restricted(z) || z == Zone::Beginner) && !trust;
        const std::string zn = zone_name(z);

        switch (n->kind) {
            case NodeKind::ExternDecl: {
                st.extern_decls++;
                // Phase 6: contract coverage of the FFI surface.
                bool risky = is_raw_ptr_type(n->extra2);
                for (auto& c : n->children)
                    if (c && c->kind == NodeKind::FieldDecl &&
                        (is_raw_ptr_type(c->extra) ||
                         contains(c->extra, "pulse(")))
                        risky = true;
                if (n->attrs.count("ffi_contract")) st.ffi_contracts++;
                else if (risky) st.ffi_uncontracted++;
                }
                if (restr)
                    issue("XP3010", n, z,
                        "extern (FFI) declaration `" + n->value +
                        "` in the " + zn + " zone: foreign code is an "
                        "Engine-zone capability. Declare it in a .xp0 "
                        "file and expose a safe pulse to this zone, so "
                        "the unsafe surface stays in one auditable place");
                break;
            case NodeKind::UnsafeBlock:
                st.unsafe_blocks++;
                if (restr)
                    issue("XP3011", n, z,
                        "`unsafe` block in the " + zn + " zone: raw "
                        "capability belongs in the Engine zone (.xp0). "
                        "Move it behind a safe pulse signature "
                        "(copy / own / ref / handle) and call that");
                break;
            case NodeKind::BypassStmt: case NodeKind::ProcExpr:
            case NodeKind::EnvExpr: case NodeKind::GlobExpr:
            case NodeKind::EtherStmt:
                st.ambient++;
                if (restr) {
                    const char* what =
                        n->kind == NodeKind::BypassStmt ? "`bypass` (shell command)" :
                        n->kind == NodeKind::ProcExpr   ? "`proc` (shell command)" :
                        n->kind == NodeKind::EnvExpr    ? "`env` (environment read)" :
                        n->kind == NodeKind::GlobExpr   ? "`glob` (filesystem scan)" :
                                                          "`ether` (network send)";
                    issue("XP3012", n, z,
                        std::string(what) + " in the " + zn + " zone: "
                        "ambient authority (shell, environment, "
                        "filesystem, network) is an Engine-zone "
                        "capability. Pass the value in as data from "
                        ".xp0 instead, so this zone stays pure and "
                        "testable");
                }
                break;
            case NodeKind::QuantumStmt:
                st.quantum++;
                break;
            case NodeKind::FluxDecl:
                st.flux++;
                break;
            case NodeKind::CallExpr: {
                // Callee is children[0] (Identifier for a plain
                // pulse call, MemberExpr for a method call).
                std::string callee;
                if (!n->children.empty() && n->children[0] &&
                    n->children[0]->kind == NodeKind::Identifier)
                    callee = n->children[0]->value;
                static const std::set<std::string> kSpawnSites = {
                    "task_spawn", "echo_spawn", "echo_spawn_cancellable",
                    "echo_str_spawn", "echo_float_spawn", "echo_bool_spawn",
                    "echo_agg_spawn", "echo_scope_spawn", "task_map_int"};
                if (kSpawnSites.count(callee)) st.spawn_sites++;
                if (!callee.empty() &&
                    (extern_names.count(callee) ||
                     (trust && all_extern_names.count(callee)))) {
                    st.extern_calls++;
                    if (restr)
                        issue("XP3010", n, z,
                            "call to extern (FFI) pulse `" + callee +
                            "` from the " + zn + " zone: wrap the "
                            "foreign call in an Engine-zone (.xp0) "
                            "pulse with a safe signature and call the "
                            "wrapper");
                } else if (!callee.empty() && pulse_zone.count(callee)) {
                    Zone dz = pulse_zone[callee];
                    if (dz != Zone::Unknown && dz != z)
                        crossings[std::string(zone_name(z)) + " -> " +
                                  zone_name(dz)]++;
                }
                break;
            }
            case NodeKind::AssignExpr: {
                // Writing another zone's flux directly bypasses
                // the boundary; counted for the report.
                if (!n->children.empty() && n->children[0] &&
                    n->children[0]->kind == NodeKind::Identifier) {
                    auto it = flux_zone.find(n->children[0]->value);
                    if (it != flux_zone.end() && it->second != z &&
                        restricted(it->second))
                        flux_cross_writes++;
                }
                break;
            }
            case NodeKind::PulseDecl: case NodeKind::AsyncPulseDecl: {
                if (!trust && (restricted(z) || z == Zone::Beginner)) {
                    if (contains(n->extra2, "mut_ref")) {
                        st.mut_ref_crossings++;
                        issue("XP3014", n, z,
                            "pulse `" + n->value + "` in the " + zn +
                            " zone returns `mut_ref`: a mutable alias "
                            "must not escape its zone. Return a copy, "
                            "an `own` value, an immutable `ref`, or a "
                            "generational handle instead");
                    }
                    if (z == Zone::UI) {
                        for (auto& c : n->children) {
                            if (c && c->kind == NodeKind::FieldDecl &&
                                contains(c->extra, "mut_ref")) {
                                st.mut_ref_crossings++;
                                issue("XP3014", n, z,
                                    "UI pulse `" + n->value +
                                    "` takes `mut_ref` parameter `" +
                                    c->value + "`: the UI zone must not "
                                    "hold a mutable alias of Logic/Engine "
                                    "data. Pass a copy, a `ref`, a handle, "
                                    "or mutate through `flux`/an event");
                                break;
                            }
                        }
                    }
                }
                break;
            }
            default: break;
        }

        // Raw pointer types / address-of / dereference anywhere
        // in a type-bearing slot.
        bool raw = is_raw_ptr_type(n->extra) || is_raw_ptr_type(n->extra2) ||
                   (n->kind == NodeKind::UnaryOp &&
                    (n->value == "&" || n->value == "*"));
        if (raw && n->kind != NodeKind::ExternDecl) {
            st.raw_pointers++;
            if (restr)
                issue("XP3011", n, z,
                    "raw pointer in the " + zn + " zone: pointers are "
                    "an Engine-zone (.xp0) capability. Cross the zone "
                    "boundary with a copy, `own`, `ref`, or a "
                    "generational handle instead");
        }

        // Placement (top level only): execution/UI declarations
        // in the wrong layer. This is the coded form of the
        // long-standing layer warnings.
        if (top && !trust) {
            if (z == Zone::Logic) {
                switch (n->kind) {
                    case NodeKind::BeamStmt: case NodeKind::BypassStmt:
                    case NodeKind::QuantumStmt: case NodeKind::IfStmt:
                    case NodeKind::WhileStmt: case NodeKind::ForStmt:
                    case NodeKind::EmitStmt: case NodeKind::AbsorbStmt:
                        st.placement++;
                        issue("XP3013", n, z,
                            "execution statement at the top level of a "
                            ".xh (Logic) file: Logic declares, Engine "
                            "(.xp0) executes. Move it into a pulse body "
                            "or into the .xp0 file");
                        break;
                    case NodeKind::FusionDecl: case NodeKind::StrandDecl:
                        st.placement++;
                        issue("XP3013", n, z,
                            "UI declaration in a .xh (Logic) file: "
                            "screens belong in the UI zone (.xui)");
                        break;
                    default: break;
                }
            } else if (z == Zone::UI) {
                switch (n->kind) {
                    case NodeKind::BeamStmt: case NodeKind::IfStmt:
                    case NodeKind::WhileStmt: case NodeKind::ForStmt:
                        st.placement++;
                        issue("XP3013", n, z,
                            "execution code at the top level of a .xui "
                            "(UI) file: the UI zone declares screens "
                            "and flux state; execution belongs in "
                            "Engine (.xp0) or an event handler");
                        break;
                    default: break;
                }
            }
        }

        for (auto& c : n->children) walk(c, false);
    };
    for (auto& n : prog) walk(n, true);

    // Deduplicate identical findings (a raw-pointer type can be
    // seen on both a declaration and its type slot).
    std::sort(out.issues.begin(), out.issues.end(),
              [](const ZoneIssue& a, const ZoneIssue& b) {
                  if (a.path != b.path) return a.path < b.path;
                  if (a.line != b.line) return a.line < b.line;
                  return a.code < b.code;
              });
    out.issues.erase(std::unique(out.issues.begin(), out.issues.end(),
              [](const ZoneIssue& a, const ZoneIssue& b) {
                  return a.path == b.path && a.line == b.line &&
                         a.code == b.code && a.message == b.message;
              }), out.issues.end());

    // ── Unsafe-surface report ────────────────────────────────
    std::string r = "XPhage unsafe-surface report (Lysogen Phase 4+6, "
                    "Tri-Modular Trust Zone)\n";
    int tot_surface = 0, tot_restricted_surface = 0;
    for (auto& [path, st] : files) {
        if (st.zone == Zone::Unknown) continue;
        r += "\n" + path + "  [" + zone_name(st.zone) +
             (st.stdlib ? ", stdlib trusted" : "") + "]\n";
        r += "  extern decls " + std::to_string(st.extern_decls) +
             ", extern calls " + std::to_string(st.extern_calls) +
             ", unsafe blocks " + std::to_string(st.unsafe_blocks) +
             ", raw pointers " + std::to_string(st.raw_pointers) +
             ", ambient authority " + std::to_string(st.ambient) +
             ", flux " + std::to_string(st.flux) +
             ", quantum " + std::to_string(st.quantum) + "\n";
        r += "  ffi contracts " + std::to_string(st.ffi_contracts) +
             ", uncontracted pointer/callback externs " +
             std::to_string(st.ffi_uncontracted) +
             ", task/Echo spawn sites " +
             std::to_string(st.spawn_sites) + "\n";
        r += "  unsafe surface " + std::to_string(st.surface()) +
             ", placement findings " + std::to_string(st.placement) +
             ", mut_ref crossings " +
             std::to_string(st.mut_ref_crossings) + "\n";
        tot_surface += st.surface();
        if (restricted(st.zone) && !st.stdlib)
            tot_restricted_surface += st.surface();
    }
    if (!crossings.empty()) {
        r += "\nZone-crossing calls (caller -> declaration):\n";
        for (auto& [k, v] : crossings)
            r += "  " + k + ": " + std::to_string(v) + "\n";
    }
    r += "\nCross-zone flux writes: " +
         std::to_string(flux_cross_writes) + "\n";
    r += "Total unsafe surface: " + std::to_string(tot_surface) +
         " (restricted Logic/UI zones, excluding stdlib: " +
         std::to_string(tot_restricted_surface) + ")\n";
    r += "Findings: " + std::to_string(out.issues.size()) +
         " (XP3010-XP3014; warnings by default, errors under "
         "--zone=strict)\n";
    out.report = r;
    return out;
}

} // namespace xphage::interface
