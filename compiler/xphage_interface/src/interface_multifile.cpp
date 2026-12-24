// xphage_interface — multi-file compilation (split from interface.cpp, structural refactor 2026-12-22)
#include "interface_detail.hpp"
#include "section_detector.hpp"

using namespace xphage::interface::detail;


// ============================================================
// XPhage .xp Single-File + Smart Multi-File Compilation
// Handles: .xp / .xp0 / .xh / .xui / mixed combinations
// AeonCoreX Lab
// ============================================================

namespace xphage::interface {

enum class FileLayer { Single, Execution, Logic, UI, Unknown };

static FileLayer detect_layer(const std::string& path) {
    std::string ext;
    auto dot = path.find_last_of('.');
    if (dot != std::string::npos) ext = path.substr(dot);
    if (ext == ".xp")  return FileLayer::Single;
    if (ext == ".xp0") return FileLayer::Execution;
    if (ext == ".xh")  return FileLayer::Logic;
    if (ext == ".xui") return FileLayer::UI;
    return FileLayer::Unknown;
}

static Program parse_file(const std::string& path, std::vector<std::string>& errors) {
    std::string src = read_file(path);
    if (src.empty()) { errors.push_back("Cannot open: " + path); return {}; }
    std::string parse_path = path;
    // Compiler-native declarative .xui lowering (xui_lower.hpp):
    // a .xui file with `fusion Name { ... }` screens lowers to
    // builder-API source here, before lex/parse, so every
    // backend and tool sees the same program. Legacy .xui
    // without a declarative screen parses as before.
    if (path.size() > 4 && path.substr(path.size() - 4) == ".xui") {
        auto lowered = lower_xui(path, src);
        if (lowered.declarative) {
            if (!lowered.ok) { errors.push_back(lowered.error); return {}; }
            src = lowered.xp_source;
            parse_path = path + ".lowered.xp";
        }
    }
    xphage::lexer::Lexer lexer(src, parse_path);
    auto tokens = lexer.tokenize();
    for (auto& e : lexer.errors())
        errors.push_back(path + ":" + std::to_string(e.line) + ":" +
                         std::to_string(e.col) + ": error[XP1000]: " + e.message);
    if (lexer.has_errors()) return {};
    xphage::parse::Parser parser(tokens, parse_path);
    auto ast = parser.parse();
    for (auto& e : parser.errors())
        errors.push_back(path + ":" + std::to_string(e.line) + ":" +
                         std::to_string(e.col) + ": " + e.message);
    return ast;
}

// ── Stdlib module resolution ───────────────────────────────────
// `~link "math"` must locate library/math/math.xh on disk, parse
// it the same way any source file is parsed, and merge its
// declarations (function signatures, forge types, atom constants)
// into the program being compiled — so that calling sqrt(x) after
// `~link "math"` resolves to a real signature instead of being an
// undeclared-identifier error from the C++ compiler.
//
// Resolution order for the library root, first match wins:
//   1. cfg.library_path, if the caller set one explicitly
//   2. $XPHAGE_HOME/library
//   3. <directory containing the running executable>/../library
//      (covers an installed layout: bin/xphage + library/ as
//      siblings, e.g. /usr/local/{bin,library})
//   4. ./library (relative to the current working directory —
//      convenient for running from a source checkout)
namespace fs = std::filesystem;

static std::string find_library_root(const std::string& configured) {
    if (!configured.empty() && fs::exists(configured)) return configured;

    if (const char* home = std::getenv("XPHAGE_HOME")) {
        fs::path p = fs::path(home) / "library";
        if (fs::exists(p)) return p.string();
    }

    // Executable-relative (release layout: bin/xphage + library/
    // as siblings). Best-effort — if the executable path cannot
    // be determined, this check simply doesn't match and we fall
    // through to the next option.
    if (std::string home = exe_relative_home(); !home.empty()) {
        fs::path candidate = fs::path(home) / "library";
        if (fs::exists(candidate)) return candidate.string();
    }

    if (fs::exists("./library")) return "./library";

    return "";
}

// A module is loaded at most once per compile, even if `~link`ed
// from multiple files or accidentally repeated — re-parsing and
// re-merging the same .xh twice would otherwise produce duplicate
// forge/pulse declarations and a confusing "redefinition" error.
static const std::unordered_set<std::string>& stdlib_module_names();

static Program resolve_module(const std::string& name,
                               const std::string& library_root,
                               std::unordered_set<std::string>& loaded,
                               std::vector<std::string>& errors) {
    if (loaded.count(name)) return {};
    loaded.insert(name);

    if (library_root.empty()) {
        errors.push_back("error[XP2071]: ~link \"" + name + "\": stdlib library/ directory "
            "not found (set XPHAGE_HOME or run from a directory containing library/)");
        return {};
    }

    fs::path xh_path = fs::path(library_root) / name / (name + ".xh");
    if (!fs::exists(xh_path)) {
        errors.push_back("error[XP2071]: ~link \"" + name + "\": no such stdlib module "
            "(expected " + xh_path.string() + ")");
        return {};
    }

    Program own = parse_file(xh_path.string(), errors);

    // A stdlib module can itself `~link` another one (collections returns
    // Option, which lives in core). Load those dependencies too, and put
    // them BEFORE this module's own declarations so a type is always
    // declared ahead of its first use. `loaded` (shared across the whole
    // compile) keeps a dependency that two modules both name from being
    // merged twice.
    Program merged;
    for (auto& n : own) {
        if (!n || n->kind != NodeKind::LinkStmt) continue;
        if (!stdlib_module_names().count(n->value)) continue;
        auto dep = resolve_module(n->value, library_root, loaded, errors);
        merged.insert(merged.end(), dep.begin(), dep.end());
    }
    merged.insert(merged.end(), own.begin(), own.end());
    return merged;
}

// Walks the program for every LinkStmt, resolves modules it
// recognises as stdlib names, and returns their merged
// declarations. Unrecognised ~link targets (e.g. "fusion-ui", a
// Spore package, or a bare path like "core/types" from a project's
// own multi-file layout) are left alone — only known stdlib module
// names are resolved here.
static const std::unordered_set<std::string>& stdlib_module_names() {
    static const std::unordered_set<std::string> names = {
        "core", "io", "math", "string", "collections", "algo", "net", "os", "crypt", "ai", "solver", "json", "task", "gfx", "csv", "regex", "datetime", "world", "ffi"
    };
    return names;
}

Program detail::resolve_stdlib_links(const Program& prog,
                                     const std::string& configured_library_path,
                                     std::vector<std::string>& errors) {
    Program extra;
    std::unordered_set<std::string> loaded;
    // A build may list stdlib module files explicitly (xpm passes
    // the resolved .xh files alongside the entry). Those modules
    // are already in the program: seed `loaded` from declaration
    // span paths shaped .../library/<mod>/<mod>.xh so ~link does
    // not merge a second copy (duplicate-definition errors).
    for (auto& n : prog) {
        if (!n || n->span.file.empty()) continue;
        // Windows span paths use backslashes (explicit stdlib files
        // passed as D:\...\library\crypt\crypt.xh); normalise so
        // the suffix check below matches on every platform —
        // without this, ~link merged a second copy on Windows and
        // every explicit-stdlib build failed XP2010.
        std::string f = n->span.file;
        for (auto& c : f) if (c == '\\') c = '/';
        // A relative explicit path (library/os/os.xh) has no
        // leading slash for the suffix to anchor on.
        if (f.empty() || f[0] != '/') f = "/" + f;
        for (auto& mod : stdlib_module_names()) {
            std::string suffix = "/library/" + mod + "/" + mod + ".xh";
            if (f.size() >= suffix.size() &&
                f.compare(f.size() - suffix.size(), suffix.size(), suffix) == 0)
                loaded.insert(mod);
        }
    }
    std::string root; // computed lazily, only if a stdlib ~link is actually present
    bool root_computed = false;

    for (auto& n : prog) {
        if (!n || n->kind != NodeKind::LinkStmt) continue;
        if (!stdlib_module_names().count(n->value)) {
            // Unrecognised targets are normally a Spore package or a
            // project path and are left alone — but a bare name one
            // edit away from a stdlib module ("maths", "strin",
            // "jso") is almost certainly a typo, and silently
            // ignoring it turned into a confusing cascade of
            // undefined-name errors for everything the module
            // provides. Name it (XP2071). Distance is capped at 1
            // so real package names (cli, test, log, http, toml,
            // rand) never trip this.
            const std::string& name = n->value;
            bool bare = !name.empty() &&
                        name.find_first_of("/.") == std::string::npos;
            if (bare) {
                auto edit1 = [](std::string a, std::string b) {
                    if (a.size() > b.size()) std::swap(a, b);
                    size_t la = a.size(), lb = b.size();
                    if (lb - la > 1) return false;
                    size_t i = 0, j = 0; int edits = 0;
                    while (i < la && j < lb) {
                        if (a[i] == b[j]) { i++; j++; continue; }
                        if (++edits > 1) return false;
                        if (la == lb) { i++; j++; } else { j++; }
                    }
                    return edits + (int)(lb - j) <= 1;
                };
                for (const auto& mod : stdlib_module_names()) {
                    if (edit1(name, mod)) {
                        errors.push_back(
                            "error[XP2071]: ~link \"" + name +
                            "\": no such standard library module; did you mean ~link \"" +
                            mod + "\"? (if \"" + name +
                            "\" is a package, this name is too close to the stdlib "
                            "module to tell apart — rename the package)");
                        break;
                    }
                }
            }
            continue;
        }

        if (!root_computed) {
            root = find_library_root(configured_library_path);
            root_computed = true;
        }
        auto module_decls = resolve_module(n->value, root, loaded, errors);
        extra.insert(extra.end(), module_decls.begin(), module_decls.end());
    }
    return extra;
}


SourceAnalysis analyze_source(const std::string& path,
                              const std::string& source_text,
                              const std::string& library_path) {
    SourceAnalysis out;
    // Declarative .xui: analyze the lowered program; a lowering
    // error is the diagnostic (XP2100 with the .xui line/col).
    std::string effective_source = source_text;
    if (path.size() > 4 && path.substr(path.size() - 4) == ".xui") {
        auto lowered = lower_xui(path, source_text);
        if (lowered.declarative) {
            if (!lowered.ok) {
                out.diagnostics.push_back(
                    {"XP2100", lowered.error, 1, 1, 1, true});
                return out;
            }
            effective_source = lowered.xp_source;
        }
    }
    xphage::lexer::Lexer lexer(effective_source, path);
    auto tokens = lexer.tokenize();
    for (auto& e : lexer.errors())
        out.diagnostics.push_back({"XP1000", e.message, e.line, e.col, 1, true});
    if (lexer.has_errors()) return out;
    xphage::parse::Parser parser(tokens, path);
    auto ast = parser.parse();
    for (auto& e : parser.errors())
        out.diagnostics.push_back({"XP1000", e.message, e.line, e.col, 1, true});
    if (parser.has_errors()) return out;

    // The buffer's own declarations (before stdlib merging).
    auto sig_of = [](const ASTNodePtr& n) {
        std::string sig;
        switch (n->kind) {
            case NodeKind::PulseDecl:
            case NodeKind::AsyncPulseDecl: {
                sig = (n->kind == NodeKind::AsyncPulseDecl ? "async pulse " : "pulse ")
                    + n->value + "(";
                bool first = true;
                for (auto& c : n->children) {
                    if (c->kind != NodeKind::FieldDecl) continue;
                    if (!first) sig += ", ";
                    first = false;
                    sig += c->value;
                    if (!c->extra.empty()) sig += ": " + c->extra;
                }
                sig += ")";
                if (!n->extra2.empty()) sig += " -> " + n->extra2;
                break;
            }
            case NodeKind::ForgeDecl: sig = "forge " + n->value; break;
            case NodeKind::EnumDecl:  sig = "enum " + n->value; break;
            case NodeKind::NexusDecl: sig = "nexus " + n->value; break;
            case NodeKind::RealmDecl: sig = "realm " + n->value; break;
            default:
                sig = n->value;
                if (!n->extra.empty()) sig += ": " + n->extra;
                break;
        }
        return sig;
    };
    std::function<void(const Program&)> collect = [&](const Program& prog) {
        for (auto& n : prog) {
            if (!n || n->value.empty()) continue;
            const char* kind = nullptr;
            switch (n->kind) {
                case NodeKind::PulseDecl:      kind = "pulse"; break;
                case NodeKind::AsyncPulseDecl: kind = "pulse"; break;
                case NodeKind::ForgeDecl:      kind = "forge"; break;
                case NodeKind::EnumDecl:       kind = "enum"; break;
                case NodeKind::NexusDecl:      kind = "nexus"; break;
                case NodeKind::RealmDecl:      kind = "realm"; break;
                case NodeKind::AtomDecl:       kind = "atom"; break;
                case NodeKind::ShadowDecl:     kind = "shadow"; break;
                case NodeKind::ConstDecl:      kind = "const"; break;
                case NodeKind::GlobalDecl:     kind = "global"; break;
                case NodeKind::FluxDecl:       kind = "flux"; break;
                default: break;
            }
            if (kind)
                out.declarations.push_back({n->value, kind, sig_of(n),
                                            n->span.line, n->span.col});
            if (n->kind == NodeKind::RealmDecl) collect(n->children);
        }
    };
    collect(ast);

    std::vector<std::string> link_errors;
    auto stdlib_decls = resolve_stdlib_links(ast, library_path, link_errors);
    for (auto& e : link_errors)
        out.diagnostics.push_back({"XP2071", e, 1, 1, 1, true});
    if (!stdlib_decls.empty())
        ast.insert(ast.begin(), stdlib_decls.begin(), stdlib_decls.end());

    xphage::sema::canonicalize_type_names(ast);
    xphage::sema::expand_traits(ast);
    xphage::sema::SemanticAnalyzer analyzer(effective_source);
    auto analysis = analyzer.analyze(ast);
    for (auto& d : analysis.diagnostics) {
        // Only the buffer's own file: stdlib spans are not the
        // editor user's to fix from here.
        if (!d.span.file.empty() && d.span.file != path) continue;
        out.diagnostics.push_back({
            d.code, d.message,
            d.span.line ? d.span.line : 1,
            d.span.col ? d.span.col : 1,
            d.underline_len ? d.underline_len : 1,
            d.severity == xphage::diag::Severity::Error});
    }
    {
        auto za = analyze_zones(ast);
        for (auto& i : za.issues) {
            if (i.path != path) continue;
            if (i.zone != Zone::Logic && i.zone != Zone::UI) continue;
            out.diagnostics.push_back(
                {i.code, i.message, i.line, 1, 1, false});
        }
    }
    return out;
}

ProjectLayerAnalysis analyze_xp_layers(const std::string& xp_path) {
    ProjectLayerAnalysis result;

    std::string src = read_file(xp_path);
    if (src.empty()) return result; // unreadable — treat as having nothing;
                                     // the real compile attempt will report
                                     // the actual "cannot open" error properly

    xphage::lexer::Lexer lexer(src, xp_path);
    auto tokens = lexer.tokenize();
    if (lexer.has_errors()) return result; // let the real compile surface this

    xphage::parse::Parser parser(tokens, xp_path);
    auto ast = parser.parse();
    if (parser.has_errors()) return result; // same — don't duplicate diagnostics here

    auto sectioned = SectionDetector::classify_all(ast);

    bool has_main_pulse = false;
    bool has_top_level_stmt = false;

    for (auto& sn : sectioned) {
        if (!sn.node) continue;

        if (sn.section == Section::Logic) result.has_logic = true;
        if (sn.section == Section::UI)    result.has_ui    = true;

        if (sn.node->kind == NodeKind::PulseDecl || sn.node->kind == NodeKind::AsyncPulseDecl) {
            if (!sn.node->value.empty()) result.declared_symbol_names.push_back(sn.node->value);
            if (sn.node->value == "main") {
                bool has_body = false;
                for (auto& c : sn.node->children)
                    if (c && c->kind == NodeKind::Block) { has_body = true; break; }
                if (has_body) has_main_pulse = true;
            }
        }
        if (sn.node->kind == NodeKind::ForgeDecl || sn.node->kind == NodeKind::NexusDecl) {
            if (!sn.node->value.empty()) result.declared_symbol_names.push_back(sn.node->value);
        }
        if (sn.section == Section::Execution &&
            sn.node->kind != NodeKind::PulseDecl && sn.node->kind != NodeKind::AsyncPulseDecl &&
            sn.node->kind != NodeKind::ImplDecl) {
            // A bare top-level statement (beam, atom assignment, etc.)
            // outside any function — this is the "implicit main()"
            // pattern, and counts as a real execution entry point the
            // same way an explicit `pulse main` does.
            has_top_level_stmt = true;
        }
    }

    result.has_execution = has_main_pulse || has_top_level_stmt;
    // Self-sufficient = has a real way to run (has_execution). Logic
    // and UI are optional layers — a program with no forge/nexus and
    // no UI at all (e.g. "beam \"hello\"") is still completely valid
    // and self-sufficient on its own.
    result.is_self_sufficient = result.has_execution;

    return result;
}

// Extracts just the declared forge/nexus/pulse names from any
// source file (used for a sibling module being considered for
// merge, not the main .xp — hence a separate, lighter-weight
// helper rather than reusing ProjectLayerAnalysis's full shape).
std::vector<std::string> declared_symbol_names_in_file(const std::string& path) {
    std::vector<std::string> errors; // discarded — a sibling with a parse
                                      // error simply contributes no names
                                      // here; the real compile attempt
                                      // (if we do end up merging it) will
                                      // surface the actual error properly
    auto ast = parse_file(path, errors);
    std::vector<std::string> names;
    for (auto& n : ast) {
        if (!n) continue;
        if ((n->kind == NodeKind::PulseDecl || n->kind == NodeKind::AsyncPulseDecl ||
             n->kind == NodeKind::ForgeDecl || n->kind == NodeKind::NexusDecl) &&
            !n->value.empty() && n->value != "main") {
            names.push_back(n->value);
        }
    }
    return names;
}

CompileResult compile_xp(const CompileConfig& cfg) {
    auto t0 = std::chrono::steady_clock::now();
    CompileResult res;

    std::string src = read_file(cfg.source_path);
    if (src.empty()) { res.errors.push_back("Cannot open: " + cfg.source_path); return res; }

    xphage::lexer::Lexer lexer(src, cfg.source_path);
    auto tokens = lexer.tokenize();
    for (auto& e : lexer.errors())
        res.errors.push_back(cfg.source_path + ":" + std::to_string(e.line) +
            ":" + std::to_string(e.col) + ": error[XP1000]: " + e.message);
    if (lexer.has_errors()) return res;
    xphage::parse::Parser parser(tokens, cfg.source_path);
    auto ast = parser.parse();
    for (auto& e : parser.errors())
        res.errors.push_back(cfg.source_path + ":" + std::to_string(e.line) +
            ":" + std::to_string(e.col) + ": error[XP1000]: " + e.message);
    if (parser.has_errors()) return res;

    // Resolve `~link "math"` etc. against the stdlib library/
    // directory and merge in the declarations they bring in scope,
    // before anything downstream (section split, transpile, IR
    // lowering) sees the program. A resolution failure (module not
    // found, library/ missing) is reported as a normal compile
    // error rather than silently ignored — calling an unresolved
    // stdlib function should fail clearly, not fall through to a
    // raw C++ "not declared in this scope".
    auto stdlib_decls = resolve_stdlib_links(ast, cfg.library_path, res.errors);
    if (!stdlib_decls.empty()) {
        ast.insert(ast.begin(), stdlib_decls.begin(), stdlib_decls.end());
    }
    if (!res.errors.empty()) return res;
    if (!synthesize_realm_main(ast, res.errors)) return res;
    if (!apply_zone_analysis(ast, cfg, res)) return res;

    // ── Semantic Analysis ────────────────────────────────────────
    // A standalone pass (Parser → AST → Semantic Analyzer → Verified
    // AST → ...), run after parsing and stdlib resolution, before
    // any code generation. This is what catches undefined variables/
    // functions, arity mismatches, and duplicate declarations as
    // proper XPhage-level diagnostics — with the real source location
    // and a "did you mean" suggestion where possible — instead of
    // letting them through to the generated C++ and surfacing as a
    // g++ error pointing at internal, synthesized code.
    RegionSummaries region_summaries;
    {
        xphage::sema::canonicalize_type_names(ast);   // i64/f64/byte -> int/float/u8
        xphage::sema::expand_traits(ast);   // nexus default methods + `Self`
        xphage::sema::SemanticAnalyzer analyzer(src);
        auto analysis = analyzer.analyze(ast);
        region_summaries = analysis.region_summaries;
        for (auto& d : analysis.diagnostics) {
            std::string source_line;
            // Best-effort: read the actual offending line from the
            // file the diagnostic points at, for a rustc-style
            // snippet. This may be a different file than
            // cfg.source_path (e.g. a merged stdlib module or
            // sibling), which is exactly why the diagnostic's own
            // span.file — not cfg.source_path — is used here.
            if (!d.span.file.empty()) {
                std::ifstream f(d.span.file);
                std::string line;
                uint32_t ln = 1;
                while (std::getline(f, line)) {
                    if (ln == d.span.line) { source_line = line; break; }
                    ln++;
                }
            }
            std::string formatted = xphage::diag::format_diagnostic(d, source_line, true);
            if (d.severity == xphage::diag::Severity::Error) {
                res.errors.push_back(formatted);
            } else if (cfg.emit_warnings) {
                res.warnings.push_back(formatted);
            }
        }
        if (!analysis.ok) return res;
        if (cfg.allocation_report) {
            std::cout << analysis.allocation_report << auto_capsule_report(ast, region_summaries);
            res.success = true;
            return res;
        }
    }

    apply_auto_capsule(ast, cfg, region_summaries);

    // ── Monomorphization ─────────────────────────────────────────
    // See compile()'s identical block for the full rationale.
    {
        auto mono = xphage::generics::monomorphize(ast);
        ast = std::move(mono.program);
        for (auto& e : mono.errors) res.errors.push_back(e.message);
        if (!mono.errors.empty()) return res;
        xphage::sema::lower_assoc_functions(ast);   // Type::fn() -> free function
        // Sized numeric types: canonical names, literal typing, strictness
        // errors, and the per-expression annotations every backend reads.
        if (report_pass_diagnostics(xphage::sema::annotate_numeric_types(ast), res, cfg.emit_warnings))
            return res;
    }

    if (cfg.verbose) {
        auto split_info = SectionDetector::classify_all(ast);
        int logic=0, ui=0, exec=0;
        for (auto& s : split_info) {
            if (s.section == Section::Logic)     logic++;
            else if (s.section == Section::UI)   ui++;
            else                                  exec++;
        }
        std::cout << "[xp split] Logic:" << logic << " UI:" << ui << " Execution:" << exec << "\n";
    }

    auto split = SectionDetector::split(ast);
    Program merged;
    merged.insert(merged.end(), split.logic.begin(),     split.logic.end());
    merged.insert(merged.end(), split.ui.begin(),        split.ui.end());
    merged.insert(merged.end(), split.execution.begin(), split.execution.end());

    if (cfg.emit == EmitKind::AST) {
        std::string out_path = cfg.output_path + ".ast";
        std::ofstream out(out_path);
        out << "; XPhage AST — " << cfg.source_path << "\n";
        std::function<void(const ASTNodePtr&,int)> dump =
            [&](const ASTNodePtr& n, int d) {
                if (!n) return;
                out << std::string(d*2,' ')
                    << "[" << (int)n->kind << "] " << n->value;
                if (!n->extra.empty())  out << " : " << n->extra;
                if (!n->extra2.empty()) out << " -> " << n->extra2;
                out << "\n";
                for (auto& c : n->children) dump(c, d+1);
            };
        for (auto& s : merged) dump(s, 0);
        res.success     = true;
        res.output_path = out_path;
        auto t1 = std::chrono::steady_clock::now();
        res.elapsed_ms  = std::chrono::duration<double,std::milli>(t1-t0).count();
        return res;
    }

    if (!apply_pgo(merged, cfg, res)) return res;

    std::string mod_name = cfg.source_path.substr(cfg.source_path.find_last_of("/\\") + 1);
    auto ir_mod = xphage::middle::lower_to_ir(merged, mod_name);

    if (cfg.layout_report) {
        std::cout << build_layout_report(merged, ir_mod);
        res.success = true;
        return res;
    }
    if (cfg.emit == EmitKind::IR) {
        std::string txt = xphage::middle::dump_ir(ir_mod);
        std::string out = cfg.output_path + ".xpir";
        std::ofstream f(out); f << txt;
        res.success = true; res.output_path = out;
        auto t1 = std::chrono::steady_clock::now();
        res.elapsed_ms = std::chrono::duration<double,std::milli>(t1-t0).count();
        return res;
    }

    // Catch duplicate declarations BEFORE invoking the C++ compiler,
    // so the error is a clear XPhage diagnostic, not a cryptic
    // "redefinition of struct X" from the generated C++.
    auto dup_errors = SectionDetector::check_duplicates(merged);
    if (!dup_errors.empty()) {
        for (auto& e : dup_errors) res.errors.push_back("error: " + e);
        return res;
    }

    if (try_llvm_backend(merged, cfg, res, t0)) return res;
    if (try_lysogen_backend(ir_mod, cfg, res, t0)) return res;

    // ── XIL backend path (multi-file / Tri-Modular merge) ──────
    // Mirrors the Backend::XIL branch in compile_xp() above, reusing
    // the ir_mod already computed from the merged Program at this
    // call site (.xh + .xui + .xp0 combos, or split single-.xp files).
    if (cfg.backend == Backend::XIL) {
        std::string cpp_out = cfg.output_path + "_xil_gen.cpp";
        xphage::codegen_transpiler::TranspilerConfig tcfg2;
        tcfg2.verbose = cfg.verbose;
        auto trx = xphage::codegen_transpiler::transpile_ir(ir_mod, cpp_out, tcfg2);
        if (!trx.success) { res.errors.push_back("XIL transpiler: " + trx.error); return res; }

        if (cfg.emit == EmitKind::Transpiled) {
            res.success = true; res.output_path = cpp_out;
            auto t1 = std::chrono::steady_clock::now();
            res.elapsed_ms = std::chrono::duration<double,std::milli>(t1-t0).count();
            return res;
        }

#if defined(TARGET_OS_IPHONE) && TARGET_OS_IPHONE
        res.success = true; res.output_path = cpp_out;
        res.warnings.push_back("iOS: generated C++ at " + cpp_out);
#else
        std::string cc_x = cxx_link_cmd(cpp_out, cfg);
        if (cfg.verbose) std::cout << "[cc] " << cc_x << "\n";
        if (std::system(cc_x.c_str()) != 0) {
            res.errors.push_back("C++ compilation failed. Check: " + cpp_out);
            return res;
        }
        res.success = true; res.output_path = exe_path(cfg.output_path);
#endif
        auto t1 = std::chrono::steady_clock::now();
        res.elapsed_ms = std::chrono::duration<double,std::milli>(t1-t0).count();
        return res;
    }

    std::string cpp_out = cfg.output_path + "_gen.cpp";
    xphage::codegen_transpiler::TranspilerConfig tcfg;
    tcfg.verbose = cfg.verbose;
    auto tr = xphage::codegen_transpiler::transpile_ast(merged, cpp_out, tcfg);
    if (!tr.success) { res.errors.push_back("Transpiler: " + tr.error); return res; }

    if (cfg.emit == EmitKind::Transpiled) {
        res.success = true; res.output_path = cpp_out;
        auto t1 = std::chrono::steady_clock::now();
        res.elapsed_ms = std::chrono::duration<double,std::milli>(t1-t0).count();
        return res;
    }

#if defined(TARGET_OS_IPHONE) && TARGET_OS_IPHONE
    res.success = true; res.output_path = cpp_out;
    res.warnings.push_back("iOS: generated C++ at " + cpp_out);
#else
    std::string cc = cxx_link_cmd(cpp_out, cfg);
    if (cfg.verbose) std::cout << "[cc] " << cc << "\n";
    if (std::system(cc.c_str()) != 0) {
        res.errors.push_back("C++ compilation failed. Check: " + cpp_out);
        return res;
    }
    res.success = true; res.output_path = exe_path(cfg.output_path);
#endif

    auto t1 = std::chrono::steady_clock::now();
    res.elapsed_ms = std::chrono::duration<double,std::milli>(t1-t0).count();
    return res;
}

CompileResult compile_multi(const std::vector<std::string>& paths,
                             const CompileConfig& base_cfg) {
    auto t0 = std::chrono::steady_clock::now();
    CompileResult res;

    Program logic_nodes, ui_nodes, exec_nodes;

    for (auto& path : paths) {
        FileLayer layer = detect_layer(path);
        if (layer == FileLayer::Unknown) {
            res.warnings.push_back("[warn] Unknown file type: " + path + " — skipping");
            continue;
        }
        auto ast = parse_file(path, res.errors);
        if (!res.errors.empty()) return res;

        if (layer == FileLayer::Single) {
            auto split = SectionDetector::split(ast);
            logic_nodes.insert(logic_nodes.end(), split.logic.begin(), split.logic.end());
            ui_nodes.insert(ui_nodes.end(),        split.ui.begin(),    split.ui.end());
            exec_nodes.insert(exec_nodes.end(),    split.execution.begin(), split.execution.end());
        } else if (layer == FileLayer::Logic) {
            logic_nodes.insert(logic_nodes.end(), ast.begin(), ast.end());
        } else if (layer == FileLayer::UI) {
            ui_nodes.insert(ui_nodes.end(), ast.begin(), ast.end());
        } else {
            exec_nodes.insert(exec_nodes.end(), ast.begin(), ast.end());
        }
    }

    Program merged;
    merged.insert(merged.end(), logic_nodes.begin(), logic_nodes.end());
    merged.insert(merged.end(), ui_nodes.begin(),    ui_nodes.end());
    merged.insert(merged.end(), exec_nodes.begin(),  exec_nodes.end());

    // Declarative .xui screens in this build (lowered in
    // parse_file): they target the Fusion engine builder API,
    // so a build without the engine modules fails here with
    // the remedy named, not as a cascade of undefined pulses.
    // When the build has no main of its own, synthesize the
    // standalone screenshot main; a hand-written .xp0 shell
    // main always wins and no main is invented.
    {
        std::string xui_screen, xui_stem;
        for (auto& path : paths) {
            if (path.size() <= 4 ||
                path.substr(path.size() - 4) != ".xui") continue;
            auto lowered = lower_xui(path, read_file(path));
            if (!lowered.declarative || lowered.screens.empty()) continue;
            if (xui_screen.empty()) {
                xui_screen = lowered.screens[0];
                std::string base = path.substr(
                    path.find_last_of("/\\") == std::string::npos
                        ? 0 : path.find_last_of("/\\") + 1);
                xui_stem = base.substr(0, base.size() - 4);
            }
        }
        if (!xui_screen.empty()) {
            bool has_main = false, has_engine = false;
            for (auto& n : merged) {
                if (!n) continue;
                if ((n->kind == NodeKind::PulseDecl ||
                     n->kind == NodeKind::AsyncPulseDecl) &&
                    n->value == "main") has_main = true;
                if (n->kind == NodeKind::PulseDecl &&
                    n->value == "fusion_new") has_engine = true;
            }
            if (!has_engine) {
                res.errors.push_back(
                    "error[XP2100]: declarative .xui lowers to the Fusion "
                    "engine builder API, but no engine module is in this "
                    "build (fusion_new not found) — add the Fusion engine "
                    "modules to the build, e.g. `xphage build app.xui "
                    "src/aeoncorex/fusion/fusion.xp "
                    "src/aeoncorex/fusion/font/font.xp "
                    "src/aeoncorex/fusion/core/core.xp "
                    "src/aeoncorex/fusion/widgets/widgets.xp "
                    "src/aeoncorex/fusion/text/text.xp "
                    "src/aeoncorex/fusion/layout/layout.xp "
                    "src/aeoncorex/fusion/input/input.xp "
                    "src/aeoncorex/fusion/animation/animation.xp "
                    "src/aeoncorex/fusion/render/render.xp`, or build "
                    "with XPM (`xpm new myapp --template=fusion`, then "
                    "`xpm run`), which resolves the engine for you");
                return res;
            }
            if (!has_main) {
                std::string main_src =
                    synthesize_xui_main(xui_screen, xui_stem);
                xphage::lexer::Lexer lexer(main_src, xui_stem + ".xui");
                auto tokens = lexer.tokenize();
                xphage::parse::Parser parser(tokens, xui_stem + ".xui");
                auto main_ast = parser.parse();
                if (parser.has_errors()) {
                    res.errors.push_back(
                        "error[XP2100]: internal: synthesized .xui main "
                        "failed to parse");
                    return res;
                }
                merged.insert(merged.end(), main_ast.begin(),
                              main_ast.end());
            }
        }
    }

    if (!synthesize_realm_main(merged, res.errors)) return res;

    if (base_cfg.verbose)
        std::cout << "[multi] L:" << logic_nodes.size()
                  << " UI:" << ui_nodes.size() << " E:" << exec_nodes.size() << " merged\n";

    xphage::codegen_transpiler::TranspilerConfig tcfg;
    tcfg.verbose = base_cfg.verbose;
    std::string cpp_out = base_cfg.output_path + "_gen.cpp";

    auto dup_errors = SectionDetector::check_duplicates(merged);
    if (!dup_errors.empty()) {
        for (auto& e : dup_errors) res.errors.push_back("error: " + e);
        return res;
    }

    // Resolve `~link "math"` etc. from EVERY file in the build, not
    // just a single-file entry: a library module listed alongside
    // the entry may link the stdlib it uses itself. This path
    // previously resolved no ~link at all, so a multi-file library
    // could not rely on the stdlib and every build had to list
    // modules by hand (Fusion UI workaround). Runs after the
    // user-vs-user duplicate check above; a user declaration that
    // collides with a stdlib one is then caught by semantic
    // analysis, exactly as in compile_xp(). Modules load at most
    // once per compile (see resolve_module), so several files
    // linking the same module merge it a single time.
    {
        auto stdlib_decls = resolve_stdlib_links(merged, base_cfg.library_path, res.errors);
        if (!res.errors.empty()) return res;
        if (!stdlib_decls.empty())
            merged.insert(merged.begin(), stdlib_decls.begin(), stdlib_decls.end());
    }

    if (!apply_zone_analysis(merged, base_cfg, res)) return res;

    // ── Semantic Analysis ────────────────────────────────────────
    // Same standalone pass as compile()/compile_xp() — run here on
    // the fully merged (Logic+UI+Execution) program, after the
    // structural duplicate check above but before any code
    // generation, so a Mixed-mode build gets the same quality of
    // diagnostics as a single-file one.
    RegionSummaries region_summaries;
    {
        xphage::sema::SemanticAnalyzer analyzer; // no single source_text — this
                                                   // is a merge of possibly several
                                                   // files; per-diagnostic source
                                                   // lines are read from each
                                                   // diagnostic's own span.file below
        xphage::sema::canonicalize_type_names(merged);
        xphage::sema::expand_traits(merged);
        auto analysis = analyzer.analyze(merged);
        region_summaries = analysis.region_summaries;
        for (auto& d : analysis.diagnostics) {
            std::string source_line;
            if (!d.span.file.empty()) {
                std::ifstream f(d.span.file);
                std::string line;
                uint32_t ln = 1;
                while (std::getline(f, line)) {
                    if (ln == d.span.line) { source_line = line; break; }
                    ln++;
                }
            }
            std::string formatted = xphage::diag::format_diagnostic(d, source_line, true);
            if (d.severity == xphage::diag::Severity::Error) {
                res.errors.push_back(formatted);
            } else if (base_cfg.emit_warnings) {
                res.warnings.push_back(formatted);
            }
        }
        if (!analysis.ok) return res;
        if (base_cfg.allocation_report) {
            std::cout << analysis.allocation_report << auto_capsule_report(merged, region_summaries);
            res.success = true;
            return res;
        }
    }

    apply_auto_capsule(merged, base_cfg, region_summaries);

    // ── Monomorphization ─────────────────────────────────────────
    // See compile()'s identical block for the full rationale.
    {
        auto mono = xphage::generics::monomorphize(merged);
        merged = std::move(mono.program);
        for (auto& e : mono.errors) res.errors.push_back(e.message);
        if (!mono.errors.empty()) return res;
        xphage::sema::lower_assoc_functions(merged);
        if (report_pass_diagnostics(xphage::sema::annotate_numeric_types(merged), res, base_cfg.emit_warnings))
            return res;
    }

    if (!apply_pgo(merged, base_cfg, res)) return res;

    if (try_llvm_backend(merged, base_cfg, res, t0)) return res;

    // ── XIL backend path ────────────────────────────────────────
    // This is the multi-file (.xh + .xui + .xp0) entry point used by
    // the golden test suite. ir_mod is computed lazily here (rather
    // than always, like compile_xp() does) since most callers use
    // the default AST-based transpiler and don't need it.
    if (base_cfg.layout_report) {
        auto ir_mod = xphage::middle::lower_to_ir(merged, "layout");
        std::cout << build_layout_report(merged, ir_mod);
        res.success = true;
        return res;
    }
    if (base_cfg.backend == Backend::XIL || base_cfg.backend == Backend::Lysogen) {
        std::string mod_name = base_cfg.output_path.substr(
            base_cfg.output_path.find_last_of("/\\") + 1);
        auto ir_mod = xphage::middle::lower_to_ir(merged, mod_name);

        if (base_cfg.emit == EmitKind::IR) {
            std::string txt = xphage::middle::dump_ir(ir_mod);
            std::string out = base_cfg.output_path + ".xpir";
            std::ofstream f(out); f << txt;
            res.success = true; res.output_path = out;
            auto t1 = std::chrono::steady_clock::now();
            res.elapsed_ms = std::chrono::duration<double,std::milli>(t1-t0).count();
            return res;
        }

        if (try_lysogen_backend(ir_mod, base_cfg, res, t0)) return res;

        auto trx = xphage::codegen_transpiler::transpile_ir(ir_mod, cpp_out, tcfg);
        if (!trx.success) { res.errors.push_back("XIL transpiler: " + trx.error); return res; }

        if (base_cfg.emit == EmitKind::Transpiled) {
            res.success = true; res.output_path = cpp_out;
            auto t1 = std::chrono::steady_clock::now();
            res.elapsed_ms = std::chrono::duration<double,std::milli>(t1-t0).count();
            return res;
        }

#if !(defined(TARGET_OS_IPHONE) && TARGET_OS_IPHONE)
        std::string cc_x = cxx_link_cmd(cpp_out, base_cfg);
        if (base_cfg.verbose) std::cout << "[cc] " << cc_x << "\n";
        if (std::system(cc_x.c_str()) != 0) {
            res.errors.push_back("C++ compilation failed. Check: " + cpp_out);
            return res;
        }
#endif
        res.success = true; res.output_path = exe_path(base_cfg.output_path);
        auto t1 = std::chrono::steady_clock::now();
        res.elapsed_ms = std::chrono::duration<double,std::milli>(t1-t0).count();
        return res;
    }

    auto tr = xphage::codegen_transpiler::transpile_ast(merged, cpp_out, tcfg);
    if (!tr.success) { res.errors.push_back("Transpiler: " + tr.error); return res; }

    if (base_cfg.emit == EmitKind::Transpiled) {
        res.success = true; res.output_path = cpp_out;
        auto t1 = std::chrono::steady_clock::now();
        res.elapsed_ms = std::chrono::duration<double,std::milli>(t1-t0).count();
        return res;
    }

#if !(defined(TARGET_OS_IPHONE) && TARGET_OS_IPHONE)
    std::string cc = cxx_link_cmd(cpp_out, base_cfg);
    if (base_cfg.verbose) std::cout << "[cc] " << cc << "\n";
    if (std::system(cc.c_str()) != 0) {
        res.errors.push_back("C++ compilation failed. Check: " + cpp_out);
        return res;
    }
#endif
    res.success = true; res.output_path = exe_path(base_cfg.output_path);
    auto t1 = std::chrono::steady_clock::now();
    res.elapsed_ms = std::chrono::duration<double,std::milli>(t1-t0).count();
    return res;
}

SplitResult split_xp(const SplitConfig& cfg) {
    SplitResult res;
    std::vector<std::string> errs;
    auto ast = parse_file(cfg.source_path, errs);
    if (!errs.empty()) { res.error = errs[0]; return res; }

    auto split = SectionDetector::split(ast);
    res.logic_nodes = (int)split.logic.size();
    res.ui_nodes    = (int)split.ui.size();
    res.exec_nodes  = (int)split.execution.size();

    std::string base = cfg.source_path;
    auto dot = base.find_last_of('.');
    if (dot != std::string::npos) base = base.substr(0, dot);
    auto sep = base.find_last_of("/\\");
    std::string stem = (sep != std::string::npos) ? base.substr(sep+1) : base;

    res.xh_path  = cfg.output_dir + "/" + stem + ".xh";
    res.xui_path = cfg.output_dir + "/" + stem + ".xui";
    res.xp0_path = cfg.output_dir + "/" + stem + ".xp0";

    std::string xh_src  = SectionDetector::emit_xh(split.logic, cfg.source_path);
    std::string xui_src = SectionDetector::emit_xui(split.ui,    cfg.source_path);
    std::string xp0_src = SectionDetector::emit_xp0(split.execution, {stem}, cfg.source_path);

    if (cfg.dry_run || cfg.verbose) {
        std::cout << "\n\033[1;36m── .xh (Logic Layer) ──────────────────\033[0m\n" << xh_src
                  << "\n\033[1;36m── .xui (UI Layer) ───────────────────\033[0m\n" << xui_src
                  << "\n\033[1;36m── .xp0 (Execution Layer) ────────────\033[0m\n" << xp0_src;
    }

    if (!cfg.dry_run) {
        auto write_if = [](const std::string& path, const std::string& src) {
            std::ofstream f(path); f << src;
        };
        if (!split.logic.empty())     write_if(res.xh_path,  xh_src);
        if (!split.ui.empty())        write_if(res.xui_path, xui_src);
        if (!split.execution.empty()) write_if(res.xp0_path, xp0_src);

        std::cout << "\033[1;32m[split]\033[0m " << cfg.source_path << " → ";
        if (!split.logic.empty())     std::cout << stem << ".xh ";
        if (!split.ui.empty())        std::cout << stem << ".xui ";
        if (!split.execution.empty()) std::cout << stem << ".xp0";
        std::cout << "\n";
        std::cout << "  Logic nodes    : " << res.logic_nodes << "\n";
        std::cout << "  UI nodes       : " << res.ui_nodes    << "\n";
        std::cout << "  Execution nodes: " << res.exec_nodes  << "\n";
    }
    res.success = true;
    return res;
}

} // namespace xphage::interface
