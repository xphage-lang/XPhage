// xphage_interface — compile pipeline entry (split from interface.cpp, structural refactor 2026-12-22)
#include "interface_detail.hpp"

namespace xphage::interface {
using namespace detail;

CompileResult compile(const CompileConfig& cfg) {
    // Declarative .xui (fusion Name { ... }) lowers in the
    // compiler; route through the multi-file path, which also
    // synthesizes a screenshot main when the build has none.
    if (cfg.source_path.size() > 4 &&
        cfg.source_path.substr(cfg.source_path.size() - 4) == ".xui" &&
        is_declarative_xui(read_file(cfg.source_path)))
        return compile_multi({cfg.source_path}, cfg);
    auto t0 = std::chrono::steady_clock::now();
    CompileResult res;

    // 1. Read source
    std::string src = read_file(cfg.source_path);
    if (src.empty()) {
        res.errors.push_back("Cannot open: " + cfg.source_path);
        return res;
    }

    // 2. Lex
    xphage::lexer::Lexer lexer(src, cfg.source_path);
    auto tokens = lexer.tokenize();
    for (auto& e : lexer.errors())
        res.errors.push_back(cfg.source_path + ":" +
            std::to_string(e.line) + ":" + std::to_string(e.col) +
            ": error[XP1000]: " + e.message);
    if (lexer.has_errors()) return res;
    if (cfg.verbose)
        std::cout << "[lex] " << tokens.size() << " tokens\n";

    // 3. Parse
    xphage::parse::Parser parser(tokens, cfg.source_path);
    auto ast = parser.parse();
    for (auto& e : parser.errors())
        res.errors.push_back(cfg.source_path + ":" +
            std::to_string(e.line) + ":" + std::to_string(e.col) +
            ": error[XP1000]: " + e.message);
    if (parser.has_errors()) return res;
    if (cfg.verbose) std::cout << "[parse] " << ast.size() << " top-level nodes\n";

    // Resolve `~link "math"` etc. — same as compile_xp(), see there
    // for the full rationale.
    auto stdlib_decls = resolve_stdlib_links(ast, cfg.library_path, res.errors);
    if (!stdlib_decls.empty()) {
        ast.insert(ast.begin(), stdlib_decls.begin(), stdlib_decls.end());
    }
    if (!res.errors.empty()) return res;
    if (!synthesize_realm_main(ast, res.errors)) return res;
    if (!apply_zone_analysis(ast, cfg, res)) return res;

    // 4. AST dump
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
        for (auto& s : ast) dump(s, 0);
        res.success     = true;
        res.output_path = out_path;
        auto t1 = std::chrono::steady_clock::now();
        res.elapsed_ms  = std::chrono::duration<double,std::milli>(t1-t0).count();
        return res;
    }

    // ── Semantic Analysis ────────────────────────────────────────
    // See compile_xp() for the full rationale — same standalone
    // pass, same diagnostic formatting.
    RegionSummaries region_summaries;
    {
        xphage::sema::canonicalize_type_names(ast);   // i64/f64/byte -> int/float/u8
        xphage::sema::expand_traits(ast);   // nexus default methods + `Self`
        xphage::sema::SemanticAnalyzer analyzer(src);
        auto analysis = analyzer.analyze(ast);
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
    // Runs after semantic analysis (which validated every generic
    // declaration's body once, generically, and bound-checked every
    // call site against its type parameters) and before IR lowering
    // — see monomorphize.hpp's own comment for the full rationale.
    // Replaces `ast` with a version containing zero generic
    // declarations: every generic pulse/forge/enum has become one
    // concrete specialization per distinct set of type arguments
    // actually used, and every call/construction site has been
    // rewritten to reference the right one. IR lowering and both
    // codegen backends need no generics-specific handling as a
    // result — they see exactly the same shape of program they
    // always have.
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

    // Lysogen Phase 7 PGO: instrument or apply the profile on
    // the shared AST, before any backend sees the program.
    if (!apply_pgo(ast, cfg, res)) return res;

    // 5. IR lowering
    std::string mod_name = cfg.source_path.substr(cfg.source_path.find_last_of("/\\")+1);
    auto ir_mod = xphage::middle::lower_to_ir(ast, mod_name);

    if (cfg.layout_report) {
        std::cout << build_layout_report(ast, ir_mod);
        res.success = true;
        return res;
    }
    if (cfg.emit == EmitKind::IR) {
        std::string ir_text  = xphage::middle::dump_ir(ir_mod);
        std::string out_path = cfg.output_path + ".xpir";
        std::ofstream out(out_path); out << ir_text;
        res.success     = true;
        res.output_path = out_path;
        auto t1 = std::chrono::steady_clock::now();
        res.elapsed_ms  = std::chrono::duration<double,std::milli>(t1-t0).count();
        return res;
    }

    // 6. Code generation
    if (try_llvm_backend(ast, cfg, res, t0)) return res;
    if (try_lysogen_backend(ir_mod, cfg, res, t0)) return res;

    std::string target = cfg.target_triple.empty() ? detect_target() : cfg.target_triple;
    if (cfg.verbose) std::cout << "[codegen] target: " << target << "\n";

    // ── XIL backend path ──────────────────────────────────────
    // Consumes the ir_mod already computed above (step 5) instead of
    // going through the AST-based transpiler. This is the real XIL
    // production path referenced during v3.5.0 stabilization — prior
    // to this wiring, lower_to_ir() was only ever reachable via
    // --emit=ir (a text dump for inspection), and transpile_ir() had
    // no caller that fed its output through actual C++ compilation.
    if (cfg.backend == Backend::XIL) {
        std::string cpp_out = cfg.output_path + "_xil_gen.cpp";
        xphage::codegen_transpiler::TranspilerConfig tcfg;
        tcfg.verbose = cfg.verbose;
        auto tr = xphage::codegen_transpiler::transpile_ir(ir_mod, cpp_out, tcfg);
        if (!tr.success) {
            res.errors.push_back("XIL transpiler: " + tr.error);
            return res;
        }

        if (cfg.emit == EmitKind::Transpiled) {
            res.success     = true;
            res.output_path = cpp_out;
            auto t1 = std::chrono::steady_clock::now();
            res.elapsed_ms  = std::chrono::duration<double,std::milli>(t1-t0).count();
            return res;
        }

#if defined(TARGET_OS_IPHONE) && TARGET_OS_IPHONE
        res.success     = true;
        res.output_path = cpp_out;
        if (cfg.emit_warnings)
            res.warnings.push_back("iOS sandbox: .cpp generated, cannot invoke compiler");
#else
        std::string cc = cxx_link_cmd(cpp_out, cfg);
        if (cfg.verbose)  std::cout << "[cc] " << cc << "\n";

        if (std::system(cc.c_str()) != 0) {
            res.errors.push_back("C++ compilation failed. Generated source: " + cpp_out);
            return res;
        }
        res.success     = true;
        res.output_path = exe_path(cfg.output_path);
#endif
        auto t1 = std::chrono::steady_clock::now();
        res.elapsed_ms  = std::chrono::duration<double,std::milli>(t1-t0).count();
        if (cfg.verbose)
            std::cout << "[interface] done (XIL) " << res.elapsed_ms << " ms\n";
        return res;
    }

    // ── Phase 1-3 Transpiler path ─────────────────────────────
    std::string cpp_out = cfg.output_path + "_gen.cpp";
    xphage::codegen_transpiler::TranspilerConfig tcfg;
    tcfg.verbose = cfg.verbose;
    auto tr = xphage::codegen_transpiler::transpile_ast(ast, cpp_out, tcfg);
    if (!tr.success) {
        res.errors.push_back("Transpiler: " + tr.error);
        return res;
    }

    if (cfg.emit == EmitKind::Transpiled) {
        res.success     = true;
        res.output_path = cpp_out;
        auto t1 = std::chrono::steady_clock::now();
        res.elapsed_ms  = std::chrono::duration<double,std::milli>(t1-t0).count();
        return res;
    }

#if defined(TARGET_OS_IPHONE) && TARGET_OS_IPHONE
    res.success     = true;
    res.output_path = cpp_out;
    if (cfg.emit_warnings)
        res.warnings.push_back("iOS sandbox: .cpp generated, cannot invoke compiler");
#else
    std::string cc = cxx_link_cmd(cpp_out, cfg);
    if (cfg.verbose)  std::cout << "[cc] " << cc << "\n";

    if (std::system(cc.c_str()) != 0) {
        res.errors.push_back("C++ compilation failed. Generated source: " + cpp_out);
        return res;
    }
    res.success     = true;
    res.output_path = exe_path(cfg.output_path);
#endif

    auto t1 = std::chrono::steady_clock::now();
    res.elapsed_ms  = std::chrono::duration<double,std::milli>(t1-t0).count();
    if (cfg.verbose)
        std::cout << "[interface] done " << res.elapsed_ms << " ms\n";
    return res;
}

int run_file(const std::string& path) {
    CompileConfig cfg;
    cfg.source_path = path;
#ifdef _WIN32
    cfg.output_path = "xp_run_" +
#else
    cfg.output_path = "/tmp/xp_run_" +
#endif
        std::to_string(std::hash<std::string>{}(path) & 0xFFFF);
    cfg.verbose     = false;
    cfg.optimize    = false;
    auto res = compile(cfg);
    if (!res.success) {
        for (auto& e : res.errors) std::cerr << e << "\n";
        return 1;
    }
#if defined(TARGET_OS_IPHONE) && TARGET_OS_IPHONE
    std::cout << "[iOS] Generated: " << res.output_path << "\n";
    return 0;
#else
    return run_program(res.output_path);
#endif
}

void start_repl() {
    std::cout << "\033[1;36m";
    std::cout << "  __  __    ____  _\n";
    std::cout << "  \\ \\/ /   |  _ \\| |__   __ _  __ _  ___\n";
    std::cout << "   \\  / _  | |_) | '_ \\ / _` |/ _` |/ _ \\\n";
    std::cout << "   /  \\ _| |  __/| | | | (_| | (_| |  __/\n";
    std::cout << "  /_/\\_\\   |_|   |_| |_|\\__,_|\\__, |\\___|\n";
    std::cout << "                               |___/\033[0m\n";
    std::cout << "\033[1;32mv" << xphage::VERSION << "\033[0m  "
              << "\033[1;35mAeonCoreX Lab\033[0m";
    if (xphage::codegen_llvm::is_available())
        std::cout << "  \033[1;33m[LLVM " << xphage::codegen_llvm::llvm_version_str() << "]\033[0m";
    std::cout << "\n\033[1;36mType 'exit' to quit.\033[0m\n\n";

    std::string line;
    std::string session_src;

    while (true) {
        std::cout << "\033[1;32mxp> \033[0m";
        if (!std::getline(std::cin, line)) break;
        if (line == "exit" || line == "quit") break;
        if (line.empty()) continue;
        if (line == "help") {
            std::cout
                << "  :clear  — clear session\n"
                << "  :dump   — show accumulated source\n"
                << "  :run    — run accumulated source\n"
                << "  Any XPhage expression/statement\n";
            continue;
        }
        if (line == ":clear")  { session_src.clear(); std::cout << "[repl] cleared\n"; continue; }
        if (line == ":dump")   { std::cout << session_src; continue; }
        if (line == ":run") {
            std::string tmp = "/tmp/xp_repl_sess.xp0";
            std::ofstream f(tmp); f << session_src; f.close();
            run_file(tmp); continue;
        }
        session_src += line + "\n";
        std::string tmp = "/tmp/xp_repl_line.xp0";
        { std::ofstream f(tmp); f << session_src; }
        xphage::lexer::Lexer lex(session_src, "<repl>");
        auto toks = lex.tokenize();
        if (lex.has_errors()) {
            for (auto& e : lex.errors())
                std::cerr << "\033[1;31m[err]\033[0m "
                          << e.line << ": " << e.message << "\n";
            continue;
        }
        xphage::parse::Parser p(toks, "<repl>");
        auto ast  = p.parse();
        if (p.has_errors()) {
            for (auto& e : p.errors())
                std::cerr << "\033[1;31m[err]\033[0m "
                          << e.line << ": " << e.message << "\n";
        } else {
            run_file(tmp);
        }
    }
    std::cout << "\033[1;33mGoodbye!\033[0m\n";
}

} // namespace xphage::interface
