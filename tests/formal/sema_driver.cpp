// Differential-test driver for the real semantic analyser:
// reads source on stdin, lexes, parses and analyses it, prints
// one diagnostic per line as
//   <code>\t<line>\t<col>\t<message>\t<severity>\t<underline>
//   \t<has-help>\t<has-secondary>\t<secondary-line>
//   \t<secondary-col>\t<secondary-label>
//   \t<has-replacement>\t<replacement>
// plus a final "ok\t<0|1>" line, so the formal behaviour checks
// can compare the C++ analyser's behaviour against the Lean
// model's pinned corpora.  With argv "render" it instead prints
// each diagnostic's formatted rendering (no colour, with the
// source line) followed by a "---" separator line, for the
// secondary-span/rendering check.  With argv "render-color"
// it prints the same rendering with ANSI colour enabled, for
// the colour-rendering check.  Test tooling only; not part
// of the compiler.
#include "lexer.hpp"
#include "parser.hpp"
#include "semantic_analyzer.hpp"
#include "diagnostic.hpp"

#include <iostream>
#include <sstream>
#include <string>
#include <vector>

namespace {

// The text of 1-based line `line` in `src`, without the newline.
std::string source_line(const std::string& src, uint32_t line) {
    std::istringstream in(src);
    std::string text;
    for (uint32_t i = 1; std::getline(in, text); i++) {
        if (i == line) return text;
    }
    return "";
}

} // namespace

int main(int argc, char** argv) {
    bool render = argc > 1 &&
        (std::string(argv[1]) == "render" ||
         std::string(argv[1]) == "render-color");
    bool color = argc > 1 &&
        std::string(argv[1]) == "render-color";
    std::ostringstream ss;
    ss << std::cin.rdbuf();
    std::string src = ss.str();
    xphage::lexer::Lexer lexer(src, "<corpus>");
    xphage::parse::Parser parser(lexer.tokenize(), "<corpus>");
    Program prog = parser.parse();
    xphage::sema::SemanticAnalyzer analyzer(src);
    auto result = analyzer.analyze(prog);
    for (const auto& d : result.diagnostics) {
        if (render) {
            std::cout << xphage::diag::format_diagnostic(
                             d, source_line(src, d.span.line),
                             color)
                      << "---\n";
            continue;
        }
        std::cout << d.code << '\t' << d.span.line << '\t'
                  << d.span.col << '\t' << d.message << '\t'
                  << xphage::diag::severity_str(d.severity)
                  << '\t' << d.underline_len << '\t'
                  << (d.help ? 1 : 0) << '\t'
                  << (d.has_secondary ? 1 : 0) << '\t'
                  << d.secondary_span.line << '\t'
                  << d.secondary_span.col << '\t'
                  << d.secondary_label << '\t'
                  << (d.suggested_replacement ? 1 : 0) << '\t'
                  << (d.suggested_replacement
                          ? *d.suggested_replacement
                          : "")
                  << '\n';
    }
    if (!render) {
        std::cout << "ok\t" << (result.ok ? 1 : 0) << '\n';
    }
    return 0;
}
