// Differential-test driver for the real semantic analyser:
// reads source on stdin, lexes, parses and analyses it, prints
// one diagnostic per line as
//   <code>\t<line>\t<col>\t<message>
// plus a final "ok\t<0|1>" line, so
// tests/formal/check_sema_behaviour.py can compare the C++
// analyser's behaviour against the Lean model's pinned corpus.
// Test tooling only; not part of the compiler.
#include "lexer.hpp"
#include "parser.hpp"
#include "semantic_analyzer.hpp"

#include <iostream>
#include <sstream>
#include <string>

int main() {
    std::ostringstream ss;
    ss << std::cin.rdbuf();
    std::string src = ss.str();
    xphage::lexer::Lexer lexer(src, "<corpus>");
    xphage::parse::Parser parser(lexer.tokenize(), "<corpus>");
    Program prog = parser.parse();
    xphage::sema::SemanticAnalyzer analyzer(src);
    auto result = analyzer.analyze(prog);
    for (const auto& d : result.diagnostics) {
        std::cout << d.code << '\t' << d.span.line << '\t'
                  << d.span.col << '\t' << d.message << '\t'
                  << xphage::diag::severity_str(d.severity)
                  << '\t' << d.underline_len << '\t'
                  << (d.help ? 1 : 0) << '\n';
    }
    std::cout << "ok\t" << (result.ok ? 1 : 0) << '\n';
    return 0;
}
