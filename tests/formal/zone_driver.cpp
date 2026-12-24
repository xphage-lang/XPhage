// Differential-test driver for the real trust-zone analysis:
// reads source on stdin, lexes and parses it under the file
// name given as argv[1] (the extension selects the zone:
// .xh Logic, .xui UI, .xp0 Engine, .xp Beginner), runs
// analyze_zones, and prints one finding per line as
//   <code>\t<path>\t<line>\t<zone>\t<message>
// plus a final "count\t<n>" line, so the formal behaviour
// checks can compare the C++ zone analysis against the Lean
// model's pinned corpus.  ZoneIssue carries no column,
// severity or help: severity is the caller's mode (warning
// by default, error under --zone=strict), so this driver
// pins exactly what the analysis emits.  Test tooling only;
// not part of the compiler.
#include "lexer.hpp"
#include "parser.hpp"
#include "zone.hpp"

#include <iostream>
#include <sstream>
#include <string>

int main(int argc, char** argv) {
    std::string path = argc > 1 ? argv[1] : "corpus.xh";
    std::ostringstream ss;
    ss << std::cin.rdbuf();
    std::string src = ss.str();
    xphage::lexer::Lexer lexer(src, path);
    xphage::parse::Parser parser(lexer.tokenize(), path);
    Program prog = parser.parse();
    auto analysis = xphage::interface::analyze_zones(prog);
    for (const auto& issue : analysis.issues) {
        std::cout << issue.code << '\t' << issue.path << '\t'
                  << issue.line << '\t'
                  << xphage::interface::zone_name(issue.zone)
                  << '\t' << issue.message << '\n';
    }
    std::cout << "count\t" << analysis.issues.size() << '\n';
    return 0;
}
