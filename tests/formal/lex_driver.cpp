// Differential-test driver for the real lexer: reads source on
// stdin, prints one token per line as
//   <kind>\t<value>\t<suffix>
// where kind is the modelled FrontTok constructor name
// (ident/keyword/intLit/floatLit/stringLit/fstringLit/charLit/
// op/link/error/eof), so tests/formal/check_lex_behaviour.py can
// compare the C++ lexer's behaviour against the Lean model's
// pinned corpus.  Test tooling only; not part of the compiler.
#include "lexer.hpp"

#include <iostream>
#include <sstream>
#include <string>

namespace {

const char* kind_of(TokenType t) {
    switch (t) {
    case IDENTIFIER: return "ident";
    case STRING: return "stringLit";
    case FSTRING: return "fstringLit";
    case CHAR_LIT: return "charLit";
    case NUMBER_INT: return "intLit";
    case NUMBER_FLOAT: return "floatLit";
    case LINK: return "link";
    case END_OF_FILE: return "eof";
    case TOK_ERROR: return "error";
    // Operators and punctuation keep their spelling.
    case PLUS: case MINUS: case STAR: case SLASH:
    case PERCENT: case EQ_EQ: case BANG_EQ: case LT:
    case GT: case LT_EQ: case GT_EQ: case AND_AND:
    case PIPE_PIPE: case BANG: case EQUAL: case PLUS_EQ:
    case MINUS_EQ: case STAR_EQ: case SLASH_EQ:
    case PERCENT_EQ: case AMP_EQ: case PIPE_EQ:
    case CARET_EQ: case LSHIFT_EQ: case RSHIFT_EQ:
    case PIPE_GT: case DOT_DOT: case QUESTION:
    case ARROW: case FAT_ARROW: case PIPE: case DOT:
    case COLON_COLON: case AMPERSAND: case LSHIFT:
    case RSHIFT: case CARET: case TILDE: case LPAREN:
    case RPAREN: case L_BRACE: case R_BRACE:
    case L_BRACKET: case R_BRACKET: case COLON:
    case COMMA: case SEMICOLON: case AT:
        return "op";
    default:
        return "keyword";
    }
}

}  // namespace

int main() {
    std::ostringstream ss;
    ss << std::cin.rdbuf();
    xphage::lexer::Lexer lexer(ss.str(), "<corpus>");
    for (const Token& tok : lexer.tokenize()) {
        std::cout << kind_of(tok.type) << '\t' << tok.value
                  << '\t' << tok.suffix << '\n';
    }
    return 0;
}
