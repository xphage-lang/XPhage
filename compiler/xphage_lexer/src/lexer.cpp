// ============================================================
// XPhage Lexer
// Complete Phase 1-3 tokenizer with f-strings, all operators
// AeonCoreX Lab
// ============================================================
#include "lexer.hpp"
#include <cctype>
#include <stdexcept>

namespace xphage::lexer {

// ── Keyword table ────────────────────────────────────────────
static const std::unordered_map<std::string, TokenType> KEYWORDS = {
    // Phase 1
    {"pulse",     PULSE},    {"atom",      ATOM},
    {"shadow",    SHADOW},   {"global",    GLOBAL},
    {"return",    RETURN},   {"if",        IF},
    {"elif",      ELIF},     {"else",      ELSE},
    {"while",     WHILE},    {"for",       FOR},
    {"in",        IN},       {"break",     BREAK},
    {"continue",  CONTINUE}, {"beam",      BEAM},
    {"scan",      SCAN},     {"bypass",    BYPASS},
    {"quantum",   QUANTUM},  {"chronos",   CHRONOS},
    {"ether",     ETHER},    {"matrix",    MATRIX},
    {"synapse",   SYNAPSE},  {"void",      VOID_KW},
    {"vortex",    VORTEX},   {"finally",   FINALLY},
    {"realm",     REALM},
    // Phase 2
    {"forge",     FORGE},    {"nexus",     NEXUS},
    {"flux",      FLUX},     {"probe",     PROBE},
    {"diverge",   DIVERGE},  {"emit",      EMIT},
    {"absorb",    ABSORB},   {"weave",     WEAVE},
    {"strand",    STRAND},   {"mesh",      MESH},
    {"cast",      CAST},     {"spawn",     SPAWN},
    {"impl",      IMPL},     {"self",      SELF},
    // Phase 3
    {"own",       OWN},      {"ref",       REF},
    {"mut_ref",   MUT_REF},  {"async",     ASYNC},
    {"await",     AWAIT},    {"yield",     YIELD},
    {"use",       USE},      {"pub",       PUB},
    {"priv",      PRIV},     {"const",     CONST},
    {"static",    STATIC},   {"unsafe",    UNSAFE},
    {"extern",    EXTERN},   {"as",        AS},
    {"typeof",    TYPEOF},   {"sizeof",    SIZEOF},
    {"lambda",    LAMBDA},   {"proc",      PROC},
    {"glob",      GLOB},     {"env",       ENV},
    // Phase 6
    {"enum",      ENUM},     {"capsule",   CAPSULE},
    // Types
    {"int",       TYPE_INT}, {"float",     TYPE_FLOAT},
    {"bool",      TYPE_BOOL},{"str",       TYPE_STR},
    {"auto",      TYPE_AUTO},
    // Literals
    {"true",      TRUE},     {"false",     FALSE},
    {"null",      NULL_LIT},
    // UI Components
    {"fusion",    FUSION},   {"Orbit",     ORBIT},
    {"OrbitH",    ORBIT_H},  {"Canvas",    CANVAS},
    {"Scaffold",  SCAFFOLD}, {"Layer",     LAYER},
    {"Vision",    VISION},   {"Signal",    SIGNAL},
    {"Trigger",   TRIGGER},  {"Input",     INPUT_UI},
    {"Toggle",    TOGGLE},   {"Slider",    SLIDER},
    {"Image",     IMAGE},    {"Spacer",    SPACER},
    {"Divider",   DIVIDER},
};

// ── Constructor ──────────────────────────────────────────────
Lexer::Lexer(std::string src, std::string file)
    : src_(std::move(src)), file_(std::move(file)) {}

// ── Helpers ──────────────────────────────────────────────────
char Lexer::peek(int off) const {
    size_t idx = pos_ + off;
    return idx < src_.size() ? src_[idx] : '\0';
}

char Lexer::advance() {
    char c = src_[pos_++];
    if (c == '\n') { line_++; col_ = 1; } else { col_++; }
    return c;
}

Token Lexer::make(TokenType k, std::string text) const {
    Token t;
    t.type  = k;
    t.value = std::move(text);
    t.line  = line_;
    t.col   = col_;
    return t;
}

void Lexer::error(const std::string& msg, uint32_t line, uint32_t col) {
    errors_.push_back({msg, line, col});
}

void Lexer::skip_ws_and_comments() {
    while (pos_ < src_.size()) {
        char c = peek();
        // Whitespace
        if (isspace(c)) { advance(); continue; }
        // Line comment //
        if (c == '/' && peek(1) == '/') {
            while (pos_ < src_.size() && peek() != '\n') advance();
            continue;
        }
        // Block comment /* */
        if (c == '/' && peek(1) == '*') {
            uint32_t ln = line_, cl = col_;
            advance(); advance(); // consume /*
            bool closed = false;
            while (pos_ < src_.size()) {
                if (peek() == '*' && peek(1) == '/') {
                    advance(); advance();
                    closed = true;
                    break;
                }
                advance();
            }
            if (!closed) {
                error("Unterminated block comment (missing closing '*/')", ln, cl);
            }
            continue;
        }
        break;
    }
}

// ── UTF-8 and escapes ─────────────────────────────────────────
static void append_utf8(std::string& out, uint32_t cp) {
    if (cp < 0x80)         { out += (char)cp; }
    else if (cp < 0x800)   { out += (char)(0xC0 | (cp >> 6));  out += (char)(0x80 | (cp & 0x3F)); }
    else if (cp < 0x10000) { out += (char)(0xE0 | (cp >> 12)); out += (char)(0x80 | ((cp >> 6) & 0x3F));
                             out += (char)(0x80 | (cp & 0x3F)); }
    else                   { out += (char)(0xF0 | (cp >> 18)); out += (char)(0x80 | ((cp >> 12) & 0x3F));
                             out += (char)(0x80 | ((cp >> 6) & 0x3F)); out += (char)(0x80 | (cp & 0x3F)); }
}

// One escape sequence (the backslash is already consumed):
//   \n \r \t \0 \\ \' \" \{  \xNN (<= 0x7F)  \u{H...} (a Unicode scalar value)
bool Lexer::lex_escape(uint32_t& cp) {
    char esc = advance();
    switch (esc) {
        case 'n':  cp = '\n'; return true;
        case 'r':  cp = '\r'; return true;
        case 't':  cp = '\t'; return true;
        case '0':  cp = 0;    return true;
        case '\\': cp = '\\'; return true;
        case '\'': cp = '\''; return true;
        case '"':  cp = '"';  return true;
        case '{':  cp = '{';  return true;
        case 'x': {
            uint32_t v = 0; int n = 0;
            while (n < 2 && pos_ < src_.size() && isxdigit((unsigned char)peek())) {
                char c = advance(); v = v * 16 + (isdigit((unsigned char)c) ? c - '0' : tolower(c) - 'a' + 10); n++;
            }
            if (n != 2 || v > 0x7F) return false;
            cp = v; return true;
        }
        case 'u': {
            if (peek() != '{') return false;
            advance();
            uint32_t v = 0; int n = 0;
            while (pos_ < src_.size() && isxdigit((unsigned char)peek()) && n < 8) {
                char c = advance(); v = v * 16 + (isdigit((unsigned char)c) ? c - '0' : tolower(c) - 'a' + 10); n++;
            }
            if (peek() != '}' || n == 0) return false;
            advance();
            if (v > 0x10FFFF || (v >= 0xD800 && v <= 0xDFFF)) return false;
            cp = v; return true;
        }
        default: return false;
    }
}

// ── Char literal: 'a'  '\n'  '\u{1F600}'  'é' ─────────────────────
// The value is the Unicode scalar value in decimal (source text is UTF-8).
Token Lexer::lex_char() {
    uint32_t ln = line_, cl = col_;
    advance(); // opening '
    uint32_t cp = 0;
    bool ok = true;
    if (pos_ >= src_.size()) { ok = false; }
    else if (peek() == '\\') {
        advance();
        if (!lex_escape(cp)) { error("Invalid escape in char literal", ln, cl); cp = 0xFFFD; }
    } else if (peek() == '\'' || peek() == '\n') {
        ok = false;
    } else {
        unsigned char b0 = (unsigned char)advance();
        int extra = b0 < 0x80 ? 0 : (b0 >> 5) == 6 ? 1 : (b0 >> 4) == 14 ? 2 : (b0 >> 3) == 30 ? 3 : -1;
        if (extra < 0) { error("Invalid UTF-8 in char literal", ln, cl); cp = 0xFFFD; }
        else {
            cp = extra == 0 ? b0 : (extra == 1 ? (b0 & 0x1F) : extra == 2 ? (b0 & 0x0F) : (b0 & 0x07));
            for (int i = 0; i < extra && pos_ < src_.size(); i++)
                cp = (cp << 6) | ((unsigned char)advance() & 0x3F);
        }
    }
    if (ok && peek() == '\'') advance();
    else error("Unterminated or empty char literal (expected a single character between '...')", ln, cl);
    Token t; t.type = CHAR_LIT; t.value = std::to_string(cp); t.line = ln; t.col = cl;
    return t;
}

// ── f-string: f"Hello {name}, score: {score}" ──────────────
// Stored as FSTRING with raw interpolated text intact
Token Lexer::lex_fstring() {
    uint32_t ln = line_, cl = col_;
    advance(); // consume opening "
    std::string raw;
    while (pos_ < src_.size() && peek() != '"') {
        if (peek() == '\\' && pos_ + 1 < src_.size()) {
            advance();
            uint32_t cp = 0;
            size_t before = pos_;
            if (lex_escape(cp)) {
                // `\{` stays a literal brace; the others are the character itself
                append_utf8(raw, cp);
            } else {
                raw += '\\'; raw += src_[before];   // unknown escape: kept as written
                pos_ = before + 1;
            }
        } else {
            raw += advance();
        }
    }
    if (pos_ < src_.size()) {
        advance(); // closing "
    } else {
        error("Unterminated f-string literal (missing closing '\"')", ln, cl);
    }
    Token t; t.type = FSTRING; t.value = raw; t.line = ln; t.col = cl;
    return t;
}

// ── String literal ───────────────────────────────────────────
Token Lexer::lex_string() {
    uint32_t ln = line_, cl = col_;
    advance(); // opening "
    std::string s;
    while (pos_ < src_.size() && peek() != '"') {
        if (peek() == '\\' && pos_ + 1 < src_.size()) {
            advance();
            uint32_t cp = 0;
            size_t before = pos_;
            if (lex_escape(cp)) {
                append_utf8(s, cp);
            } else {
                s += '\\'; s += src_[before];       // unknown escape: kept as written
                pos_ = before + 1;
            }
        } else {
            s += advance();
        }
    }
    if (pos_ < src_.size()) {
        advance(); // closing "
    } else {
        error("Unterminated string literal (missing closing '\"')", ln, cl);
    }
    Token t; t.type = STRING; t.value = s; t.line = ln; t.col = cl;
    return t;
}

// ── Number literal ───────────────────────────────────────────
// Forms: 42  1_000  0xFF  0b1010  3.14  1e-9, each optionally followed by an
// explicit type suffix: i8 i16 i32 i64 isize u8 u16 u32 u64 usize f32 f64
// (`255u8`, `1_000i64`, `1.5f32`). Hex and binary integers are normalised to
// decimal text here so no later stage needs to know the radix. The legacy
// single-letter `f` float suffix is kept.
static bool lex_suffix_at(const std::string& src, size_t pos, std::string& out) {
    static const char* kSuffixes[] = {"decimal", "bigint", "isize", "usize", "i16", "i32", "i64",
                                       "u16", "u32", "u64", "f32", "f64", "i8", "u8"};
    for (const char* sfx : kSuffixes) {
        size_t n = std::string(sfx).size();
        if (src.compare(pos, n, sfx) != 0) continue;
        size_t after = pos + n;
        if (after < src.size() && (isalnum((unsigned char)src[after]) || src[after] == '_')) continue;
        out = sfx;
        return true;
    }
    return false;
}

Token Lexer::lex_number(bool after_dot) {
    uint32_t ln = line_, cl = col_;
    std::string num;
    bool is_float = false;
    std::string suffix;

    // Tuple positional index: in `t.0.0` the number after the first
    // '.' is an index, and the second '.' starts the next member
    // access. Without this, `0.0` lexed as one float token, so a
    // nested tuple access never reached the parser as two indices
    // (it emitted `t.` plus a stray `0.0;` on every backend).
    if (after_dot) {
        while (pos_ < src_.size() &&
               (isdigit(peek()) || (peek() == '_' && isdigit(peek(1)) && !num.empty()))) {
            char c = advance();
            if (c != '_') num += c;
        }
        Token t; t.type = NUMBER_INT; t.value = num;
        t.line = ln; t.col = cl;
        return t;
    }

    // Hex / binary: normalised to decimal text (unsigned 64-bit; a literal
    // that needs more than 64 bits is left as written and rejected later).
    if (peek() == '0' && (peek(1) == 'x' || peek(1) == 'X' || peek(1) == 'b' || peek(1) == 'B')) {
        bool hex = (peek(1) == 'x' || peek(1) == 'X');
        size_t save = pos_;
        uint32_t save_col = col_;
        advance(); advance();
        std::string digits;
        while (pos_ < src_.size() &&
               ((hex ? isxdigit((unsigned char)peek()) : (peek() == '0' || peek() == '1')) || peek() == '_')) {
            char c = advance();
            if (c != '_') digits += c;
        }
        if (!digits.empty()) {
            unsigned long long v = 0; bool overflow = false;
            for (char c : digits) {
                int d = isdigit((unsigned char)c) ? c - '0' : (tolower(c) - 'a' + 10);
                if (v > (~0ULL - d) / (hex ? 16 : 2)) { overflow = true; break; }
                v = v * (hex ? 16 : 2) + d;
            }
            Token t; t.type = NUMBER_INT; t.line = ln; t.col = cl;
            t.value = overflow ? std::string(src_, save, pos_ - save) : std::to_string(v);
            lex_suffix_at(src_, pos_, suffix);
            if (!suffix.empty()) { pos_ += suffix.size(); col_ += (uint32_t)suffix.size(); }
            t.suffix = suffix;
            return t;
        }
        pos_ = save; col_ = save_col;   // "0b"/"0x" with no digits: the plain number 0
    }

    while (pos_ < src_.size() && (isdigit(peek()) || peek() == '.' ||
                                  (peek() == '_' && isdigit(peek(1)) && !num.empty()))) {
        if (peek() == '.') {
            if (!isdigit(peek(1))) break; // .. range operator
            if (is_float) break;          // second '.' is member access
            is_float = true;
        }
        char c = advance();
        if (c != '_') num += c;
    }
    // Scientific notation exponent: e/E, optional sign, digits.
    // Must actually be followed by digits (optionally after a sign)
    // to count as an exponent — otherwise a bare trailing 'e' would
    // incorrectly consume what should be a separate identifier
    // token (e.g. "5 e" as two tokens must stay two tokens; only
    // "5e10" or "5e+10" or "5e-10" is a single float literal).
    if (pos_ < src_.size() && (peek() == 'e' || peek() == 'E')) {
        size_t lookahead = 1;
        if (peek(1) == '+' || peek(1) == '-') lookahead = 2;
        if (isdigit(peek(lookahead))) {
            is_float = true;
            num += advance(); // e/E
            if (peek() == '+' || peek() == '-') num += advance();
            while (pos_ < src_.size() && isdigit(peek())) num += advance();
        }
    }
    // Explicit type suffix (`42u8`, `1.5f32`); a float suffix makes the
    // literal a float even when written without a decimal point (`1f32`).
    if (lex_suffix_at(src_, pos_, suffix)) {
        pos_ += suffix.size();
        col_ += (uint32_t)suffix.size();
        if (suffix[0] == 'f' || suffix == "decimal") is_float = true;
    } else if (pos_ < src_.size() && (peek() == 'f' || peek() == 'F')) {
        // legacy: a bare trailing `f` marks a float literal
        num += advance(); is_float = true;
    }
    Token t;
    t.type   = is_float ? NUMBER_FLOAT : NUMBER_INT;
    t.value  = num;
    t.suffix = suffix;
    t.line   = ln;
    t.col    = cl;
    return t;
}

// ── Word (keyword or identifier) ────────────────────────────
Token Lexer::lex_word() {
    uint32_t ln = line_, cl = col_;
    std::string word;
    while (pos_ < src_.size() &&
           (isalnum(peek()) || peek() == '_')) {
        word += advance();
    }
    Token t;
    auto it = KEYWORDS.find(word);
    t.type  = (it != KEYWORDS.end()) ? it->second : IDENTIFIER;
    t.value = word;
    t.line  = ln;
    t.col   = cl;
    return t;
}

// ── Main tokenize ────────────────────────────────────────────
std::vector<Token> Lexer::tokenize() {
    std::vector<Token> toks;

    while (true) {
        skip_ws_and_comments();
        if (pos_ >= src_.size()) break;

        uint32_t ln = line_, cl = col_;
        char c = peek();

        // ── f-string ───────────────────────────────────────────
        if (c == 'f' && peek(1) == '"') {
            advance(); // consume 'f'
            toks.push_back(lex_fstring());
            continue;
        }

        // ── ~link / ~ bitwise NOT ──────────────────────────────
        if (c == '~') {
            advance();
            std::string w;
            size_t saved_pos = pos_;
            while (pos_ < src_.size() && (isalnum(peek()) || peek() == '_'))
                w += advance();
            if (w == "link") {
                Token t; t.type = LINK; t.value = "~link";
                t.line = ln; t.col = cl;
                toks.push_back(t);
            } else {
                // Not ~link — treat ~ as bitwise NOT, put word back
                pos_ = saved_pos;
                toks.push_back(make(TILDE, "~"));
            }
            continue;
        }

        // ── String ────────────────────────────────────────────
        if (c == '"') { toks.push_back(lex_string()); continue; }

        // ── Number ────────────────────────────────────────────
        if (isdigit(c)) {
            bool after_dot = !toks.empty() && toks.back().type == DOT;
            toks.push_back(lex_number(after_dot));
            continue;
        }
        if (c == '\'') { toks.push_back(lex_char()); continue; }

        // ── Identifier / keyword ─────────────────────────────
        if (isalpha(c) || c == '_') { toks.push_back(lex_word()); continue; }

        // ── Lambda pipe: |x| or | ─────────────────────────────
        // We emit PIPE and let the parser figure out lambda context
        if (c == '|') {
            advance();
            if (peek() == '>') { advance(); toks.push_back(make(PIPE_GT, "|>")); }
            else if (peek() == '|') { advance(); toks.push_back(make(PIPE_PIPE, "||")); }
            else if (peek() == '=') { advance(); toks.push_back(make(PIPE_EQ, "|=")); }
            else { toks.push_back(make(PIPE, "|")); }
            continue;
        }

        // ── Multi-char operators ──────────────────────────────
        advance(); // consume c

        switch (c) {
            case '+': {
                if (peek() == '=') { advance(); toks.push_back(make(PLUS_EQ,  "+=")); }
                else               toks.push_back(make(PLUS,    "+"));
                break;
            }
            case '-': {
                if (peek() == '>') { advance(); toks.push_back(make(ARROW,     "->")); }
                else if (peek() == '=') { advance(); toks.push_back(make(MINUS_EQ, "-=")); }
                else               toks.push_back(make(MINUS,   "-"));
                break;
            }
            case '*': {
                if (peek() == '=') { advance(); toks.push_back(make(STAR_EQ,  "*=")); }
                else               toks.push_back(make(STAR,    "*"));
                break;
            }
            case '/': {
                if (peek() == '=') { advance(); toks.push_back(make(SLASH_EQ, "/=")); }
                else               toks.push_back(make(SLASH,   "/"));
                break;
            }
            case '%': {
                if (peek() == '=') { advance(); toks.push_back(make(PERCENT_EQ, "%=")); }
                else               toks.push_back(make(PERCENT, "%"));
                break;
            }
            case '=': {
                if (peek() == '=') { advance(); toks.push_back(make(EQ_EQ, "==")); }
                else if (peek() == '>') { advance(); toks.push_back(make(FAT_ARROW, "=>")); }
                else               toks.push_back(make(EQUAL,  "="));
                break;
            }
            case '!': {
                if (peek() == '=') { advance(); toks.push_back(make(BANG_EQ, "!=")); }
                else               toks.push_back(make(BANG, "!"));
                break;
            }
            case '<': {
                if (peek() == '=') { advance(); toks.push_back(make(LT_EQ,   "<=")); }
                else if (peek() == '<') {
                    advance();
                    if (peek() == '=') { advance(); toks.push_back(make(LSHIFT_EQ, "<<=")); }
                    else               toks.push_back(make(LSHIFT, "<<"));
                }
                else               toks.push_back(make(LT,     "<"));
                break;
            }
            case '>': {
                if (peek() == '=') { advance(); toks.push_back(make(GT_EQ,   ">=")); }
                else if (peek() == '>') {
                    advance();
                    if (peek() == '=') { advance(); toks.push_back(make(RSHIFT_EQ, ">>=")); }
                    else               toks.push_back(make(RSHIFT, ">>"));
                }
                else               toks.push_back(make(GT,     ">"));
                break;
            }
            case '&': {
                if (peek() == '&') { advance(); toks.push_back(make(AND_AND, "&&")); }
                else if (peek() == '=') { advance(); toks.push_back(make(AMP_EQ, "&=")); }
                else               toks.push_back(make(AMPERSAND, "&"));
                break;
            }
            case '^': {
                if (peek() == '=') { advance(); toks.push_back(make(CARET_EQ, "^=")); }
                else               toks.push_back(make(CARET,  "^"));
                break;
            }
            case '.': {
                if (peek() == '.') { advance(); toks.push_back(make(DOT_DOT, "..")); }
                else               toks.push_back(make(DOT, "."));
                break;
            }
            case ':': {
                if (peek() == ':') { advance(); toks.push_back(make(COLON_COLON, "::")); }
                else               toks.push_back(make(COLON, ":"));
                break;
            }
            case '?': toks.push_back(make(QUESTION,  "?"));   break;
            case '(': toks.push_back(make(LPAREN,    "("));   break;
            case ')': toks.push_back(make(RPAREN,    ")"));   break;
            case '{': toks.push_back(make(L_BRACE,   "{"));   break;
            case '}': toks.push_back(make(R_BRACE,   "}"));   break;
            case '[': toks.push_back(make(L_BRACKET, "["));   break;
            case ']': toks.push_back(make(R_BRACKET, "]"));   break;
            case ',': toks.push_back(make(COMMA,     ","));   break;
            case ';': toks.push_back(make(SEMICOLON, ";"));   break;
            case '@': toks.push_back(make(AT,        "@"));   break;
            default: {
                Token t; t.type = TOK_ERROR;
                t.value = std::string(1, c);
                t.line = ln; t.col = cl;
                error("Unexpected character '" + std::string(1, c) + "'", ln, cl);
                toks.push_back(t);
                break;
            }
        }
    }

    // EOF sentinel
    Token eof; eof.type = END_OF_FILE; eof.value = "";
    eof.line = line_; eof.col = col_;
    toks.push_back(eof);
    return toks;
}

} // namespace xphage::lexer

// ============================================================
// Legacy XPhageLexer interface bridge (used by old runtime)
// ============================================================
#include "xphage/runtime.hpp"

std::vector<Token> XPhageLexer::tokenize(const std::string& source,
                                          const std::string& filename) {
    xphage::lexer::Lexer lex(source, filename);
    return lex.tokenize();
}

