// ============================================================
// xphage_parse — Pratt Parser
// Phase 1-3 Complete: Control flow, types, events, systems
// AeonCoreX Lab
// ============================================================
#include "parser.hpp"
#include "lexer.hpp"
#include <stdexcept>
#include <iostream>
#include <sstream>

namespace xphage::parse {

// ── Constructor ──────────────────────────────────────────────
Parser::Parser(std::vector<Token> tokens, std::string file)
    : tokens_(std::move(tokens)), file_(std::move(file)) {
    if (tokens_.empty() || tokens_.back().type != END_OF_FILE) {
        Token eof; eof.type = END_OF_FILE; eof.value = "";
        tokens_.push_back(eof);
    }
}

// ── Token utilities ──────────────────────────────────────────
const Token& Parser::peek(int off) const {
    size_t idx = pos_ + off;
    if (idx >= tokens_.size()) return tokens_.back();
    return tokens_[idx];
}

const Token& Parser::advance() {
    const Token& t = tokens_[pos_];
    if (pos_ + 1 < tokens_.size()) pos_++;
    return t;
}

bool Parser::check(TokenType t) const { return peek().type == t; }

bool Parser::check_any(std::initializer_list<TokenType> types) const {
    for (auto t : types) if (check(t)) return true;
    return false;
}

bool Parser::match(TokenType t) {
    if (check(t)) { advance(); return true; }
    return false;
}

bool Parser::match_any(std::initializer_list<TokenType> types) {
    for (auto t : types) if (match(t)) return true;
    return false;
}

const Token& Parser::expect(TokenType t, const std::string& msg) {
    if (!check(t)) {
        error(msg + " (got '" + peek().value + "')");
    }
    return advance();
}

void Parser::expect_generic_close(const std::string& msg) {
    if (check(RSHIFT)) {
        // Split '>>' -> '>' '>': keep one '>' in place for the caller's
        // enclosing generic, having consumed the other one here.
        Token& t = tokens_[pos_];
        t.type  = GT;
        t.value = ">";
        t.col  += 1;
        return;
    }
    expect(GT, msg);
}

void Parser::error(const std::string& msg) {
    constexpr size_t kMaxErrors = 100;
    if (errors_.size() >= kMaxErrors) return;
    // Suppress an exact duplicate at the same position immediately
    // following the previous error — prevents tight-loop cascades
    // from flooding the output with repeats of the same diagnostic.
    if (!errors_.empty()) {
        const auto& last = errors_.back();
        if (last.line == peek().line && last.col == peek().col && last.message == msg)
            return;
    }
    errors_.push_back({msg, peek().line, peek().col});
    if (errors_.size() == kMaxErrors) {
        errors_.push_back({"Too many errors, stopping further diagnostics", peek().line, peek().col});
    }
}

void Parser::sync_to_next_stmt() {
    while (!check(END_OF_FILE)) {
        if (check_any({PULSE, GLOBAL, ATOM, SHADOW, BEAM, BYPASS,
                       QUANTUM, SCAN, LINK, FUSION, R_BRACE, IF,
                       WHILE, FOR, RETURN, FORGE, NEXUS, FLUX,
                       EMIT, ABSORB, PROBE, IMPL, ASYNC, VORTEX,
                       REALM, CONST, USE, STRAND, MESH, CHRONOS,
                       ETHER, MATRIX, SYNAPSE, BREAK, CONTINUE,
                       YIELD, UNSAFE, EXTERN})) return;
        advance();
    }
}

// Call at the end of any delimiter-separated list-parsing loop body
// (function params, call arguments, struct/spawn fields, lambda
// params, weave modifier args, etc.) right after the element parse
// + optional-delimiter-match. If the cursor hasn't moved since
// `pos_before` — meaning the element parser didn't recognize
// whatever token it started on and consumed nothing, and there was
// no delimiter to match either — the loop would otherwise spin
// forever on the same token. This reports it as an error and forces
// one token of progress, the same recovery strategy used for
// top-level statements (see Program Parser::parse()'s safety net)
// and the same root cause class of bug found there.
//
// Returns true if the caller's enclosing while-loop should stop
// (only relevant at EOF, where forcing "progress" isn't possible
// and the loop's own !check(END_OF_FILE) condition will exit it on
// the next iteration regardless — this return value just avoids an
// extra redundant error from advance() being called at EOF).
bool Parser::ensure_progress_or_recover(size_t pos_before, const char* context) {
    if (pos_ != pos_before) return false; // real progress was made; nothing to do
    error(std::string("Unexpected token in ") + context + ": '" + peek().value + "'");
    if (!check(END_OF_FILE)) advance();
    return check(END_OF_FILE);
}

ASTNodePtr Parser::err_node(const std::string& msg) {
    error(msg);
    return std::make_shared<ASTNode>(NodeKind::NullLit, "", peek().line, peek().col);
}

ASTNodePtr Parser::span_node(NodeKind k, const std::string& v) {
    return std::make_shared<ASTNode>(k, v, peek().line, peek().col);
}

// ── Precedence table ─────────────────────────────────────────
Prec Parser::token_prec(TokenType t) {
    switch (t) {
        case EQUAL: case PLUS_EQ: case MINUS_EQ:
        case STAR_EQ: case SLASH_EQ:
        case PERCENT_EQ: case AMP_EQ: case PIPE_EQ: case CARET_EQ:
        case LSHIFT_EQ: case RSHIFT_EQ: return Prec::Assign;
        case PIPE_GT:                  return Prec::Pipeline;
        case PIPE_PIPE:                return Prec::Or;
        case PIPE:                     return Prec::BitOr;  // bitwise OR
        case CARET:                    return Prec::BitXor; // bitwise XOR
        case AND_AND:                  return Prec::And;
        case AMPERSAND:                return Prec::BitAnd; // bitwise AND
        case LSHIFT: case RSHIFT:      return Prec::Shift;  // bit shifts
        case EQ_EQ:   case BANG_EQ:    return Prec::Equality;
        case LT: case GT:
        case LT_EQ:   case GT_EQ:      return Prec::Compare;
        case DOT_DOT:                  return Prec::Range;
        case PLUS:    case MINUS:      return Prec::Add;
        case STAR:    case SLASH:
        case PERCENT:                  return Prec::Mul;
        case LPAREN:  case L_BRACKET:
        case DOT:     case QUESTION:   return Prec::Call;
        default:                       return Prec::None;
    }
}

bool Parser::is_right_assoc(TokenType t) {
    return t == EQUAL || t == PLUS_EQ || t == MINUS_EQ ||
           t == STAR_EQ || t == SLASH_EQ || t == PERCENT_EQ || t == AMP_EQ ||
           t == PIPE_EQ || t == CARET_EQ || t == LSHIFT_EQ || t == RSHIFT_EQ;
}

// ── Top-level parse ───────────────────────────────────────────
// Stamps span.file on every node in a subtree. The parser already
// records line/col accurately at each of its ~66 ASTNode
// construction sites, but threading the filename through every one
// of them individually would be repetitive and easy to miss on
// future additions — instead, since a single Parser instance always
// parses exactly one file, a single post-parse pass stamps the
// (uniform) filename onto every node it produced.
static void stamp_file(const ASTNodePtr& n, const std::string& file) {
    if (!n) return;
    n->span.file = file;
    for (auto& c : n->children) stamp_file(c, file);
}

Program Parser::parse() {
    Program stmts;
    // File-scope realm declaration (package style), only at the
    // start of the file (leading ~link lines may precede it):
    //     realm AeonCoreX::Capsid
    //     pulse main() -> int { ... }
    // Everything after the declaration belongs to the nested
    // realm AeonCoreX > Capsid, exactly as if the file were
    // wrapped in `realm AeonCoreX { realm Capsid { ... } }`.
    // ~link lines inside are hoisted to the top level (stdlib
    // resolution is a top-level pass; a link is not a realm
    // member). A realm main becomes the entry point (see
    // interface.cpp synthesize_realm_main).
    {
        size_t scan = pos_;
        while (scan < tokens_.size() && tokens_[scan].type == SEMICOLON) scan++;
        // Skip leading ~link "..." lines for the detection only.
        while (scan + 1 < tokens_.size() && tokens_[scan].type == LINK) {
            scan += 2;
            while (scan < tokens_.size() && tokens_[scan].type == SEMICOLON) scan++;
        }
        bool file_realm = false;
        if (scan + 1 < tokens_.size() && tokens_[scan].type == REALM &&
            tokens_[scan + 1].type == IDENTIFIER) {
            size_t q = scan + 2;
            while (q + 1 < tokens_.size() &&
                   tokens_[q].type == COLON_COLON &&
                   tokens_[q + 1].type == IDENTIFIER) q += 2;
            // No '{' after the path: file-scope form. (With '{'
            // it is the ordinary block realm, handled below.)
            file_realm = q >= tokens_.size() ||
                         tokens_[q].type != L_BRACE;
        }
        if (file_realm) {
            // Leading ~link lines first, as ordinary top-level.
            while (true) {
                while (match(SEMICOLON)) {}
                if (!check(LINK)) break;
                auto link = parse_stmt();
                if (link) stmts.push_back(link);
            }
            uint32_t ln = peek().line;
            advance(); // consume 'realm'
            std::vector<std::string> path;
            path.push_back(expect(IDENTIFIER,
                "Expected realm name after 'realm'").value);
            while (match(COLON_COLON))
                path.push_back(expect(IDENTIFIER,
                    "Expected realm name after '::'").value);
            match(SEMICOLON);
            Program body;
            while (!check(END_OF_FILE)) {
                size_t pos_before = pos_;
                try {
                    auto stmt = parse_stmt();
                    if (stmt) {
                        if (stmt->kind == NodeKind::LinkStmt)
                            stmts.push_back(stmt); // hoisted
                        else
                            body.push_back(stmt);
                    }
                } catch (...) {
                    sync_to_next_stmt();
                }
                if (pos_ == pos_before && !check(END_OF_FILE)) {
                    error("Unable to parse token: '" + peek().value + "'");
                    advance();
                }
            }
            ASTNodePtr node;
            for (size_t i = path.size(); i-- > 0;) {
                auto realm = std::make_shared<ASTNode>(
                    NodeKind::RealmDecl, path[i], ln);
                if (node) realm->children.push_back(node);
                else realm->children = body;
                node = realm;
            }
            stmts.push_back(node);
            for (auto& st : stmts) stamp_file(st, file_);
            return stmts;
        }
    }
    while (!check(END_OF_FILE)) {
        size_t pos_before = pos_;
        try {
            auto stmt = parse_stmt();
            if (stmt) stmts.push_back(stmt);
        } catch (...) {
            sync_to_next_stmt();
        }
        // Safety net: if a statement parse consumed no tokens at all
        // (a parser bug or unhandled token kind), force progress so
        // we never spin forever on malformed input.
        if (pos_ == pos_before && !check(END_OF_FILE)) {
            error("Unable to parse token: '" + peek().value + "'");
            advance();
        }
    }
    for (auto& s : stmts) stamp_file(s, file_);
    return stmts;
}

// ── Statement dispatcher ──────────────────────────────────────
ASTNodePtr Parser::parse_stmt() {
    // Optional semicolons
    while (match(SEMICOLON)) {}
    if (check(END_OF_FILE)) return nullptr;

    switch (peek().type) {
        // Phase 1
        case ASYNC:    { advance(); return parse_pulse_decl(true); }
        case PULSE:    return parse_pulse_decl(false);
        case GLOBAL:   return parse_global_decl();
        case ATOM:     return parse_atom_or_shadow();
        case SHADOW:   return parse_atom_or_shadow();
        case CONST:    return parse_const_decl();
        case IF:       return parse_if_stmt();
        case WHILE:    return parse_while_stmt();
        case FOR:      return parse_for_stmt();
        case RETURN:   return parse_return_stmt();
        case BREAK:    return parse_break_stmt();
        case CONTINUE: return parse_continue_stmt();
        case BEAM:     return parse_beam_stmt();
        case BYPASS:   return parse_bypass_stmt();
        case QUANTUM:  return parse_quantum_stmt();
        case SCAN:     return parse_scan_stmt();
        case LINK:     return parse_link_stmt();
        case CHRONOS:  return parse_chronos_stmt();
        case ETHER:    return parse_ether_stmt();
        case SYNAPSE:  return parse_synapse_stmt();
        case MATRIX:   return parse_matrix_stmt();
        case VORTEX:   return parse_vortex_stmt();
        case FINALLY: {
            // `finally` only belongs to a vortex statement; standing
            // alone it is a syntax error, not an expression.
            error("`finally` without a preceding `vortex` block");
            advance();
            if (check(L_BRACE)) parse_block();
            return nullptr;
        }
        // Phase 2
        case FORGE:    return parse_forge_decl();
        case REALM:    return parse_realm_decl();
        case NEXUS:    return parse_nexus_decl();
        case FLUX:     return parse_flux_decl();
        case IMPL:     return parse_impl_decl();
        case PROBE:    return parse_probe_stmt();
        case EMIT:     return parse_emit_stmt();
        case ABSORB:   return parse_absorb_stmt();
        case FUSION:   return parse_fusion_decl();
        case STRAND:   return parse_strand_decl();
        // Phase 3
        case USE:      return parse_use_decl();
        case YIELD:    return parse_yield_stmt();
        case EXTERN:   return parse_extern_decl();
        case UNSAFE:   return parse_unsafe_block();
        case CAPSULE:  return parse_capsule_block();
        // Phase 6
        case ENUM:     return parse_enum_decl();
        // Expression statement
        default: {
            auto expr = parse_expr();
            match(SEMICOLON);
            auto node = span_node(NodeKind::ExprStmt);
            node->children.push_back(expr);
            return node;
        }
    }
}

// ── Block: { stmts* } ────────────────────────────────────────
ASTNodePtr Parser::parse_block() {
    uint32_t ln = peek().line;
    expect(L_BRACE, "Expected '{'");
    auto block = std::make_shared<ASTNode>(NodeKind::Block, "", ln);
    while (!check(R_BRACE) && !check(END_OF_FILE)) {
        auto stmt = parse_stmt();
        if (stmt) block->children.push_back(stmt);
    }
    expect(R_BRACE, "Expected '}'");
    return block;
}

// ── pulse [name] [(params)] [-> type] { body } ───────────────
ASTNodePtr Parser::parse_pulse_decl(bool is_async) {
    uint32_t ln = peek().line; uint32_t cl = peek().col;
    advance(); // consume 'pulse'
    auto node = std::make_shared<ASTNode>(
        is_async ? NodeKind::AsyncPulseDecl : NodeKind::PulseDecl, "", ln, cl);

    // Name (optional for anonymous pulse)
    if (check(IDENTIFIER)) node->value = advance().value;

    // Generic type parameters: pulse identity<T>(x: T) -> T
    // Stored as leading TypeParamDecl children, before the real
    // parameter FieldDecls — this is safe to distinguish later
    // (monomorphization / semantic analysis) since a TypeParamDecl
    // and a FieldDecl are different NodeKinds, not by position.
    for (auto& tp : parse_type_params()) node->children.push_back(tp);

    // Parameters: (name: type, ...)
    if (check(LPAREN)) {
        advance();
        int pi = 0;
        while (!check(RPAREN) && !check(END_OF_FILE)) {
            size_t pos_before_param = pos_;
            auto param = parse_field_decl();
            if (param) {
                param->attrs["index"] = std::to_string(pi++);
                node->attrs["param_" + std::to_string(pi-1)] = param->value;
                node->attrs["param_type_" + std::to_string(pi-1)] = param->extra;
                node->children.push_back(param);
            }
            match(COMMA);
            if (ensure_progress_or_recover(pos_before_param, "parameter list")) break;
        }
        expect(RPAREN, "Expected ')'");
    }

    // Return type: -> type
    if (match(ARROW)) {
        node->extra2 = parse_type_name();
    }

    // Body
    if (check(L_BRACE)) node->children.push_back(parse_block());
    return node;
}

// ── global name = expr ────────────────────────────────────────
ASTNodePtr Parser::parse_global_decl() {
    uint32_t ln = peek().line;
    advance();
    auto node = std::make_shared<ASTNode>(NodeKind::GlobalDecl, "", ln);
    if (check(IDENTIFIER)) node->value = advance().value;
    expect(EQUAL, "Expected '='");
    node->children.push_back(parse_expr());
    return node;
}

// ── atom/shadow [name] [: type] = expr ───────────────────────
ASTNodePtr Parser::parse_atom_or_shadow() {
    uint32_t ln  = peek().line;
    bool is_atom = (peek().type == ATOM);
    advance();
    // Tuple destructuring: atom (lo, hi) = min_max(numbers) — detected
    // by a '(' where a plain identifier name would otherwise be. Each
    // bound name becomes its own Identifier child; the last child is
    // the initializer expression being destructured. Requires an
    // initializer (there's no meaningful "declare an empty tuple
    // destructure with no value" form), unlike a plain atom/shadow
    // where the initializer is optional.
    if (check(LPAREN)) {
        advance();
        auto node = std::make_shared<ASTNode>(NodeKind::TupleDestructure,
                                               is_atom ? "atom" : "shadow", ln);
        while (!check(RPAREN) && !check(END_OF_FILE)) {
            size_t pos_before = pos_;
            if (check(IDENTIFIER)) {
                node->children.push_back(
                    std::make_shared<ASTNode>(NodeKind::Identifier, advance().value, ln));
            }
            if (!match(COMMA)) break;
            if (ensure_progress_or_recover(pos_before, "tuple destructure pattern")) break;
        }
        expect(RPAREN, "Expected ')' after tuple destructure pattern");
        expect(EQUAL, "Expected '=' after tuple destructure pattern");
        node->children.push_back(parse_expr());
        match(SEMICOLON);
        return node;
    }
    auto node = std::make_shared<ASTNode>(
        is_atom ? NodeKind::AtomDecl : NodeKind::ShadowDecl, "", ln);
    if (check(IDENTIFIER)) node->value = advance().value;
    // Optional type
    if (check(COLON)) {
        advance();
        node->extra = parse_type_name();
    }
    if (match(EQUAL)) {
        node->children.push_back(parse_expr());
    }
    match(SEMICOLON);
    return node;
}

// ── const name: type = expr ──────────────────────────────────
ASTNodePtr Parser::parse_const_decl() {
    uint32_t ln = peek().line;
    advance();
    auto node = std::make_shared<ASTNode>(NodeKind::ConstDecl, "", ln);
    if (check(IDENTIFIER)) node->value = advance().value;
    if (check(COLON)) { advance(); node->extra = parse_type_name(); }
    expect(EQUAL, "Expected '='");
    node->children.push_back(parse_expr());
    match(SEMICOLON);
    return node;
}

// ── if cond { body } [elif cond { body }]* [else { body }] ───
ASTNodePtr Parser::parse_if_stmt() {
    uint32_t ln = peek().line;
    advance(); // 'if'
    auto node = std::make_shared<ASTNode>(NodeKind::IfStmt, "", ln);
    node->children.push_back(parse_expr());    // condition
    node->children.push_back(parse_block());   // then-body

    // elif chains
    while (check(ELIF)) {
        uint32_t eln = peek().line;
        advance();
        auto elif = std::make_shared<ASTNode>(NodeKind::ElifStmt, "", eln);
        elif->children.push_back(parse_expr());
        elif->children.push_back(parse_block());
        node->children.push_back(elif);
    }
    // else
    if (check(ELSE)) {
        uint32_t eln = peek().line;
        advance();
        auto el = std::make_shared<ASTNode>(NodeKind::ElseStmt, "", eln);
        el->children.push_back(parse_block());
        node->children.push_back(el);
    }
    return node;
}

// ── while cond { body } ──────────────────────────────────────
ASTNodePtr Parser::parse_while_stmt() {
    uint32_t ln = peek().line;
    advance();
    auto node = std::make_shared<ASTNode>(NodeKind::WhileStmt, "", ln);
    node->children.push_back(parse_expr());
    node->children.push_back(parse_block());
    return node;
}

// ── for var in expr { body } ─────────────────────────────────
ASTNodePtr Parser::parse_for_stmt() {
    uint32_t ln = peek().line;
    advance();
    auto node = std::make_shared<ASTNode>(NodeKind::ForStmt, "", ln);
    if (check(IDENTIFIER)) node->value = advance().value;
    expect(IN, "Expected 'in'");
    node->children.push_back(parse_expr());    // iterable
    node->children.push_back(parse_block());   // body
    return node;
}

// ── return [expr] ─────────────────────────────────────────────
// The value is present only when the next token can actually start
// an expression. The old test ("anything but `}`/`;`/EOF is a
// value") made a statement after a bare return — unreachable code
// after an early exit, e.g. `return beam "never"` — a parse error
// ("Unexpected token: 'beam'"), because `beam` was fed to the
// expression parser. A statement keyword now ends the return, and
// the following statement parses normally as (unreachable) code.
// The token set mirrors parse_prefix/parse_primary exactly.
bool Parser::can_start_expr() const {
    return check_any({BANG, MINUS, TILDE, PIPE, PIPE_PIPE,
                      NUMBER_INT, NUMBER_FLOAT, STRING, CHAR_LIT, FSTRING,
                      TRUE, FALSE, SELF, NULL_LIT, LPAREN,
                      SPAWN, PROC, ENV, GLOB, CAST, TYPEOF, SIZEOF,
                      AWAIT, WEAVE, IDENTIFIER});
}

ASTNodePtr Parser::parse_return_stmt() {
    uint32_t ln = peek().line; uint32_t cl = peek().col;
    advance();
    auto node = std::make_shared<ASTNode>(NodeKind::ReturnStmt, "", ln, cl);
    if (can_start_expr())
        node->children.push_back(parse_expr());
    match(SEMICOLON);
    return node;
}

ASTNodePtr Parser::parse_break_stmt() {
    uint32_t ln = peek().line; uint32_t cl = peek().col; advance();
    match(SEMICOLON);
    return std::make_shared<ASTNode>(NodeKind::BreakStmt, "break", ln, cl);
}

ASTNodePtr Parser::parse_continue_stmt() {
    uint32_t ln = peek().line; uint32_t cl = peek().col; advance();
    match(SEMICOLON);
    return std::make_shared<ASTNode>(NodeKind::ContinueStmt, "continue", ln, cl);
}

// ── beam expr ────────────────────────────────────────────────
ASTNodePtr Parser::parse_beam_stmt() {
    uint32_t ln = peek().line; advance();
    auto node = std::make_shared<ASTNode>(NodeKind::BeamStmt, "", ln);
    node->children.push_back(parse_expr());
    match(SEMICOLON);
    return node;
}

// ── bypass "cmd" ─────────────────────────────────────────────
ASTNodePtr Parser::parse_bypass_stmt() {
    uint32_t ln = peek().line; advance();
    auto node = std::make_shared<ASTNode>(NodeKind::BypassStmt, "", ln);
    node->children.push_back(parse_expr());
    match(SEMICOLON);
    return node;
}

// ── quantum { body } ─────────────────────────────────────────
ASTNodePtr Parser::parse_quantum_stmt() {
    uint32_t ln = peek().line; advance();
    auto node = std::make_shared<ASTNode>(NodeKind::QuantumStmt, "", ln);
    if (check(L_BRACE)) node->children.push_back(parse_block());
    else if (check(STRING) || check(IDENTIFIER)) node->value = advance().value;
    match(SEMICOLON);
    return node;
}

// ── scan var ─────────────────────────────────────────────────
ASTNodePtr Parser::parse_scan_stmt() {
    uint32_t ln = peek().line; advance();
    auto node = std::make_shared<ASTNode>(NodeKind::ScanStmt, "", ln);
    if (check(IDENTIFIER)) node->value = advance().value;
    match(SEMICOLON);
    return node;
}

// ── ~link "module" ───────────────────────────────────────────
ASTNodePtr Parser::parse_link_stmt() {
    uint32_t ln = peek().line; advance();
    auto node = std::make_shared<ASTNode>(NodeKind::LinkStmt, "", ln);
    if (check(STRING)) {
        node->value = advance().value;
    } else if (check(IDENTIFIER)) {
        // Bare module path: identifier(/identifier)*  e.g. core/types, net/http
        std::string path = advance().value;
        while (check(SLASH) && peek(1).type == IDENTIFIER) {
            advance(); // consume '/'
            path += "/" + advance().value;
        }
        node->value = path;
    }
    match(SEMICOLON);
    return node;
}

// ── chronos ms ───────────────────────────────────────────────
ASTNodePtr Parser::parse_chronos_stmt() {
    uint32_t ln = peek().line; advance();
    auto node = std::make_shared<ASTNode>(NodeKind::ChronosStmt, "", ln);
    node->children.push_back(parse_expr());
    match(SEMICOLON);
    return node;
}

// ── ether url data ───────────────────────────────────────────
ASTNodePtr Parser::parse_ether_stmt() {
    uint32_t ln = peek().line; advance();
    auto node = std::make_shared<ASTNode>(NodeKind::EtherStmt, "", ln);
    node->children.push_back(parse_expr());
    if (!check_any({SEMICOLON, R_BRACE, END_OF_FILE}))
        node->children.push_back(parse_expr());
    match(SEMICOLON);
    return node;
}

// ── synapse id api ───────────────────────────────────────────
ASTNodePtr Parser::parse_synapse_stmt() {
    uint32_t ln = peek().line; advance();
    auto node = std::make_shared<ASTNode>(NodeKind::SynapseStmt, "", ln);
    if (check(IDENTIFIER) || check(STRING)) node->value  = advance().value;
    if (check(IDENTIFIER) || check(STRING)) node->extra  = advance().value;
    match(SEMICOLON);
    return node;
}

// ── matrix name[size] ────────────────────────────────────────
ASTNodePtr Parser::parse_matrix_stmt() {
    uint32_t ln = peek().line; advance();
    auto node = std::make_shared<ASTNode>(NodeKind::MatrixStmt, "", ln);
    if (check(IDENTIFIER)) node->value = advance().value;
    if (match(L_BRACKET)) {
        node->children.push_back(parse_expr());
        expect(R_BRACKET, "Expected ']'");
    }
    match(SEMICOLON);
    return node;
}

// ── vortex { body } [catch (e) { body }] [finally { body }] ──
// `catch` stays contextual (an identifier the parser recognises
// only here, so existing code may still name a variable `catch`);
// `finally` is a reserved keyword (vision-book Appendix A,
// Phase 1). The finally block is wrapped in a FinallyStmt child
// so consumers can tell it apart from a catch block when there
// is no catch — the same convention ElseStmt uses inside IfStmt.
ASTNodePtr Parser::parse_vortex_stmt() {
    uint32_t ln = peek().line; advance();
    auto node = std::make_shared<ASTNode>(NodeKind::VortexStmt, "", ln);
    node->children.push_back(parse_block()); // try body
    // Optional catch block
    if (check(IDENTIFIER) && peek().value == "catch") {
        advance();
        if (match(LPAREN)) {
            if (check(IDENTIFIER)) node->value = advance().value; // error var
            expect(RPAREN, "Expected ')'");
        }
        node->children.push_back(parse_block()); // catch body
    }
    // Optional finally block — always last; a `catch` after it is
    // a syntax error with a message that says so, instead of the
    // identifier-statement confusion it would otherwise become.
    if (check(FINALLY)) {
        uint32_t fln = peek().line; uint32_t fcl = peek().col;
        advance();
        auto fin = std::make_shared<ASTNode>(NodeKind::FinallyStmt, "", fln, fcl);
        fin->children.push_back(parse_block()); // finally body
        node->children.push_back(fin);
        if (check(IDENTIFIER) && peek().value == "catch")
            error("`catch` must come before `finally` in a vortex statement");
    }
    return node;
}

// ── forge Name { fields } ────────────────────────────────────
ASTNodePtr Parser::parse_forge_decl() {
    uint32_t ln = peek().line; uint32_t cl = peek().col; advance();
    auto node = std::make_shared<ASTNode>(NodeKind::ForgeDecl, "", ln, cl);
    if (check(IDENTIFIER)) node->value = advance().value;
    // Generic type parameters: forge Box<T> { value: T }
    for (auto& tp : parse_type_params()) node->children.push_back(tp);
    expect(L_BRACE, "Expected '{'");
    while (!check(R_BRACE) && !check(END_OF_FILE)) {
        size_t pos_before_field = pos_;
        auto field = parse_field_decl();
        if (field) node->children.push_back(field);
        match(SEMICOLON);
        // parse_field_decl consumes nothing on a token it does not
        // recognise (e.g. the ',' of a comma-separated field list,
        // which this grammar does not use) and always returns a node,
        // so without this guard the loop spun forever pushing empty
        // FieldDecl nodes — unbounded memory growth on a one-token
        // syntax error, OOM-killed before the diagnostic ever printed.
        if (ensure_progress_or_recover(pos_before_field, "forge field list")) break;
    }
    expect(R_BRACE, "Expected '}'");
    return node;
}

// ── enum Name { Variant  Variant(Type, Type)  ... } ───────────
// A simple variant (no payload) is just a bare identifier line;
// a data-carrying variant looks like a tuple-style call:
// `Error(str)`, `NotFound(int)`. Each variant becomes an
// EnumVariant child node: .value = variant name, .children = one
// TypeAnnot-shaped node per payload slot (.extra = the type name,
// reusing parse_type_name() so payload types can be anything a
// normal type annotation can be, including realm-qualified types).
// ── <T> / <T: Bound> / <T, U: Bound> generic type-parameter list ──
// Called speculatively right after a pulse/forge/enum's name; a
// position where '<' can only mean "a type-parameter list starts
// here" (never a less-than comparison), so no lookahead/backtracking
// is needed the way an expression-context '<' would require.
std::vector<ASTNodePtr> Parser::parse_type_params() {
    std::vector<ASTNodePtr> params;
    if (!check(LT)) return params;
    advance();
    while (!check(GT) && !check(END_OF_FILE)) {
        size_t pos_before = pos_;
        if (check(IDENTIFIER)) {
            uint32_t ln = peek().line;
            auto p = std::make_shared<ASTNode>(NodeKind::TypeParamDecl, "", ln);
            p->value = advance().value;
            if (check(COLON)) {
                advance();
                if (check(IDENTIFIER)) {
                    p->extra = advance().value;
                    // Multiple bounds: `T: Ord + Clone`. Stored as one
                    // '+'-joined string ("Ord+Clone") in the same field
                    // a single bound always used, so every existing
                    // reader that treats it as one name keeps working
                    // for the single-bound case; the semantic analyzer
                    // splits on '+' to check each bound separately.
                    while (check(PLUS)) {
                        advance();
                        if (!check(IDENTIFIER)) break;
                        p->extra += "+" + advance().value;
                    }
                }
            }
            params.push_back(p);
        } else {
            advance();
        }
        match(COMMA);
        if (ensure_progress_or_recover(pos_before, "type parameter list")) break;
    }
    expect_generic_close("Expected '>' after type parameter list");
    return params;
}

ASTNodePtr Parser::parse_enum_decl() {
    uint32_t ln = peek().line; uint32_t cl = peek().col; advance(); // consume 'enum'
    auto node = std::make_shared<ASTNode>(NodeKind::EnumDecl, "", ln, cl);
    if (check(IDENTIFIER)) node->value = advance().value;
    // Generic type parameters: enum Option<T> { Some(T)  None }
    for (auto& tp : parse_type_params()) node->children.push_back(tp);
    expect(L_BRACE, "Expected '{'");
    while (!check(R_BRACE) && !check(END_OF_FILE)) {
        size_t pos_before_variant = pos_;
        if (!check(IDENTIFIER)) { advance(); continue; }
        uint32_t vln = peek().line;
        auto variant = std::make_shared<ASTNode>(NodeKind::EnumVariant, "", vln);
        variant->value = advance().value;
        if (check(LPAREN)) {
            advance();
            while (!check(RPAREN) && !check(END_OF_FILE)) {
                auto payload_type = std::make_shared<ASTNode>(NodeKind::TypeAnnot, "", peek().line);
                payload_type->extra = parse_type_name();
                variant->children.push_back(payload_type);
                if (!match(COMMA)) break;
            }
            expect(RPAREN, "Expected ')' after enum variant payload types");
        }
        node->children.push_back(variant);
        match(COMMA);
        if (ensure_progress_or_recover(pos_before_variant, "enum variant list")) break;
    }
    expect(R_BRACE, "Expected '}'");
    return node;
}

// ── realm Name { decl* } → C++ namespace ──────────────────────
// A realm groups forge/nexus/const/pulse/flux/impl/nested realm
// declarations under a named scope, accessed via Name::member
ASTNodePtr Parser::parse_realm_decl() {
    uint32_t ln = peek().line; advance(); // consume 'realm'
    // Qualified path: `realm AeonCoreX::Capsid { ... }` is the
    // nested realm AeonCoreX > Capsid, same as nesting blocks.
    std::vector<std::string> path;
    if (check(IDENTIFIER)) path.push_back(advance().value);
    while (check(COLON_COLON)) {
        advance();
        if (check(IDENTIFIER)) path.push_back(advance().value);
        else error("Expected realm name after '::'");
    }
    if (!check(L_BRACE)) {
        // File-scope form reached anywhere but the file start
        // (parse() handles that case before the statement loop).
        error("file-scope realm declaration (`realm " +
              (path.empty() ? std::string("Name") : path[0]) +
              "::...` without a block) must be the first "
              "declaration in the file; use `realm Name { ... }` "
              "for a block realm here");
        match(SEMICOLON);
        return std::make_shared<ASTNode>(NodeKind::RealmDecl,
                                         path.empty() ? "" : path[0], ln);
    }
    advance(); // consume '{'
    Program body;
    while (!check(R_BRACE) && !check(END_OF_FILE)) {
        auto stmt = parse_stmt();
        if (stmt) body.push_back(stmt);
    }
    expect(R_BRACE, "Expected '}'");
    ASTNodePtr node;
    for (size_t i = path.size(); i-- > 0;) {
        auto realm = std::make_shared<ASTNode>(NodeKind::RealmDecl, path[i], ln);
        if (node) realm->children.push_back(node);
        else realm->children = body;
        node = realm;
    }
    if (!node) node = std::make_shared<ASTNode>(NodeKind::RealmDecl, "", ln);
    return node;
}

// ── nexus Name { methods } ───────────────────────────────────
ASTNodePtr Parser::parse_nexus_decl() {
    uint32_t ln = peek().line; uint32_t cl = peek().col; advance();
    auto node = std::make_shared<ASTNode>(NodeKind::NexusDecl, "", ln, cl);
    if (check(IDENTIFIER)) node->value = advance().value;
    expect(L_BRACE, "Expected '{'");
    while (!check(R_BRACE) && !check(END_OF_FILE)) {
        size_t pos_before_method = pos_;
        auto method = parse_method_decl();
        if (method) node->children.push_back(method);
        match(SEMICOLON);
        // Same no-progress spin as parse_forge_decl (see its comment):
        // parse_method_decl consumes nothing on an unrecognised token
        // such as a ',' between method signatures.
        if (ensure_progress_or_recover(pos_before_method, "nexus method list")) break;
    }
    expect(R_BRACE, "Expected '}'");
    return node;
}

// ── flux name: type = expr ───────────────────────────────────
ASTNodePtr Parser::parse_flux_decl() {
    uint32_t ln = peek().line; advance();
    auto node = std::make_shared<ASTNode>(NodeKind::FluxDecl, "", ln);
    if (check(IDENTIFIER)) node->value = advance().value;
    if (check(COLON)) { advance(); node->extra = parse_type_name(); }
    if (match(EQUAL)) node->children.push_back(parse_expr());
    match(SEMICOLON);
    return node;
}

// ── impl Nexus for Forge { methods } ─────────────────────────
ASTNodePtr Parser::parse_impl_decl() {
    uint32_t ln = peek().line; uint32_t cl = peek().col; advance();
    auto node = std::make_shared<ASTNode>(NodeKind::ImplDecl, "", ln, cl);
    // Generic impl: impl<T> Box<T> { ... }. The type-parameter list,
    // if present, comes immediately after `impl` — stored as leading
    // TypeParamDecl children (same convention pulse/forge/enum use),
    // consumed by monomorphize.cpp the same way a generic forge's own
    // TypeParamDecl children are.
    for (auto& tp : parse_type_params()) node->children.push_back(tp);
    // First identifier: ambiguous until we see whether `for` follows.
    // `impl Nexus for Type { }` — this identifier is the nexus name.
    // `impl Type { }` (inherent impl, no nexus) — this identifier IS
    // the type name. 'for' lexes as the dedicated FOR token (the same
    // one used by for-loops), never as a plain IDENTIFIER, so the
    // previous check here (`check(IDENTIFIER) && peek().value ==
    // "for"`) could never be true — every `impl Nexus for Type`
    // parsed as if "Nexus" were the type name instead (node->extra
    // left empty, "for" then rejected as an unexpected token), and
    // conversely the inherent-impl form `impl Type { }` left the type
    // name sitting in node->value with node->extra empty — neither
    // form's method bodies were ever reachable by anything looking
    // for the type name in node->extra (semantic analysis's
    // check_program, or codegen's impl_methods_ registry) the way
    // both AST transpiler and IR lowering already expect.
    // A receiver may be a primitive: `impl Ord for int { ... }` (`int`, `float`,
    // `bool`, `str` lex as dedicated type tokens, not identifiers).
    auto at_type_name = [&]() {
        return check(IDENTIFIER) || check(TYPE_INT) || check(TYPE_FLOAT) ||
               check(TYPE_BOOL) || check(TYPE_STR);
    };
    // A realm-qualified name (`impl Geo::Vec2`, `impl Geo::Noisy
    // for Geo::Vec2`) keeps its full `A::B::C` path as the flat
    // type/nexus name, matching parse_type_name everywhere else.
    // Without consuming the `::` segments the parser stopped at
    // the first `::`, expected `{`, and the method loop below
    // spun on the unconsumed token until it ran out of memory.
    auto consume_qualified_suffix = [&](std::string base) -> std::string {
        while (check(COLON_COLON)) {
            advance();
            base += "::";
            if (at_type_name()) base += advance().value;
            else break;
        }
        return base;
    };
    std::string first_ident;
    if (at_type_name()) first_ident = consume_qualified_suffix(advance().value);
    // A generic receiver type repeats its type parameter(s) in angle
    // brackets here: `impl<T> Box<T> { ... }` — first_ident is "Box",
    // and this consumes the trailing "<T>" to produce the full
    // "Box<T>" flat-string type name monomorphize.cpp already expects
    // from every other type-name-bearing field (matches
    // parse_spawn_expr's identical generic-argument suffix parsing).
    auto consume_generic_suffix = [&](std::string base) -> std::string {
        if (check(LT)) {
            advance();
            base += "<" + parse_type_name();
            while (match(COMMA)) base += ", " + parse_type_name();
            expect_generic_close("Expected '>' after generic type argument(s)");
            base += ">";
        }
        return base;
    };
    if (check(FOR)) {
        advance();
        node->value = first_ident; // nexus name
        if (at_type_name()) {
            node->extra = consume_generic_suffix(
                consume_qualified_suffix(advance().value)); // type name
        }
    } else {
        node->extra = consume_generic_suffix(first_ident); // inherent impl: first_ident IS the type name
    }
    expect(L_BRACE, "Expected '{'");
    while (!check(R_BRACE) && !check(END_OF_FILE)) {
        // Method bodies inside impl are written WITHOUT the `pulse`
        // keyword in every documented example (see the language
        // book's Chapter 8 impl examples — `area() -> float { ... }`,
        // never `pulse area() -> float { ... }`). parse_method_decl
        // already handles exactly this (falling back to
        // parse_pulse_decl only if it happens to see a `pulse`
        // keyword) — calling parse_pulse_decl(false) directly here
        // (the previous version of this code) unconditionally
        // consumed the current token assuming it was `pulse`, which
        // meant it silently ate each method's own name instead: not
        // a single impl method body in the language was ever parsed
        // with its real name intact.
        size_t pos_before_method = pos_;
        auto method = parse_method_decl();
        if (method) node->children.push_back(method);
        match(SEMICOLON);
        // Same no-progress guard as parse_nexus_decl: an
        // unrecognised token must not spin this loop forever.
        if (ensure_progress_or_recover(pos_before_method, "impl method list")) break;
    }
    expect(R_BRACE, "Expected '}'");
    return node;
}

// ── use module::name ─────────────────────────────────────────
ASTNodePtr Parser::parse_use_decl() {
    uint32_t ln = peek().line; advance();
    auto node = std::make_shared<ASTNode>(NodeKind::UseDecl, "", ln);
    std::string path;
    while (check(IDENTIFIER) || check(COLON_COLON) || check(STAR)) {
        path += advance().value;
    }
    node->value = path;
    match(SEMICOLON);
    return node;
}

// ── extern "C" pulse name(params) -> ret ; ───────────────────
// FFI declaration: no body, just a signature that the linker
// resolves against an externally-supplied symbol (a C library,
// a Rust cdylib exporting #[no_mangle] extern "C" functions,
// or any other System V / Win64 ABI compatible object).
ASTNodePtr Parser::parse_extern_decl() {
    uint32_t ln = peek().line;
    advance(); // consume 'extern'

    std::string abi = "C";
    if (check(STRING)) abi = advance().value;

    // extern "C" { pulse a(...) -> t  pulse b(...) -> t ... }
    // is also accepted as a block form, producing multiple
    // ExternDecl siblings wrapped in a Block for convenience.
    if (check(L_BRACE)) {
        advance();
        auto block = std::make_shared<ASTNode>(NodeKind::Block, "", ln);
        while (!check(R_BRACE) && !check(END_OF_FILE)) {
            if (!check(PULSE)) { error("Expected 'pulse' inside extern block"); advance(); continue; }
            auto decl = parse_one_extern_pulse(abi, peek().line);
            block->children.push_back(decl);
        }
        expect(R_BRACE, "Expected '}'");
        return block;
    }

    if (!check(PULSE)) {
        error("Expected 'pulse' after extern \"" + abi + "\"");
        return std::make_shared<ASTNode>(NodeKind::ExternDecl, "", ln);
    }
    return parse_one_extern_pulse(abi, ln);
}

ASTNodePtr Parser::parse_one_extern_pulse(const std::string& abi, uint32_t ln) {
    advance(); // consume 'pulse'
    auto node = std::make_shared<ASTNode>(NodeKind::ExternDecl, "", ln);
    node->extra = abi; // ABI string, e.g. "C"

    if (check(IDENTIFIER)) node->value = advance().value;

    if (check(LPAREN)) {
        advance();
        int pi = 0;
        while (!check(RPAREN) && !check(END_OF_FILE)) {
            size_t pos_before_param = pos_;
            auto param = parse_field_decl();
            if (param) {
                param->attrs["index"] = std::to_string(pi++);
                node->attrs["param_" + std::to_string(pi-1)] = param->value;
                node->attrs["param_type_" + std::to_string(pi-1)] = param->extra;
                node->children.push_back(param);
            }
            match(COMMA);
            if (ensure_progress_or_recover(pos_before_param, "extern parameter list")) break;
        }
        expect(RPAREN, "Expected ')'");
    }

    if (match(ARROW)) {
        node->extra2 = parse_type_name();
    } else {
        node->extra2 = "void";
    }

    // Lysogen Phase 6 — FFI contract clause:
    //   extern "C" pulse read(p: *mut u8, n: int) -> int
    //       contract { nonnull(p) length(p, n) owner(caller)
    //                  free(none) thread(safe) callback(none) }
    // `contract` is contextual (an ordinary identifier elsewhere,
    // so existing code naming a pulse/variable `contract` keeps
    // working). Clauses are stored normalised in
    // attrs["ffi_contract"] as "name(arg,arg);name(arg)" for the
    // semantic checker (XP3017/XP3018) and the unsafe-surface
    // report; codegen ignores them (the contract is a checked
    // declaration, not a calling-convention change).
    if (check(IDENTIFIER) && peek().value == "contract") {
        advance(); // consume 'contract'
        std::string contract;
        expect(L_BRACE, "Expected '{' after FFI contract");
        while (!check(R_BRACE) && !check(END_OF_FILE)) {
            if (!check(IDENTIFIER)) {
                error("Expected a contract clause name");
                advance();
                continue;
            }
            std::string clause = advance().value;
            std::string args;
            if (match(LPAREN)) {
                while (!check(RPAREN) && !check(END_OF_FILE)) {
                    // `thread(unsafe)`: unsafe is a keyword token,
                    // but a declared contract value here.
                    if (check(IDENTIFIER) || check(UNSAFE)) {
                        if (!args.empty()) args += ",";
                        args += advance().value;
                    } else {
                        error("Expected a contract clause argument");
                        advance();
                    }
                    match(COMMA);
                }
                expect(RPAREN, "Expected ')' after contract clause");
            }
            if (!contract.empty()) contract += ";";
            contract += clause + "(" + args + ")";
            match(SEMICOLON);
            match(COMMA);
        }
        expect(R_BRACE, "Expected '}' after FFI contract");
        node->attrs["ffi_contract"] = contract;
    }

    match(SEMICOLON);
    // extern declarations never have a body — if one is present
    // by mistake, that's a usage error the user should be told
    // about rather than silently ignored.
    if (check(L_BRACE)) {
        error("extern \"" + abi + "\" function declarations cannot have a body");
        parse_block(); // consume and discard to recover cleanly
    }
    return node;
}

// ── unsafe { body } ────────────────────────────────────────────
// Transparent to codegen: the block's statements are emitted
// as-is. This exists so raw-pointer / FFI code can be visually
// and semantically marked as a deliberate trust boundary, the
// same way Rust's `unsafe` works.
ASTNodePtr Parser::parse_unsafe_block() {
    uint32_t ln = peek().line;
    advance(); // consume 'unsafe'
    auto node = std::make_shared<ASTNode>(NodeKind::UnsafeBlock, "", ln);
    node->children.push_back(parse_block());
    return node;
}

// ── capsule [name] { body } ────────────────────────────────────
// Lysogen Memory Model Phase 2: a lexical memory region. The
// optional name is documentation for diagnostics and the
// allocation report (`capsule request { ... }`); it introduces
// no binding. Aggregate allocations inside the block are
// arena-backed and released in bulk at block exit on the
// xprt backends; the checker rejects an aggregate escaping the
// capsule (XP3009), while scalars and output cross freely.
ASTNodePtr Parser::parse_capsule_block() {
    uint32_t ln = peek().line; uint32_t cl = peek().col;
    advance(); // consume 'capsule'
    std::string name;
    if (check(IDENTIFIER)) name = advance().value;
    auto node = std::make_shared<ASTNode>(NodeKind::CapsuleBlock, name, ln, cl);
    node->children.push_back(parse_block());
    return node;
}

// ── probe expr { arms } ──────────────────────────────────────
ASTNodePtr Parser::parse_probe_stmt() {
    uint32_t ln = peek().line; advance();
    auto node = std::make_shared<ASTNode>(NodeKind::ProbeStmt, "", ln);
    node->children.push_back(parse_expr()); // subject
    expect(L_BRACE, "Expected '{'");
    while (!check(R_BRACE) && !check(END_OF_FILE)) {
        if (match(SEMICOLON)) continue;
        if (!check(DIVERGE)) {
            // Anything else here used to be skipped token by token
            // until the next `diverge` or `}` — so the Rust-style
            // arm form `Pattern => body` (no `diverge`, no braces)
            // compiled cleanly and silently did NOTHING: the whole
            // probe was a no-op and the program ran on with a wrong
            // answer. A probe arm must start with `diverge`; say so,
            // naming the `=>` form specifically when that is what
            // was written, then recover at the next real arm (or the
            // closing brace) so one bad arm is one diagnostic.
            bool fat_arrow = false;
            for (int i = 0; ; i++) {
                TokenType t = peek(i).type;
                if (t == FAT_ARROW) { fat_arrow = true; break; }
                if (t == DIVERGE || t == L_BRACE || t == R_BRACE ||
                    t == SEMICOLON || t == END_OF_FILE) break;
            }
            if (fat_arrow)
                error("probe arms are written `diverge Pattern -> ...`, not "
                      "`Pattern => ...` (replace `=>` with `->` and start "
                      "the arm with `diverge`)");
            else
                error("expected `diverge` to start a probe arm (got '" +
                      peek().value + "')");
            int depth = 0;
            while (!check(END_OF_FILE)) {
                if (depth == 0 && (check(DIVERGE) || check(R_BRACE))) break;
                if (check(L_BRACE)) depth++;
                else if (check(R_BRACE)) depth--;
                advance();
            }
            continue;
        }
        uint32_t aln = peek().line; advance();
        auto arm = std::make_shared<ASTNode>(NodeKind::ProbeArm, "", aln);
        // Pattern: string, number, identifier/wildcard, or an
        // enum-qualified variant pattern (EnumName.Variant, optionally
        // EnumName.Variant(binding1, binding2, ...) to destructure a
        // data-carrying variant's payload into named bindings).
        //
        // The enum-qualified form previously didn't exist at all —
        // only a single bare token was accepted here, so
        // `diverge Status.Error(msg) -> ...` (documented in the
        // language book's enum chapter) could never actually be
        // written; the parser would consume "Status" as the whole
        // pattern and then fail expecting '->' where '.' appeared.
        if (check(IDENTIFIER)) {
            std::string pat = advance().value;
            // Realm-qualified enum pattern outside the realm:
            // Geo::Shape::Circle(r) or Geo::Shape.Circle(r). Both
            // normalise to "Geo::Shape.Circle" (qualified enum name,
            // dot, variant) — the shape every backend's probe
            // emission splits at the last dot.
            while (check(COLON_COLON)) {
                advance();
                if (!check(IDENTIFIER)) break;
                std::string seg = advance().value;
                if (check(COLON_COLON) || check(DOT)) pat += "::" + seg;
                else pat += "." + seg;
            }
            if (check(DOT)) {
                advance();
                if (check(IDENTIFIER)) pat += "." + advance().value;
            }
            if (pat.find('.') != std::string::npos) {
                if (check(LPAREN)) {
                    advance();
                    std::vector<std::string> bindings;
                    while (!check(RPAREN) && !check(END_OF_FILE)) {
                        if (check(IDENTIFIER)) bindings.push_back(advance().value);
                        if (!match(COMMA)) break;
                    }
                    expect(RPAREN, "Expected ')' after enum variant pattern bindings");
                    std::string joined;
                    for (size_t i = 0; i < bindings.size(); i++) {
                        if (i) joined += ",";
                        joined += bindings[i];
                    }
                    arm->attrs["bindings"] = joined;
                }
            }
            arm->value = pat;
        } else if (check_any({STRING, NUMBER_INT, NUMBER_FLOAT, TRUE, FALSE,
                              CHAR_LIT})) {
            // Bool patterns (`diverge true -> ...`, the book's form)
            // and char patterns (`diverge 'a' -> ...`, stored as the
            // decimal codepoint the lexer already produced) are
            // literal patterns exactly like numbers/strings. They
            // used to fall through with an empty pattern and fail
            // with a cascade of "Expected '->'" errors.
            arm->value = advance().value;
        } else if (check(MINUS) &&
                   (peek(1).type == NUMBER_INT || peek(1).type == NUMBER_FLOAT)) {
            // Negative literal pattern: `diverge -1 -> ...`.
            advance(); // '-'
            arm->value = "-" + advance().value;
        }
        if (check(FAT_ARROW)) {
            // `diverge Pattern => ...`: hard error (never a silent
            // no-op arm), but consume the `=>` so the arm body still
            // parses and this stays a single diagnostic.
            error("probe arms use `->`, not `=>` "
                  "(write `diverge Pattern -> ...`)");
            advance();
        } else {
            expect(ARROW, "Expected '->'");
        }
        if (check(L_BRACE)) {
            arm->children.push_back(parse_block());
        } else if (check_any({BEAM, BYPASS, SCAN, CHRONOS, RETURN,
                               BREAK, CONTINUE, EMIT, QUANTUM, YIELD})) {
            // Statement keyword — parse it as a block of one
            auto blk = std::make_shared<ASTNode>(NodeKind::Block, "", peek().line);
            blk->children.push_back(parse_stmt());
            arm->children.push_back(blk);
        } else {
            arm->children.push_back(parse_expr());
        }
        node->children.push_back(arm);
        match(SEMICOLON);
    }
    expect(R_BRACE, "Expected '}'");
    return node;
}

// ── emit "event" { data_key: data_val } ──────────────────────
ASTNodePtr Parser::parse_emit_stmt() {
    uint32_t ln = peek().line; advance();
    auto node = std::make_shared<ASTNode>(NodeKind::EmitStmt, "", ln);
    if (check(STRING)) node->value = advance().value;
    if (check(L_BRACE)) {
        advance();
        while (!check(R_BRACE) && !check(END_OF_FILE)) {
            size_t pos_before_field = pos_;
            std::string k, v;
            if (check(IDENTIFIER) || check(STRING)) k = advance().value;
            if (match(COLON) && (check(STRING) || check(IDENTIFIER) || check(NUMBER_INT)))
                v = advance().value;
            node->attrs[k] = v;
            match(COMMA);
            if (ensure_progress_or_recover(pos_before_field, "emit payload")) break;
        }
        expect(R_BRACE, "Expected '}'");
    }
    match(SEMICOLON);
    return node;
}

// ── absorb "event" { body } ──────────────────────────────────
ASTNodePtr Parser::parse_absorb_stmt() {
    uint32_t ln = peek().line; advance();
    auto node = std::make_shared<ASTNode>(NodeKind::AbsorbStmt, "", ln);
    if (check(STRING)) node->value = advance().value;
    if (check(L_BRACE)) node->children.push_back(parse_block());
    match(SEMICOLON);
    return node;
}

// ── yield expr ───────────────────────────────────────────────
ASTNodePtr Parser::parse_yield_stmt() {
    uint32_t ln = peek().line; advance();
    auto node = std::make_shared<ASTNode>(NodeKind::YieldStmt, "", ln);
    if (can_start_expr())
        node->children.push_back(parse_expr());
    match(SEMICOLON);
    return node;
}

// ── fusion Name { body } ─────────────────────────────────────
ASTNodePtr Parser::parse_fusion_decl() {
    uint32_t ln = peek().line; advance();
    auto node = std::make_shared<ASTNode>(NodeKind::FusionDecl, "", ln);
    if (check(IDENTIFIER)) node->value = advance().value;
    if (check(L_BRACE))    node->children.push_back(parse_block());
    return node;
}

// ── strand name { animations } ───────────────────────────────
ASTNodePtr Parser::parse_strand_decl() {
    uint32_t ln = peek().line; advance();
    auto node = std::make_shared<ASTNode>(NodeKind::StrandDecl, "", ln);
    if (check(IDENTIFIER)) node->value = advance().value;
    if (check(L_BRACE))    node->children.push_back(parse_block());
    return node;
}

// ══════════════════════════════════════════════════════════════
// PRATT EXPRESSION PARSER
// Precedence climbing: assign → pipeline → or → and → eq →
//   cmp → range → bitor → bitxor → bitand → shift → add → mul →
//   unary → call/postfix → primary
// ══════════════════════════════════════════════════════════════

ASTNodePtr Parser::parse_expr(Prec min_prec) {
    auto left = parse_prefix();

    while (true) {
        Prec prec = token_prec(peek().type);
        if (prec == Prec::None) break;
        if (!is_right_assoc(peek().type) && prec <= min_prec) break;
        if ( is_right_assoc(peek().type) && prec <  min_prec) break;
        // For right-assoc operators pass same prec (allow chain); else prec (next level up)
        left = parse_infix(left, is_right_assoc(peek().type) ?
            static_cast<Prec>(static_cast<int>(prec) - 1) : prec);
    }
    return left;
}

ASTNodePtr Parser::parse_prefix() {
    // Unary operators
    if (check(BANG)) {
        advance();
        auto n = span_node(NodeKind::UnaryOp, "!");
        n->children.push_back(parse_expr(Prec::Unary));
        return n;
    }
    if (check(MINUS)) {
        advance();
        auto n = span_node(NodeKind::UnaryOp, "-");
        n->children.push_back(parse_expr(Prec::Unary));
        return n;
    }
    if (check(TILDE)) {        // bitwise NOT
        advance();
        auto n = span_node(NodeKind::UnaryOp, "~");
        n->children.push_back(parse_expr(Prec::Unary));
        return n;
    }
    if (check(AMPERSAND)) {    // address-of (FFI out-parameters)
        advance();
        auto n = span_node(NodeKind::UnaryOp, "&");
        n->children.push_back(parse_expr(Prec::Unary));
        return n;
    }
    if (check(STAR)) {         // dereference a raw pointer (FFI)
        advance();
        auto n = span_node(NodeKind::UnaryOp, "*");
        n->children.push_back(parse_expr(Prec::Unary));
        return n;
    }

    // Lambda: |params| body  or  |x: int| expr. In prefix position
    // `||` can only be an empty parameter list (binary `||` is
    // handled infix), so `|| expr` is a zero-parameter closure.
    if (check(PIPE) || check(PIPE_PIPE)) return parse_lambda();

    return parse_primary();
}

ASTNodePtr Parser::parse_infix(ASTNodePtr left, Prec min_prec) {
    TokenType op = peek().type;

    // Assignment operators (right-assoc)
    if (op == EQUAL || op == PLUS_EQ || op == MINUS_EQ ||
        op == STAR_EQ || op == SLASH_EQ || op == PERCENT_EQ || op == AMP_EQ ||
        op == PIPE_EQ || op == CARET_EQ || op == LSHIFT_EQ || op == RSHIFT_EQ) {
        std::string opStr = advance().value;
        auto node = span_node(NodeKind::AssignExpr, opStr);
        node->children.push_back(left);
        node->children.push_back(parse_expr(min_prec));
        return node;
    }

    // Pipeline: expr |> func
    if (op == PIPE_GT) {
        advance();
        auto node = span_node(NodeKind::PipelineExpr, "|>");
        node->children.push_back(left);
        node->children.push_back(parse_expr(Prec::Pipeline));
        return node;
    }

    // Range: start .. end
    if (op == DOT_DOT) {
        advance();
        auto node = span_node(NodeKind::RangeExpr, "..");
        node->children.push_back(left);
        node->children.push_back(parse_expr(Prec::Range));
        return node;
    }

    // Call: expr(args)
    if (op == LPAREN) return parse_call(left);

    // Index: expr[idx]
    if (op == L_BRACKET) return parse_index(left);

    // Member: expr.field
    if (op == DOT) return parse_member(left);

    // Error propagation: expr?
    if (op == QUESTION) {
        advance();
        auto node = span_node(NodeKind::PropagateExpr, "?");
        node->children.push_back(left);
        return node;
    }

    // Binary operators
    std::string opStr = advance().value;
    auto node = span_node(NodeKind::BinaryOp, opStr);
    node->children.push_back(left);
    node->children.push_back(parse_expr(
        static_cast<Prec>(static_cast<int>(token_prec(op)))));
    return node;
}

// ── Primary expressions ───────────────────────────────────────
// Parses every `{expr}` interpolation of an f-string into an AST and stores them,
// in order, as the literal's children (`attrs["parts"]` = how many). The raw
// text stays in `value` for the literal segments. Doing this once, here, lets
// every later stage — the numeric typer, monomorphization, trait lowering, all
// three backends — see the interpolated expressions as ordinary nodes instead
// of re-lexing text of their own. The segmentation (brace-depth aware, no
// escapes) is the same one the backends use. An empty, unterminated, or
// unparseable interpolation is a parse error (XP1000): it must never be
// silently dropped or replaced with 0/"" by a backend.
void Parser::attach_fstring_parts(const ASTNodePtr& n) {
    const std::string& raw = n->value;
    std::vector<std::string> exprs;
    std::string buf;
    bool in_expr = false;
    int depth = 0;
    for (size_t i = 0; i < raw.size(); i++) {
        if (!in_expr) {
            if (raw[i] == '{') { in_expr = true; depth = 1; buf.clear(); }
        } else if (raw[i] == '{') { depth++; buf += raw[i]; }
        else if (raw[i] == '}') {
            if (--depth == 0) { exprs.push_back(buf); in_expr = false; }
            else buf += raw[i];
        } else buf += raw[i];
    }
    if (in_expr) {
        errors_.push_back({"unterminated f-string interpolation: missing '}'",
                           n->span.line, n->span.col});
        return;
    }
    if (exprs.empty()) return;
    std::vector<ASTNodePtr> parts;
    for (auto& text : exprs) {
        std::string e = text;
        while (!e.empty() && (e.front() == ' ' || e.front() == '\t')) e.erase(0, 1);
        while (!e.empty() && (e.back()  == ' ' || e.back()  == '\t')) e.pop_back();
        if (e.empty()) {
            errors_.push_back({"empty f-string interpolation '{}': put an expression inside the braces",
                               n->span.line, n->span.col});
            return;
        }
        xphage::lexer::Lexer lex(e, "<fstring>");
        auto toks = lex.tokenize();
        Parser sub(toks, "<fstring>");
        ASTNodePtr node = lex.has_errors() ? nullptr : sub.parse_single_expression();
        if (lex.has_errors() || sub.has_errors() || !node) {
            errors_.push_back({"invalid f-string interpolation '{" + text +
                               "}': expected a valid expression",
                               n->span.line, n->span.col});
            return;
        }
        parts.push_back(node);
    }
    std::function<void(const ASTNodePtr&)> reposition = [&](const ASTNodePtr& x) {
        if (!x) return;
        x->span.line = n->span.line;
        x->span.col  = n->span.col;
        for (auto& c : x->children) reposition(c);
    };
    for (auto& p : parts) { reposition(p); n->children.push_back(p); }
    n->attrs["parts"] = std::to_string(parts.size());
}

ASTNodePtr Parser::parse_primary() {
    uint32_t ln = peek().line, cl = peek().col;

    // Literals
    if (check(NUMBER_INT)) {
        Token tk = advance();
        auto n = std::make_shared<ASTNode>(NodeKind::IntLit, tk.value, ln, cl);
        if (!tk.suffix.empty()) n->attrs["suffix"] = tk.suffix;
        return n;
    }
    if (check(NUMBER_FLOAT)) {
        Token tk = advance();
        auto n = std::make_shared<ASTNode>(NodeKind::FloatLit, tk.value, ln, cl);
        if (!tk.suffix.empty()) n->attrs["suffix"] = tk.suffix;
        return n;
    }
    if (check(STRING)) {
        auto n = std::make_shared<ASTNode>(NodeKind::StringLit, advance().value, ln, cl);
        return n;
    }
    if (check(CHAR_LIT)) {
        auto n = std::make_shared<ASTNode>(NodeKind::CharLit, advance().value, ln, cl);
        n->attrs["ty"] = "char";
        return n;
    }
    if (check(FSTRING)) {
        auto n = std::make_shared<ASTNode>(NodeKind::FStringLit, advance().value, ln, cl);
        attach_fstring_parts(n);
        return n;
    }
    if (check(TRUE)) {
        advance();
        return std::make_shared<ASTNode>(NodeKind::BoolLit, "true", ln, cl);
    }
    if (check(FALSE)) {
        advance();
        return std::make_shared<ASTNode>(NodeKind::BoolLit, "false", ln, cl);
    }
    // `self` inside an expression (e.g. `self.value`, `return self`)
    // behaves exactly like any other identifier once past the
    // parameter-declaration position (see parse_field_decl's SELF
    // handling for that position) — there was previously no case for
    // it here at all, so any method body actually referencing self
    // (as opposed to just declaring it as a parameter) failed to
    // parse with "Unexpected token: 'self'".
    if (check(SELF)) {
        advance();
        return std::make_shared<ASTNode>(NodeKind::Identifier, "self", ln, cl);
    }
    if (check(NULL_LIT)) {
        advance();
        return std::make_shared<ASTNode>(NodeKind::NullLit, "null", ln, cl);
    }

    // Parenthesized expression, or a tuple literal: (e0, e1, ...).
    // Disambiguated by whether a comma follows the first inner
    // expression — (expr) is still plain grouping (returns the inner
    // expr directly, unwrapped, exactly as before), while (e0, e1)
    // becomes a real TupleExpr. A trailing comma before the closing
    // paren, (e0,), is accepted as a one-element tuple (mirrors how
    // Python/Rust both require the trailing comma specifically to
    // distinguish a one-element tuple from plain grouping) rather
    // than silently falling back to grouping's "unwrap the single
    // inner expr" behavior for that one case.
    if (check(LPAREN)) {
        advance();
        if (check(RPAREN)) {
            // () — empty tuple (the unit-like case; used nowhere in
            // any current book/spec example, but falling through to
            // "expect an inner expression" would be a worse failure
            // mode than just accepting it as a zero-element tuple).
            advance();
            return std::make_shared<ASTNode>(NodeKind::TupleExpr, "", ln, cl);
        }
        auto first = parse_expr();
        if (check(COMMA)) {
            auto node = std::make_shared<ASTNode>(NodeKind::TupleExpr, "", ln, cl);
            node->children.push_back(first);
            while (match(COMMA)) {
                if (check(RPAREN)) break; // trailing comma
                node->children.push_back(parse_expr());
            }
            expect(RPAREN, "Expected ')' after tuple elements");
            return node;
        }
        expect(RPAREN, "Expected ')'");
        return first;
    }

    // spawn TypeName { field: val, ... }
    if (check(SPAWN)) return parse_spawn_expr();

    // proc "cmd"
    if (check(PROC)) return parse_proc_expr();

    // env.VARNAME
    if (check(ENV))  return parse_env_expr();

    // glob "pattern"
    if (check(GLOB)) return parse_glob_expr();

    // cast(expr, Type)
    if (check(CAST)) {
        advance();
        auto node = std::make_shared<ASTNode>(NodeKind::CastExpr, "", ln, cl);
        expect(LPAREN, "Expected '('");
        node->children.push_back(parse_expr());
        expect(COMMA, "Expected ','");
        node->extra = parse_type_name();
        expect(RPAREN, "Expected ')'");
        return node;
    }

    // typeof(expr)
    if (check(TYPEOF)) {
        advance();
        auto node = std::make_shared<ASTNode>(NodeKind::TypeofExpr, "", ln, cl);
        expect(LPAREN, "Expected '('");
        node->children.push_back(parse_expr());
        expect(RPAREN, "Expected ')'");
        return node;
    }

    // sizeof(Type)
    if (check(SIZEOF)) {
        advance();
        auto node = std::make_shared<ASTNode>(NodeKind::SizeofExpr, "", ln, cl);
        expect(LPAREN, "Expected '('");
        node->extra = parse_type_name();
        expect(RPAREN, "Expected ')'");
        return node;
    }

    // await expr
    if (check(AWAIT)) {
        advance();
        auto node = std::make_shared<ASTNode>(NodeKind::AwaitExpr, "", ln, cl);
        node->children.push_back(parse_expr(Prec::Unary));
        return node;
    }

    // weave() chain
    if (check(WEAVE)) return parse_weave_expr();

    // Identifier (variable / function call) or Realm::path
    if (check(IDENTIFIER)) {
        std::string full = advance().value;
        bool is_path = false;
        while (check(COLON_COLON)) {
            advance(); // consume '::'
            is_path = true;
            full += "::";
            if (check(IDENTIFIER)) full += advance().value;
            else { error("Expected identifier after '::'"); break; }
        }
        // Explicit type arguments on a call: `zero<int>()`, `Realm::make<str, int>(x)`.
        // `name < ...` is ALSO a comparison, so this is decided by a pure token
        // lookahead (nothing is consumed or mutated until it succeeds): the
        // tokens up to the matching '>' must all be type-name tokens and the
        // closing '>' must be followed directly by '('. `a < b > (c)` is the one
        // expression this reads as a call; it needs a call-shaped operand to
        // appear at all and is the same ambiguity every language with this
        // syntax has.
        std::string type_args;
        if (check(LT)) {
            bool ok = false;
            int depth = 0;
            for (int i = 0; ; i++) {
                const Token& t = peek(i);
                if (t.type == END_OF_FILE) break;
                if (t.type == LT) depth++;
                else if (t.type == GT) depth--;
                else if (t.type == RSHIFT) depth -= 2;
                else if (t.type == COMMA || t.type == COLON_COLON || t.type == IDENTIFIER ||
                         t.type == TYPE_INT || t.type == TYPE_FLOAT || t.type == TYPE_BOOL ||
                         t.type == TYPE_STR ||
                         // function type argument: zero<pulse(int) -> int>()
                         t.type == PULSE || t.type == ARROW ||
                         t.type == LPAREN || t.type == RPAREN) { /* part of a type name */ }
                else break;
                if (depth < 0) break;
                if (depth == 0) { ok = peek(i + 1).type == LPAREN; break; }
            }
            if (ok) {
                advance(); // '<'
                type_args = parse_type_name();
                while (match(COMMA)) type_args += "," + parse_type_name();
                expect_generic_close("Expected '>' after type arguments");
            }
        }
        if (is_path) {
            auto n = std::make_shared<ASTNode>(NodeKind::PathExpr, full, ln, cl);
            if (!type_args.empty()) n->attrs["type_args"] = type_args;
            return n;
        }
        auto n = std::make_shared<ASTNode>(NodeKind::Identifier, full, ln, cl);
        if (!type_args.empty()) n->attrs["type_args"] = type_args;
        return n;
    }

    // Fallback — unknown token
    error("Unexpected token: '" + peek().value + "'");
    auto n = std::make_shared<ASTNode>(NodeKind::NullLit, "", ln, cl);
    if (!check(END_OF_FILE)) advance();
    return n;
}

ASTNodePtr Parser::parse_call(ASTNodePtr callee) {
    auto node = span_node(NodeKind::CallExpr);
    node->children.push_back(callee);
    advance(); // '('
    while (!check(RPAREN) && !check(END_OF_FILE)) {
        size_t pos_before_arg = pos_;
        node->children.push_back(parse_expr());
        match(COMMA);
        if (ensure_progress_or_recover(pos_before_arg, "call arguments")) break;
    }
    expect(RPAREN, "Expected ')'");
    return node;
}

ASTNodePtr Parser::parse_index(ASTNodePtr array) {
    auto node = span_node(NodeKind::IndexExpr);
    node->children.push_back(array);
    advance(); // '['
    node->children.push_back(parse_expr());
    expect(R_BRACKET, "Expected ']'");
    return node;
}

ASTNodePtr Parser::parse_member(ASTNodePtr obj) {
    advance(); // '.'
    auto node = span_node(NodeKind::MemberExpr);
    node->children.push_back(obj);
    if (check(IDENTIFIER)) {
        node->value = advance().value;
    } else if (check(NUMBER_INT)) {
        // Tuple positional access: point.0, point.1, ... — lexes as
        // IDENTIFIER DOT NUMBER_INT. The lexer is told when a number
        // follows a DOT so a nested access (`t.0.0`) stays two
        // indices instead of merging into the float token `0.0`.
        // node->value holds
        // the index as text ("0", "1", ...); codegen (both backends)
        // reads this the same way it reads a named field, just
        // emitting std::get<N> instead of .field_name for a value
        // whose declared/inferred type is a tuple.
        node->value = advance().value;
    }
    return node;
}

// ── lambda: |x: int, y: int| expr ───────────────────────────
// Closure value (v0.1.1 Stage 4). Forms:
//   |x: int| x * 2              expression body, return inferred
//   |x: int| -> int { ... }     block body, explicit return type
//   |x| x * 2                   parameter types from expected type
//   || 42                       zero parameters (`||` in prefix
//                               position; `| |` also works)
// Parameter types live in each FieldDecl child's `extra`, the
// return type (when written) in the LambdaExpr's `extra2` — the
// same fields PulseDecl uses, so every later pass reads a closure
// signature exactly where it reads a pulse signature. The last
// child is always the body (Block or expression).
ASTNodePtr Parser::parse_lambda() {
    uint32_t ln = peek().line;
    auto node = std::make_shared<ASTNode>(NodeKind::LambdaExpr, "", ln);
    if (check(PIPE_PIPE)) {
        advance(); // '||' — empty parameter list
    } else {
        advance(); // opening '|'
        while (!check(PIPE) && !check(END_OF_FILE)) {
            size_t pos_before_param = pos_;
            auto param = parse_field_decl();
            if (param) node->children.push_back(param);
            match(COMMA);
            if (ensure_progress_or_recover(pos_before_param, "lambda parameter list")) break;
        }
        expect(PIPE, "Expected closing '|' in lambda");
    }
    if (match(ARROW)) node->extra2 = parse_type_name();
    // Body: block or expression
    if (check(L_BRACE)) node->children.push_back(parse_block());
    else                node->children.push_back(parse_expr(Prec::Assign));
    return node;
}

// ── weave().method().method() ────────────────────────────────
ASTNodePtr Parser::parse_weave_expr() {
    uint32_t ln = peek().line;
    advance(); // 'weave'
    auto node = std::make_shared<ASTNode>(NodeKind::WeaveExpr, "weave", ln);
    if (match(LPAREN)) expect(RPAREN, "Expected ')'");
    // Parse .modifier(args) chain
    while (check(DOT)) {
        advance();
        std::string mod;
        if (check(IDENTIFIER)) mod = advance().value;
        auto m = std::make_shared<ASTNode>(NodeKind::CallExpr, mod, ln);
        if (match(LPAREN)) {
            while (!check(RPAREN) && !check(END_OF_FILE)) {
                size_t pos_before_arg = pos_;
                m->children.push_back(parse_expr());
                match(COMMA);
                if (ensure_progress_or_recover(pos_before_arg, "weave modifier arguments")) break;
            }
            expect(RPAREN, "Expected ')'");
        }
        node->children.push_back(m);
    }
    return node;
}

// ── spawn TypeName { field: val, ... } ────────────────────────
ASTNodePtr Parser::parse_spawn_expr() {
    uint32_t ln = peek().line;
    advance(); // 'spawn'
    auto node = std::make_shared<ASTNode>(NodeKind::SpawnExpr, "", ln);
    if (check(IDENTIFIER)) {
        std::string tname = advance().value;
        while (check(COLON_COLON)) {
            advance();
            tname += "::";
            if (check(IDENTIFIER)) tname += advance().value;
        }
        // Explicit generic type argument(s): `spawn Box<int> { ... }`
        // — previously unparsed (this loop only ever handled `::`
        // qualification), so `spawn Box<int>` failed outright with a
        // cascade of "Expected '{'"/"Expected ':'" errors, since the
        // parser had no idea '<' could legally appear here at all.
        // Mirrors parse_type_name's own generic-argument parsing
        // (`Type<T>` as a flat string with the angle brackets kept
        // literally) so downstream (monomorphize.cpp's SpawnExpr
        // handling in particular) sees the identical "Box<int>" shape
        // it already expects from a type-annotation position.
        if (check(LT)) {
            advance();
            tname += "<" + parse_type_name();
            while (match(COMMA)) tname += ", " + parse_type_name();
            expect_generic_close("Expected '>' after generic type argument(s)");
            tname += ">";
        }
        node->value = tname;
    }
    expect(L_BRACE, "Expected '{'");
    while (!check(R_BRACE) && !check(END_OF_FILE)) {
        size_t pos_before_field = pos_;
        std::string k;
        if (check(IDENTIFIER)) k = advance().value;
        expect(COLON, "Expected ':'");
        auto val = parse_expr();
        val->attrs["field"] = k;
        node->children.push_back(val);
        match(COMMA);
        if (ensure_progress_or_recover(pos_before_field, "struct field list")) break;
    }
    expect(R_BRACE, "Expected '}'");
    return node;
}

// ── proc "cmd" ───────────────────────────────────────────────
ASTNodePtr Parser::parse_proc_expr() {
    uint32_t ln = peek().line;
    advance(); // 'proc'
    auto node = std::make_shared<ASTNode>(NodeKind::ProcExpr, "", ln);
    node->children.push_back(parse_expr());
    return node;
}

// ── env.VARNAME ───────────────────────────────────────────────
ASTNodePtr Parser::parse_env_expr() {
    uint32_t ln = peek().line;
    advance(); // 'env'
    auto node = std::make_shared<ASTNode>(NodeKind::EnvExpr, "", ln);
    if (check(DOT)) {
        advance();
        if (check(IDENTIFIER)) node->value = advance().value;
    }
    return node;
}

// ── glob "pattern" ────────────────────────────────────────────
ASTNodePtr Parser::parse_glob_expr() {
    uint32_t ln = peek().line;
    advance(); // 'glob'
    auto node = std::make_shared<ASTNode>(NodeKind::GlobExpr, "", ln);
    node->children.push_back(parse_expr());
    return node;
}

// ── Type name parsing ─────────────────────────────────────────
std::string Parser::parse_type_name() {
    // Tuple type: (T, U, ...) — represented as the literal source
    // text "(T, U)" (parenthesized, comma-separated), the same flat-
    // string convention every other composite type name in this
    // function already uses (e.g. "Vec<int>"). Codegen recognizes the
    // leading '(' the same way it recognizes a trailing "<...>" for a
    // generic instantiation, and maps it to std::tuple<...>.
    if (check(LPAREN)) {
        advance();
        std::string tname = "(";
        if (!check(RPAREN)) {
            tname += parse_type_name();
            while (match(COMMA)) tname += ", " + parse_type_name();
        }
        expect(RPAREN, "Expected ')' after tuple type");
        tname += ")";
        return tname;
    }
    // own T, ref T, mut_ref T
    if (check(OWN)) {
        advance();
        return "own " + parse_type_name();
    }
    if (check(REF)) {
        advance();
        return "ref " + parse_type_name();
    }
    if (check(MUT_REF)) {
        advance();
        return "mut_ref " + parse_type_name();
    }
    // Raw pointer: *mut T / *const T  (FFI / unsafe interop)
    if (check(STAR)) {
        advance();
        std::string qualifier;
        if (check(CONST)) { advance(); qualifier = "const"; }
        else if (check(IDENTIFIER) && peek().value == "mut") { advance(); qualifier = "mut"; }
        else qualifier = "mut"; // default if unspecified
        return "*" + qualifier + " " + parse_type_name();
    }
    // Function type: pulse(int, str) -> bool — the existing `pulse`
    // keyword as type constructor (no new keyword for closures).
    // The arrow may be omitted, meaning `-> void`. Recursion on
    // both sides gives nested forms for free:
    // pulse(pulse(int) -> int) -> pulse(int) -> int, and generic
    // arguments (Vec<pulse(int) -> int>) reach here through the
    // named-type branch below. Canonical flat-string form matches
    // xphage::fntype (include/xphage/fn_type.hpp).
    if (check(PULSE)) {
        advance();
        std::string tname = "pulse(";
        expect(LPAREN, "Expected '(' after 'pulse' in function type");
        if (!check(RPAREN)) {
            tname += parse_type_name();
            while (match(COMMA)) tname += ", " + parse_type_name();
        }
        expect(RPAREN, "Expected ')' after function type parameters");
        tname += ") -> ";
        tname += match(ARROW) ? parse_type_name() : "void";
        return tname;
    }
    // Builtin types
    if (check_any({TYPE_INT, TYPE_FLOAT, TYPE_BOOL, TYPE_STR,
                   TYPE_AUTO, VOID_KW})) {
        return advance().value;
    }
    // Named type (identifier) — supports Realm::Type qualified names
    if (check(IDENTIFIER)) {
        std::string name = advance().value;
        while (check(COLON_COLON)) {
            advance();
            name += "::";
            if (check(IDENTIFIER)) name += advance().value;
        }
        // Generic: Type<T>
        if (check(LT)) {
            advance();
            name += "<" + parse_type_name();
            while (match(COMMA)) name += ", " + parse_type_name();
            expect_generic_close("Expected '>'");
            name += ">";
        }
        return name;
    }
    return "auto";
}

// ── field decl: name [: type] [= default] ────────────────────
ASTNodePtr Parser::parse_field_decl() {
    uint32_t ln = peek().line;
    auto node = std::make_shared<ASTNode>(NodeKind::FieldDecl, "", ln);
    // An explicit `self` first parameter (e.g. `impl Numeric for User
    // { double_it(self) -> int { ... } }`) lexes as the dedicated
    // SELF token, never as IDENTIFIER — this branch was previously
    // entirely missing, so `self` was left unconsumed here and then
    // reported as "Unexpected token in parameter list: 'self'" by the
    // caller's recovery logic (which force-advances past it and
    // continues, so a single bad diagnostic was the only visible
    // symptom rather than an infinite loop or a total parse failure —
    // easy to miss unless something is specifically checking parser
    // stderr output, not just checking that an AST came out). Treated
    // as a bare `self` marker parameter (no explicit type — codegen's
    // implicit-self injection, see ir_lower.cpp's ImplDecl case and
    // the AST transpiler's equivalent, already know how to supply the
    // receiver type without one).
    if (check(SELF)) {
        advance();
        node->value = "self";
        return node;
    }
    if (check(IDENTIFIER)) node->value = advance().value;
    if (check(COLON)) { advance(); node->extra = parse_type_name(); }
    if (match(EQUAL)) node->children.push_back(parse_expr());
    return node;
}

// ── method signature in nexus: name(params) -> ret ───────────
ASTNodePtr Parser::parse_method_decl() {
    uint32_t ln = peek().line;
    // If it starts with 'pulse' keyword treat as full pulse
    if (check(PULSE)) return parse_pulse_decl(false);

    auto node = std::make_shared<ASTNode>(NodeKind::MethodDecl, "", ln);
    if (check(IDENTIFIER)) node->value = advance().value;
    if (check(LPAREN)) {
        advance();
        int pi = 0;
        while (!check(RPAREN) && !check(END_OF_FILE)) {
            size_t pos_before_param = pos_;
            auto param = parse_field_decl();
            if (param) {
                node->attrs["param_" + std::to_string(pi++)] = param->value;
                node->attrs["param_type_" + std::to_string(pi-1)] = param->extra;
                node->children.push_back(param);
            }
            match(COMMA);
            if (ensure_progress_or_recover(pos_before_param, "method parameter list")) break;
        }
        expect(RPAREN, "Expected ')'");
    }
    // Return type stored in extra2, matching PulseDecl's convention
    // (see parse_pulse_decl) — every downstream consumer of a method
    // node (emit_forge's in-struct declaration, emit_impl's
    // out-of-line definition, ir_lower.cpp's ImplDecl case) reads
    // extra2 for the return type, since these methods (from impl
    // blocks) are now real, codegen'd declarations, not just
    // parsed-and-discarded nexus interface signatures the way a
    // MethodDecl with no body originally only ever was.
    if (match(ARROW)) node->extra2 = parse_type_name();
    // Abstract method in nexus has no body
    if (check(L_BRACE)) node->children.push_back(parse_block());
    match(SEMICOLON);
    return node;
}

} // namespace xphage::parse
