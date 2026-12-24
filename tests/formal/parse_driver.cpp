// Differential-test driver for the real parser: reads source on
// stdin, lexes and parses it, prints the AST preorder as
//   <depth>\t<kind>\t<value>
// plus a final "errors\t<count>" line, so
// tests/formal/check_parse_behaviour.py can compare the C++
// parser's behaviour against the Lean model's pinned corpus.
// Test tooling only; not part of the compiler.
#include "lexer.hpp"
#include "parser.hpp"

#include <iostream>
#include <sstream>
#include <string>

namespace {

const char* kind_of(NodeKind k) {
    switch (k) {
    case NodeKind::Program: return "Program";
    case NodeKind::Block: return "Block";
    case NodeKind::PulseDecl: return "PulseDecl";
    case NodeKind::AsyncPulseDecl: return "AsyncPulseDecl";
    case NodeKind::GlobalDecl: return "GlobalDecl";
    case NodeKind::AtomDecl: return "AtomDecl";
    case NodeKind::ShadowDecl: return "ShadowDecl";
    case NodeKind::ConstDecl: return "ConstDecl";
    case NodeKind::ForgeDecl: return "ForgeDecl";
    case NodeKind::NexusDecl: return "NexusDecl";
    case NodeKind::FluxDecl: return "FluxDecl";
    case NodeKind::ImplDecl: return "ImplDecl";
    case NodeKind::UseDecl: return "UseDecl";
    case NodeKind::RealmDecl: return "RealmDecl";
    case NodeKind::ExternDecl: return "ExternDecl";
    case NodeKind::EnumDecl: return "EnumDecl";
    case NodeKind::EnumVariant: return "EnumVariant";
    case NodeKind::TypeParamDecl: return "TypeParamDecl";
    case NodeKind::IfStmt: return "IfStmt";
    case NodeKind::ElifStmt: return "ElifStmt";
    case NodeKind::ElseStmt: return "ElseStmt";
    case NodeKind::WhileStmt: return "WhileStmt";
    case NodeKind::ForStmt: return "ForStmt";
    case NodeKind::ReturnStmt: return "ReturnStmt";
    case NodeKind::BreakStmt: return "BreakStmt";
    case NodeKind::ContinueStmt: return "ContinueStmt";
    case NodeKind::BeamStmt: return "BeamStmt";
    case NodeKind::LinkStmt: return "LinkStmt";
    case NodeKind::ProbeStmt: return "ProbeStmt";
    case NodeKind::ProbeArm: return "ProbeArm";
    case NodeKind::YieldStmt: return "YieldStmt";
    case NodeKind::ExprStmt: return "ExprStmt";
    case NodeKind::UnsafeBlock: return "UnsafeBlock";
    case NodeKind::CapsuleBlock: return "CapsuleBlock";
    case NodeKind::Identifier: return "Identifier";
    case NodeKind::PathExpr: return "PathExpr";
    case NodeKind::StringLit: return "StringLit";
    case NodeKind::FStringLit: return "FStringLit";
    case NodeKind::CharLit: return "CharLit";
    case NodeKind::IntLit: return "IntLit";
    case NodeKind::FloatLit: return "FloatLit";
    case NodeKind::BoolLit: return "BoolLit";
    case NodeKind::NullLit: return "NullLit";
    case NodeKind::BinaryOp: return "BinaryOp";
    case NodeKind::UnaryOp: return "UnaryOp";
    case NodeKind::AssignExpr: return "AssignExpr";
    case NodeKind::CallExpr: return "CallExpr";
    case NodeKind::IndexExpr: return "IndexExpr";
    case NodeKind::MemberExpr: return "MemberExpr";
    case NodeKind::PipelineExpr: return "PipelineExpr";
    case NodeKind::RangeExpr: return "RangeExpr";
    case NodeKind::LambdaExpr: return "LambdaExpr";
    case NodeKind::TupleExpr: return "TupleExpr";
    case NodeKind::CastExpr: return "CastExpr";
    case NodeKind::AwaitExpr: return "AwaitExpr";
    case NodeKind::PropagateExpr: return "PropagateExpr";
    case NodeKind::TypeAnnot: return "TypeAnnot";
    case NodeKind::OwnType: return "OwnType";
    case NodeKind::RefType: return "RefType";
    case NodeKind::MutRefType: return "MutRefType";
    case NodeKind::FieldDecl: return "FieldDecl";
    case NodeKind::MethodDecl: return "MethodDecl";
    default: return "Other";
    }
}

void dump(const ASTNodePtr& n, int depth) {
    if (!n) return;
    std::cout << depth << '\t' << kind_of(n->kind) << '\t'
              << n->value << '\n';
    for (const auto& c : n->children) dump(c, depth + 1);
}

}  // namespace

int main() {
    std::ostringstream ss;
    ss << std::cin.rdbuf();
    xphage::lexer::Lexer lexer(ss.str(), "<corpus>");
    xphage::parse::Parser parser(lexer.tokenize(), "<corpus>");
    Program prog = parser.parse();
    for (const auto& n : prog) dump(n, 0);
    std::cout << "errors\t" << parser.errors().size() << '\n';
    return 0;
}
