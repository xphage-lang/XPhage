#pragma once
// ============================================================
// xphage_codegen_xil_native — XIL native backend (v0.1.1)
// IR -> x86_64 ELF64 relocatable object, emitted directly:
// no LLVM, no C++ intermediate, no external assembler.
// The object is linked with xprt/libxprt.a + libc/libm by the
// system linker driver (cc), the same way Rust uses a linker.
//
// Supported subset (anything else is a HARD ERROR naming the
// construct — never a silent fallback to another backend):
//   int (i64 + sized i8..i64/u8..u64/isize/usize, wrapping),
//   float (f64 + f32), bool, char, str (XpStr* via xprt),
//   arithmetic/compare/logic/bitwise/shift, if/while/for-range/
//   probe-literal control flow, calls (user pulses, extern "C",
//   known signature-only libm/runtime helpers), globals with
//   constant initializers, beam, return/exit code from main.
// Aggregate values (Vec/Map/Set, forge + impl methods, enum
// probe, tuple) compile with value-copy semantics via the
// runtime descriptor clone (xprt_agg_clone). Unsupported
// today: flux/events/async constructs, beam of an aggregate,
// string literals containing an embedded NUL.
// ============================================================
#include "xphage/ir.hpp"
#include <string>
#include <vector>

namespace xphage::codegen_xil_native {

struct NativeConfig {
    bool verbose = false;
};

struct NativeResult {
    bool        success = false;
    std::string output_obj;
    std::string error;
};

// IR verifier. Checks, per function: every block ends with a
// terminator (br/brcond/ret/unreachable) and has no instruction
// after it, branch targets exist, every %-register operand is
// defined (parameter, global, or an instruction dest; phi dests
// count as definitions) before use in block order, dests are not
// empty for value-producing opcodes, and opcode values are known.
// Returns one diagnostic string per violation (empty = valid).
// NOTE: raw lowering output is not in this strict form (blocks
// fall through, void pulses may omit ret, unreachable instrs can
// follow a terminator inside a block — the goto-based C++ XIL
// emitter tolerates all three). compile_ir() therefore runs
// canonicalize_ir() first; verify_ir() itself stays strict so it
// can be used as a gate on canonical IR.
std::vector<std::string> verify_ir(const xphage::ir::IRModule& mod);

// Semantics-preserving canonicalization to strict form: truncate
// each block after its first terminator, append `br <next>` to a
// block with no terminator, append `ret` (0 for main / value
// pulses, void otherwise) at the end of the last block.
xphage::ir::IRModule canonicalize_ir(xphage::ir::IRModule mod);

// Canonicalize -> verify (hard error on any diagnostic) ->
// x86_64 codegen -> ELF64 relocatable object at output_obj.
// Only functions reachable from main are emitted, so an unused
// stdlib pulse using an unsupported construct does not block a
// program that never calls it; a reachable unsupported construct
// is a hard error naming it.
NativeResult compile_ir(const xphage::ir::IRModule& mod,
                        const std::string& output_obj,
                        const NativeConfig& cfg = {});

} // namespace xphage::codegen_xil_native
