#pragma once
// ============================================================
// Lysogen — XPhage's own native backend (formerly xil-native).
// IR -> XCU relocatable object (docs/xcu-format.md), emitted
// directly: no LLVM, no C++ intermediate, no external
// assembler; the Lysogen linker links it without cc/ld.
// ELF64 objects remain available via --emit=obj for interop.
// x86_64 is the
// full backend; AArch64 emission covers the scalar subset
// (int/float/bool/char/str, control flow, calls, globals,
// beam) and hard-errors by name on aggregates, closures and
// the rest — never a silent fallback. The object is linked
// with xprt/libxprt.a + libc/libm by the system (or cross)
// linker driver, the same way Rust uses a linker.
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

namespace xphage::codegen_lysogen {

enum class NativeTarget { X86_64, AArch64 };

enum class ObjectFormat { Xcu, Elf };
struct NativeConfig {
    bool verbose = false;
    NativeTarget target = NativeTarget::X86_64;
    ObjectFormat format = ObjectFormat::Xcu;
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
// codegen for cfg.target -> XCU (or ELF) relocatable object at
// output_obj. Emission is host-independent (cross-emitting an
// AArch64 object from an x86_64 host works); linking/running
// the result needs the target's toolchain/runtime.
// Only functions reachable from main are emitted, so an unused
// stdlib pulse using an unsupported construct does not block a
// program that never calls it; a reachable unsupported construct
// is a hard error naming it.
NativeResult compile_ir(const xphage::ir::IRModule& mod,
                        const std::string& output_obj,
                        const NativeConfig& cfg = {});

} // namespace xphage::codegen_lysogen
