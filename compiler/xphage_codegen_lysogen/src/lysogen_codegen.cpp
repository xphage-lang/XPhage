// Lysogen backend (formerly xil-native).
// IR -> machine code -> XCU relocatable object (ELF on request).
// Split into lysogen_detail.hpp (shared state), lysogen_x86*.cpp,
// lysogen_arm*.cpp (structural refactor 2026-12-22).
#include "lysogen_detail.hpp"

namespace xphage::codegen_lysogen {
using namespace detail;

// Public entry points declared in codegen_lysogen.hpp; the
// implementations live in detail (lysogen_detail.hpp).
IRModule canonicalize_ir(IRModule mod) { return detail::canonicalize_ir(std::move(mod)); }
std::vector<std::string> verify_ir(const IRModule& mod) { return detail::verify_ir(mod); }

NativeResult compile_ir(const IRModule& mod_in, const std::string& output_obj,
                        const NativeConfig& cfg) {
    NativeResult res;
    res.output_obj = output_obj;
    // Emission is host-independent byte generation for either
    // target; linking/running needs the target toolchain.
    IRModule mod = detail::optimize_ir(detail::canonicalize_ir(mod_in));
    Codegen cg(mod);
    cg.e.aarch64 = cfg.target == NativeTarget::AArch64;
    if (!cg.analyze()) { res.error = cg.err; return res; }
    // Verify the code that will actually be emitted: functions
    // reachable from main. Unreachable stdlib/generic
    // instantiations are dead-code eliminated, so a lowering
    // placeholder inside one must not block a program that never
    // calls it (verify_ir() itself remains strict over a whole
    // module for direct callers).
    {
        IRModule live;
        live.name = mod.name;
        live.globals = mod.globals;
        for (auto& fn : mod.functions)
            if (fn.blocks.empty() || cg.reachable.count(fn.name))
                live.functions.push_back(fn);
        auto verrs = detail::verify_ir(live);
        if (!verrs.empty()) {
            std::ostringstream ss;
            ss << "lysogen: IR verification failed (" << verrs.size() << " error(s)):";
            for (auto& v : verrs) ss << "\n  " << v;
            res.error = ss.str();
            return res;
        }
    }
    if (!cg.emit_globals()) { res.error = cg.err; return res; }
    // emit reachable defined functions (main last is fine; order irrelevant)
    for (auto& fn : mod.functions) {
        if (fn.blocks.empty()) continue;
        if (!cg.reachable.count(fn.name)) continue;
        if (cfg.target == NativeTarget::AArch64) {
            FnGenArm gen(cg, fn, cg.fns[fn.name]);
            if (!gen.emit()) { res.error = gen.err; return res; }
        } else {
            FnGen gen(cg, fn, cg.fns[fn.name]);
            if (!gen.emit()) { res.error = gen.err; return res; }
        }
        if (cfg.verbose) {
            // (kept quiet by default; interface reports the object path)
        }
    }
    std::string err;
    cg.e.resolve_fixups(err);
    if (!err.empty()) { res.error = "lysogen: " + err; return res; }
    bool aarch64 = cfg.target == NativeTarget::AArch64;
    bool wrote = cfg.format == ObjectFormat::Xcu
                     ? write_xcu_obj(output_obj, cg.e, err, aarch64)
                     : write_elf(output_obj, cg.e, err, aarch64 ? 183 : 62);
    if (!wrote) {
        res.error = "lysogen: " + err; return res;
    }
    res.success = true;
    return res;
}

} // namespace xphage::codegen_lysogen
