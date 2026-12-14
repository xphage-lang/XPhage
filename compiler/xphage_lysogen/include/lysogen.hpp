#pragma once
// ============================================================
// Lysogen — XPhage's own native backend toolchain pieces:
// the XCU relocatable object format and the Lysogen linker.
//
// Lysogen (the backend formerly called xil-native) lowers XIL
// IR straight to machine code. It emits XCU objects — XPhage's
// own relocatable format (docs/xcu-format.md) — and the
// Lysogen linker links XCU objects together with ELF64
// relocatable objects/archives (the xprt runtime, C libraries
// built as .o/.a) into a dynamically linked ELF executable,
// without invoking cc/ld. Undefined symbols become dynamic
// symbols (PLT/GOT for calls, copy relocations for data);
// TLS (TPOFF32) is supported for the executable's own block.
//
// Scope today, stated plainly: the linker targets Linux
// x86_64 executables (ET_EXEC, glibc dynamic linking).
// AArch64 XCU objects are emitted by the backend; linking
// them still needs a cross toolchain until the AArch64
// linker target lands. ELF objects are inputs, never the
// backend's own output format any more (except --emit=obj
// compatibility, which still writes ELF).
// ============================================================
#include <cstdint>
#include <string>
#include <vector>

namespace xphage::lysogen {

// ── XCU format constants (docs/xcu-format.md) ────────────────
inline constexpr char kXcuMagic[4] = {'X', 'C', 'U', 0};
inline constexpr uint16_t kXcuVersion = 1;
enum XcuArch : uint16_t { XCU_X86_64 = 1, XCU_AARCH64 = 2 };
enum XcuSectionKind : uint8_t {
    XCU_TEXT = 1, XCU_RODATA = 2, XCU_DATA = 3,
    XCU_BSS = 4, XCU_TDATA = 5, XCU_TBSS = 6,
};
// Relocation types (architecture-neutral numbering).
enum XcuRelocType : uint32_t {
    XCU_R_PC32 = 1,      // S + A - P (32-bit)
    XCU_R_PLT32 = 2,     // L + A - P (PLT entry for undefined)
    XCU_R_ABS64 = 3,     // S + A (64-bit)
    XCU_R_ABS32 = 4,     // S + A (32-bit, zero-extended check)
    XCU_R_ABS32S = 5,    // S + A (32-bit signed check)
    XCU_R_TPOFF32 = 6,   // S + A - TLS block size (local-exec)
    XCU_R_CALL26 = 7,    // AArch64 BL
    XCU_R_ADR_PG_HI21 = 8,   // AArch64 ADRP
    XCU_R_ADD_LO12 = 9,      // AArch64 ADD imm12
    XCU_R_LDST64_LO12 = 10,  // AArch64 LDR/STR imm12 (8-byte)
    XCU_R_GOTPCREL = 11,     // GOT entry address, PC-relative
};

struct LinkSection {
    std::string name;
    uint8_t kind = XCU_RODATA;
    uint32_t align = 1;
    std::vector<uint8_t> data;  // empty for BSS/TBSS
    uint64_t bss_size = 0;      // for BSS/TBSS
    uint64_t size() const {
        return (kind == XCU_BSS || kind == XCU_TBSS) ? bss_size
                                                     : data.size();
    }
};
struct LinkSymbol {
    std::string name;
    int32_t section = -1;  // index into sections, -1 = undefined
    uint64_t value = 0;    // offset within section
    uint64_t size = 0;
    bool global = false;
    bool weak = false;
    bool is_object = false;
    bool is_tls = false;
    bool common = false;   // SHN_COMMON: value = alignment
};
struct LinkReloc {
    uint32_t section = 0;
    uint64_t offset = 0;
    uint32_t type = 0;     // XcuRelocType
    uint32_t symbol = 0;   // index into symbols
    int64_t addend = 0;
};
struct LinkObject {
    std::string origin;    // file path, for diagnostics
    uint16_t arch = XCU_X86_64;
    std::vector<LinkSection> sections;
    std::vector<LinkSymbol> symbols;
    std::vector<LinkReloc> relocs;
};

// XCU serialisation (writer used by the Lysogen backend,
// reader used by the linker and `xphage link`).
bool write_xcu(const std::string& path, const LinkObject& obj,
               std::string& err);
bool read_xcu(const std::vector<uint8_t>& bytes,
              const std::string& origin, LinkObject& obj,
              std::string& err);
bool is_xcu(const std::vector<uint8_t>& bytes);

// ELF64 relocatable (.o) reader — linker input only.
bool read_elf_reloc(const std::vector<uint8_t>& bytes,
                    const std::string& origin, LinkObject& obj,
                    std::string& err);

struct LinkOptions {
    std::string output_path;
    std::string entry = "main";       // program entry symbol
    std::vector<std::string> needed;  // DT_NEEDED sonames
    std::string interp = "/lib64/ld-linux-x86-64.so.2";
    // Directories searched for shared libraries to size copy
    // relocations (undefined data symbols).
    std::vector<std::string> lib_dirs = {
        "/lib/x86_64-linux-gnu", "/usr/lib/x86_64-linux-gnu",
        "/lib64", "/usr/lib64"};
    bool verbose = false;
};
struct LinkResult {
    bool success = false;
    std::string error;
    std::vector<std::string> pulled_members;  // archive members used
};

// Link XCU/ELF objects and ar archives (.a) into an ELF64
// x86_64 executable. Archive members are pulled only when they
// define a currently-undefined symbol (classic linker rule),
// rescanned until fixpoint.
LinkResult link_executable(const std::vector<std::string>& inputs,
                           const LinkOptions& opts);

} // namespace xphage::lysogen
