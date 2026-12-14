// Lysogen linker: XCU + ELF64 relocatable objects and ar
// archives -> dynamically linked ELF64 x86_64 executable.
// No cc/ld is invoked. See lysogen.hpp for scope and limits.
#include "lysogen.hpp"
#include <algorithm>
#include <cstring>
#include <fstream>
#include <functional>
#include <iostream>
#include <map>
#include <set>
#include <unordered_map>

namespace xphage::lysogen {
namespace {

bool read_file(const std::string& path, std::vector<uint8_t>& out) {
    std::ifstream f(path, std::ios::binary);
    if (!f) return false;
    out.assign(std::istreambuf_iterator<char>(f),
               std::istreambuf_iterator<char>());
    return true;
}
uint16_t rd16(const std::vector<uint8_t>& b, size_t o) {
    return o + 2 <= b.size() ? (uint16_t)(b[o] | (b[o + 1] << 8)) : 0;
}
uint32_t rd32(const std::vector<uint8_t>& b, size_t o) {
    uint32_t v = 0;
    for (int i = 0; i < 4 && o + i < b.size(); i++) v |= (uint32_t)b[o + i] << (8 * i);
    return v;
}
uint64_t rd64(const std::vector<uint8_t>& b, size_t o) {
    uint64_t v = 0;
    for (int i = 0; i < 8 && o + i < b.size(); i++) v |= (uint64_t)b[o + i] << (8 * i);
    return v;
}
uint64_t align_up(uint64_t v, uint64_t a) {
    return a <= 1 ? v : (v + a - 1) / a * a;
}

} // namespace

// ── ELF64 relocatable reader ─────────────────────────────────
bool read_elf_reloc(const std::vector<uint8_t>& b,
                    const std::string& origin, LinkObject& obj,
                    std::string& err) {
    if (b.size() < 64 || b[0] != 0x7f || b[1] != 'E' || b[2] != 'L' ||
        b[3] != 'F' || b[4] != 2 || b[5] != 1) {
        err = origin + ": not an ELF64 little-endian object";
        return false;
    }
    uint16_t type = rd16(b, 16), machine = rd16(b, 18);
    if (type != 1) { err = origin + ": ELF is not relocatable (ET_REL)"; return false; }
    obj.origin = origin;
    obj.arch = machine == 183 ? XCU_AARCH64 : XCU_X86_64;
    uint64_t shoff = rd64(b, 40);
    uint16_t shentsize = rd16(b, 58), shnum = rd16(b, 60);
    uint16_t shstrndx = rd16(b, 62);
    struct Shdr { uint32_t name, type; uint64_t flags, off, size;
                  uint32_t link, info; uint64_t align, entsize; };
    std::vector<Shdr> sh;
    for (int i = 0; i < shnum; i++) {
        size_t o = (size_t)shoff + (size_t)i * shentsize;
        sh.push_back({rd32(b, o), rd32(b, o + 4), rd64(b, o + 8),
                      rd64(b, o + 24), rd64(b, o + 32), rd32(b, o + 40),
                      rd32(b, o + 44), rd64(b, o + 48), rd64(b, o + 56)});
    }
    auto str_at = [&](uint64_t tab_off, uint64_t tab_size, uint32_t off) {
        if (off >= tab_size || tab_off + off >= b.size()) return std::string();
        return std::string((const char*)b.data() + tab_off + off);
    };
    std::vector<std::string> sec_names(sh.size());
    if (shstrndx < sh.size())
        for (size_t i = 0; i < sh.size(); i++)
            sec_names[i] = str_at(sh[shstrndx].off, sh[shstrndx].size, sh[i].name);

    // Map ELF section index -> our section index (-1 = dropped).
    std::vector<int> sec_map(sh.size(), -1);
    for (size_t i = 0; i < sh.size(); i++) {
        auto& s = sh[i];
        if (!(s.flags & 0x2)) continue;  // not SHF_ALLOC: drop
        LinkSection ls;
        ls.name = sec_names[i];
        ls.align = (uint32_t)std::max<uint64_t>(s.align, 1);
        bool tls = s.flags & 0x400;
        bool write = s.flags & 0x1;
        bool exec = s.flags & 0x4;
        if (s.type == 8) {  // NOBITS
            ls.kind = tls ? XCU_TBSS : XCU_BSS;
            ls.bss_size = s.size;
        } else if (s.type == 1) {  // PROGBITS
            ls.kind = tls ? XCU_TDATA
                          : exec ? XCU_TEXT : write ? XCU_DATA : XCU_RODATA;
            if (s.off + s.size > b.size()) {
                err = origin + ": section " + ls.name + " out of bounds";
                return false;
            }
            ls.data.assign(b.begin() + s.off, b.begin() + s.off + s.size);
        } else if (s.type == 14 || s.type == 15) {
            // INIT_ARRAY / FINI_ARRAY: keep as data; the linker
            // emits __init_array_start/end around them and the
            // synthesized init function walks them.
            ls.kind = XCU_DATA;
            ls.data.assign(b.begin() + s.off, b.begin() + s.off + s.size);
            ls.name = s.type == 14 ? ".init_array" : ".fini_array";
        } else {
            continue;
        }
        sec_map[i] = (int)obj.sections.size();
        obj.sections.push_back(std::move(ls));
    }

    // Symbols.
    std::vector<int> sym_map;  // ELF sym index -> our index
    for (size_t i = 0; i < sh.size(); i++) {
        if (sh[i].type != 2) continue;  // SHT_SYMTAB
        auto& strsh = sh[sh[i].link];
        size_t count = sh[i].entsize ? (size_t)(sh[i].size / sh[i].entsize) : 0;
        sym_map.assign(count, -1);
        for (size_t k = 0; k < count; k++) {
            size_t o = (size_t)sh[i].off + k * 24;
            uint32_t name_off = rd32(b, o);
            uint8_t info = b[o + 4];
            uint16_t shndx = rd16(b, o + 6);
            LinkSymbol sym;
            sym.name = str_at(strsh.off, strsh.size, name_off);
            sym.value = rd64(b, o + 8);
            sym.size = rd64(b, o + 16);
            sym.global = (info >> 4) == 1;
            sym.weak = (info >> 4) == 2;
            sym.is_object = (info & 0xf) == 1;
            sym.is_tls = (info & 0xf) == 6;
            if (shndx == 0) {
                sym.section = -1;
            } else if (shndx == 0xfff2) {  // SHN_COMMON
                sym.section = -1;
                sym.common = true;
                // value holds alignment for commons.
            } else if (shndx < sec_map.size() && sec_map[shndx] >= 0) {
                sym.section = sec_map[shndx];
            } else if ((info & 0xf) == 3 && shndx < sec_map.size()) {
                // Section symbol for a dropped section: keep as
                // undefined-local placeholder; relocs to it are
                // dropped below with their section.
                sym.section = -2;
                sym.name = sec_names[shndx];
            } else {
                sym.section = -2;
            }
            if ((info & 0xf) == 3 && shndx < sec_map.size() &&
                sec_map[shndx] >= 0) {
                sym.name = sec_names[shndx];
                sym.value = 0;
            }
            sym_map[k] = (int)obj.symbols.size();
            obj.symbols.push_back(std::move(sym));
        }
        break;
    }

    // Relocations (.rela.* only; .rel is not used on x86_64/aarch64).
    for (size_t i = 0; i < sh.size(); i++) {
        if (sh[i].type != 4) continue;  // SHT_RELA
        uint32_t target = sh[i].info;
        if (target >= sec_map.size() || sec_map[target] < 0) continue;
        size_t count = sh[i].entsize ? (size_t)(sh[i].size / sh[i].entsize) : 0;
        for (size_t k = 0; k < count; k++) {
            size_t o = (size_t)sh[i].off + k * 24;
            uint64_t off = rd64(b, o);
            uint64_t info = rd64(b, o + 8);
            int64_t addend = (int64_t)rd64(b, o + 16);
            uint32_t sym_idx = (uint32_t)(info >> 32);
            uint32_t rtype = (uint32_t)info;
            if (sym_idx >= sym_map.size() || sym_map[sym_idx] < 0) continue;
            uint32_t mapped = 0;
            if (obj.arch == XCU_X86_64) {
                switch (rtype) {
                    case 1: mapped = XCU_R_ABS64; break;
                    case 2: mapped = XCU_R_PC32; break;
                    case 4: mapped = XCU_R_PLT32; break;
                    case 9: case 41: mapped = XCU_R_GOTPCREL; break;
                    case 10: mapped = XCU_R_ABS32; break;
                    case 11: mapped = XCU_R_ABS32S; break;
                    case 23: mapped = XCU_R_TPOFF32; break;
                    case 24: mapped = XCU_R_PC32; break;  // PC64 low half use
                    default:
                        err = origin + ": unsupported x86_64 relocation type " +
                              std::to_string(rtype) + " in " + sec_names[target];
                        return false;
                }
            } else {
                switch (rtype) {
                    case 275: mapped = XCU_R_ADR_PG_HI21; break;
                    case 277: mapped = XCU_R_ADD_LO12; break;
                    case 283: mapped = XCU_R_CALL26; break;
                    case 286: mapped = XCU_R_LDST64_LO12; break;
                    case 257: mapped = XCU_R_ABS64; break;
                    default:
                        err = origin + ": unsupported AArch64 relocation type " +
                              std::to_string(rtype);
                        return false;
                }
            }
            obj.relocs.push_back({(uint32_t)sec_map[target], off, mapped,
                                  (uint32_t)sym_map[sym_idx], addend});
        }
    }
    return true;
}

namespace {

// ── ar archive ───────────────────────────────────────────────
struct ArchiveMember {
    std::string name;
    std::vector<uint8_t> bytes;
    std::set<std::string> defines;
};
bool parse_archive(const std::vector<uint8_t>& b, const std::string& origin,
                   std::vector<ArchiveMember>& members, std::string& err) {
    if (b.size() < 8 || std::memcmp(b.data(), "!<arch>\n", 8) != 0) {
        err = origin + ": not an ar archive";
        return false;
    }
    std::string long_names;
    size_t pos = 8;
    while (pos + 60 <= b.size()) {
        std::string name((const char*)b.data() + pos, 16);
        std::string size_str((const char*)b.data() + pos + 48, 10);
        size_t size = 0;
        try { size = std::stoul(size_str); } catch (...) { break; }
        size_t data_off = pos + 60;
        if (data_off + size > b.size()) break;
        std::string trimmed = name;
        while (!trimmed.empty() && trimmed.back() == ' ') trimmed.pop_back();
        if (trimmed == "//") {
            long_names.assign((const char*)b.data() + data_off, size);
        } else if (trimmed != "/" && trimmed != "/SYM64/") {
            ArchiveMember m;
            if (trimmed.size() > 1 && trimmed[0] == '/' &&
                std::isdigit((unsigned char)trimmed[1])) {
                size_t noff = std::stoul(trimmed.substr(1));
                if (noff < long_names.size()) {
                    size_t end = long_names.find('\n', noff);
                    m.name = long_names.substr(noff, end - noff);
                    if (!m.name.empty() && m.name.back() == '/') m.name.pop_back();
                }
            } else {
                m.name = trimmed;
                if (!m.name.empty() && m.name.back() == '/') m.name.pop_back();
            }
            m.bytes.assign(b.begin() + data_off, b.begin() + data_off + size);
            // Index defined globals for pull decisions.
            LinkObject probe;
            std::string perr;
            bool ok = is_xcu(m.bytes)
                          ? read_xcu(m.bytes, m.name, probe, perr)
                          : read_elf_reloc(m.bytes, m.name, probe, perr);
            if (ok)
                for (auto& s : probe.symbols)
                    if ((s.global || s.weak) && s.section >= 0)
                        m.defines.insert(s.name);
            members.push_back(std::move(m));
        }
        pos = data_off + size + (size & 1);
    }
    return true;
}

// Size of a dynamic symbol in a shared library (for copy relocs).
uint64_t dyn_symbol_size(const std::string& soname,
                         const std::vector<std::string>& dirs,
                         const std::string& sym_name) {
    for (auto& dir : dirs) {
        std::vector<uint8_t> b;
        if (!read_file(dir + "/" + soname, b)) continue;
        if (b.size() < 64 || b[0] != 0x7f) continue;
        uint64_t phoff = rd64(b, 32);
        uint16_t phentsize = rd16(b, 54), phnum = rd16(b, 56);
        uint64_t dyn_off = 0, dyn_size = 0;
        struct Seg { uint64_t off, vaddr, filesz; };
        std::vector<Seg> loads;
        for (int i = 0; i < phnum; i++) {
            size_t o = (size_t)phoff + (size_t)i * phentsize;
            uint32_t ptype = rd32(b, o);
            if (ptype == 1) loads.push_back({rd64(b, o + 8), rd64(b, o + 16), rd64(b, o + 32)});
            if (ptype == 2) { dyn_off = rd64(b, o + 8); dyn_size = rd64(b, o + 32); }
        }
        auto v2o = [&](uint64_t v) -> uint64_t {
            for (auto& s : loads)
                if (v >= s.vaddr && v < s.vaddr + s.filesz)
                    return s.off + (v - s.vaddr);
            return v;
        };
        uint64_t symtab = 0, strtab = 0, hash = 0, gnu_hash = 0;
        for (uint64_t o = dyn_off; o + 16 <= dyn_off + dyn_size; o += 16) {
            int64_t tag = (int64_t)rd64(b, (size_t)o);
            uint64_t val = rd64(b, (size_t)o + 8);
            if (tag == 0) break;
            if (tag == 6) symtab = v2o(val);
            if (tag == 5) strtab = v2o(val);
            if (tag == 4) hash = v2o(val);
            if (tag == 0x6ffffef5) gnu_hash = v2o(val);
        }
        if (!symtab || !strtab) continue;
        uint64_t nsyms = 0;
        if (hash) nsyms = rd32(b, (size_t)hash + 4);
        else if (gnu_hash) {
            // Walk buckets/chains to find the max symbol index.
            uint32_t nbuckets = rd32(b, (size_t)gnu_hash);
            uint32_t symoffset = rd32(b, (size_t)gnu_hash + 4);
            uint32_t bloom_size = rd32(b, (size_t)gnu_hash + 8);
            uint64_t buckets = gnu_hash + 16 + (uint64_t)bloom_size * 8;
            uint32_t max_idx = 0;
            for (uint32_t i = 0; i < nbuckets; i++)
                max_idx = std::max(max_idx, rd32(b, (size_t)buckets + i * 4));
            if (max_idx < symoffset) continue;
            uint64_t chain = buckets + (uint64_t)nbuckets * 4;
            uint64_t idx = max_idx;
            while (true) {
                uint32_t h = rd32(b, (size_t)chain + (idx - symoffset) * 4);
                idx++;
                if (h & 1) break;
                if (idx > max_idx + 100000) break;
            }
            nsyms = idx;
        }
        for (uint64_t i = 0; i < nsyms; i++) {
            size_t o = (size_t)symtab + (size_t)i * 24;
            uint32_t name_off = rd32(b, o);
            if (strtab + name_off >= b.size()) continue;
            std::string name((const char*)b.data() + strtab + name_off);
            if (name == sym_name) return rd64(b, o + 16);
        }
    }
    return 0;
}

} // namespace

namespace {

// ── executable layout + emission ─────────────────────────────
struct PlacedSection {
    int obj = -1;          // input object index, -1 = synthesized
    int sec = -1;          // section index in object
    uint8_t kind = XCU_RODATA;
    uint64_t addr = 0;
    uint64_t size = 0;
    uint32_t align = 1;
    std::string name;
};
struct GlobalDef {
    int obj = -1;
    int sym = -1;          // symbol index in object (defined)
    bool weak = false;
    bool common = false;
    uint64_t common_size = 0;
    uint64_t common_align = 1;
    uint64_t addr = 0;     // resolved address (commons/copy)
    bool is_copy = false;
    uint64_t copy_size = 0;
};

uint32_t sysv_hash(const std::string& name) {
    uint32_t h = 0;
    for (unsigned char c : name) {
        h = (h << 4) + c;
        uint32_t g = h & 0xf0000000;
        if (g) h ^= g >> 24;
        h &= ~g;
    }
    return h;
}

} // namespace

LinkResult link_executable(const std::vector<std::string>& inputs,
                           const LinkOptions& opts) {
    LinkResult result;
    auto fail = [&](const std::string& msg) {
        result.success = false; result.error = msg; return result;
    };
    std::vector<LinkObject> objects;
    struct PendingArchive { std::string origin; std::vector<ArchiveMember> members; };
    std::vector<PendingArchive> archives;

    for (auto& path : inputs) {
        std::vector<uint8_t> bytes;
        if (!read_file(path, bytes)) return fail("lysogen link: cannot read " + path);
        std::string err;
        if (is_xcu(bytes)) {
            LinkObject o;
            if (!read_xcu(bytes, path, o, err)) return fail("lysogen link: " + err);
            objects.push_back(std::move(o));
        } else if (bytes.size() >= 8 && std::memcmp(bytes.data(), "!<arch>\n", 8) == 0) {
            PendingArchive pa; pa.origin = path;
            if (!parse_archive(bytes, path, pa.members, err))
                return fail("lysogen link: " + err);
            archives.push_back(std::move(pa));
        } else {
            LinkObject o;
            if (!read_elf_reloc(bytes, path, o, err)) return fail("lysogen link: " + err);
            objects.push_back(std::move(o));
        }
    }
    if (objects.empty()) return fail("lysogen link: no input objects");
    for (auto& o : objects)
        if (o.arch != XCU_X86_64)
            return fail("lysogen link: " + o.origin +
                        " is not x86_64; the Lysogen linker currently "
                        "targets Linux x86_64 executables (AArch64 XCU "
                        "objects need a cross toolchain for now)");

    // Symbol resolution with archive pulling to fixpoint.
    std::unordered_map<std::string, GlobalDef> globals;
    auto scan_object = [&](int oi, std::string& err) -> bool {
        auto& o = objects[oi];
        for (size_t si = 0; si < o.symbols.size(); si++) {
            auto& s = o.symbols[si];
            if (!s.global && !s.weak) continue;
            if (s.section < 0 && !s.common) continue;
            auto it = globals.find(s.name);
            if (s.common) {
                if (it == globals.end()) {
                    GlobalDef g; g.common = true;
                    g.common_size = s.size;
                    g.common_align = std::max<uint64_t>(s.value, 1);
                    globals[s.name] = g;
                } else if (it->second.common) {
                    it->second.common_size =
                        std::max(it->second.common_size, s.size);
                    it->second.common_align =
                        std::max(it->second.common_align,
                                 std::max<uint64_t>(s.value, 1));
                }
                continue;
            }
            if (it == globals.end() || it->second.common) {
                GlobalDef g; g.obj = oi; g.sym = (int)si; g.weak = s.weak;
                globals[s.name] = g;
            } else if (!it->second.weak && !s.weak) {
                err = "lysogen link: duplicate symbol '" + s.name + "' in " +
                      objects[it->second.obj].origin + " and " + o.origin;
                return false;
            } else if (it->second.weak && !s.weak) {
                GlobalDef g; g.obj = oi; g.sym = (int)si;
                globals[s.name] = g;
            }
        }
        return true;
    };
    for (size_t i = 0; i < objects.size(); i++) {
        std::string err;
        if (!scan_object((int)i, err)) return fail(err);
    }
    auto undefined_names = [&]() {
        std::set<std::string> undef;
        for (auto& o : objects)
            for (auto& r : o.relocs) {
                auto& s = o.symbols[r.symbol];
                if (s.section < 0 && !s.common && !globals.count(s.name) &&
                    !s.name.empty())
                    undef.insert(s.name);
            }
        if (!globals.count(opts.entry)) undef.insert(opts.entry);
        return undef;
    };
    bool pulled = true;
    while (pulled) {
        pulled = false;
        auto undef = undefined_names();
        for (auto& pa : archives) {
            for (auto& m : pa.members) {
                bool wanted = false;
                for (auto& d : m.defines) if (undef.count(d)) wanted = true;
                if (!wanted) continue;
                LinkObject o;
                std::string err;
                bool ok = is_xcu(m.bytes)
                              ? read_xcu(m.bytes, pa.origin + "(" + m.name + ")", o, err)
                              : read_elf_reloc(m.bytes, pa.origin + "(" + m.name + ")", o, err);
                if (!ok) return fail("lysogen link: " + err);
                objects.push_back(std::move(o));
                if (!scan_object((int)objects.size() - 1, err)) return fail(err);
                result.pulled_members.push_back(pa.origin + "(" + m.name + ")");
                m.defines.clear();
                pulled = true;
                undef = undefined_names();
            }
        }
    }
    if (!globals.count(opts.entry))
        return fail("lysogen link: entry symbol '" + opts.entry + "' not defined");

    // Classify undefined symbols: PLT (calls), copy (data), GOT.
    struct UndefInfo {
        bool via_plt = false, via_pc32 = false, via_got = false;
        bool is_object = false;
    };
    std::map<std::string, UndefInfo> undefs;
    for (auto& o : objects)
        for (auto& r : o.relocs) {
            auto& s = o.symbols[r.symbol];
            if (s.section >= 0 || s.common || globals.count(s.name) ||
                s.name.empty())
                continue;
            auto& u = undefs[s.name];
            if (r.type == XCU_R_PLT32) u.via_plt = true;
            if (r.type == XCU_R_PC32) u.via_pc32 = true;
            if (r.type == XCU_R_GOTPCREL) u.via_got = true;
            if (s.is_object) u.is_object = true;
        }
    // __libc_start_main is always needed by _start.
    undefs["__libc_start_main"].via_plt = true;

    std::vector<std::string> needed = opts.needed;
    if (needed.empty()) needed = {"libc.so.6", "libm.so.6"};
    std::vector<std::string> plt_syms, copy_syms, got_syms;
    for (auto& [name, u] : undefs) {
        bool want_copy = false;
        uint64_t copy_size = 0;
        if (u.via_pc32 && !u.via_plt) {
            for (auto& soname : needed) {
                copy_size = dyn_symbol_size(soname, opts.lib_dirs, name);
                if (copy_size) break;
            }
            if (copy_size && (u.is_object || true)) want_copy = true;
            // A PC32 reference to a function (lea fn) also lands
            // here; copy-relocating a function is wrong, so only
            // copy when the input marked it OBJECT or the name is
            // a known libc data object pattern. XCU externs carry
            // no type: codegen emits PLT32 for calls and PC32 for
            // data, so PC32-only + found-in-libc means data.
            if (!u.is_object && copy_size == 0) want_copy = false;
        }
        if (want_copy) {
            copy_syms.push_back(name);
            GlobalDef g; g.is_copy = true; g.copy_size = copy_size;
            globals[name] = g;
        } else {
            plt_syms.push_back(name);
        }
        if (u.via_got) got_syms.push_back(name);
    }
    // GOT slots also for PLT symbols (jump slots live in .got).
    std::map<std::string, int> plt_index, got_index;
    for (size_t i = 0; i < plt_syms.size(); i++) plt_index[plt_syms[i]] = (int)i;
    std::vector<std::string> all_got = plt_syms;
    for (auto& g : got_syms)
        if (!plt_index.count(g)) all_got.push_back(g);
    for (size_t i = 0; i < all_got.size(); i++) got_index[all_got[i]] = (int)i;

    // ── Layout ───────────────────────────────────────────────
    const uint64_t BASE = 0x400000;
    // Collect input sections by kind, preserving object order.
    std::vector<PlacedSection> placed;
    std::vector<std::vector<int>> sec_placed(objects.size());
    for (size_t oi = 0; oi < objects.size(); oi++)
        sec_placed[oi].assign(objects[oi].sections.size(), -1);
    auto collect = [&](uint8_t kind) {
        for (size_t oi = 0; oi < objects.size(); oi++)
            for (size_t si = 0; si < objects[oi].sections.size(); si++) {
                auto& s = objects[oi].sections[si];
                if (s.kind != kind || s.size() == 0) continue;
                PlacedSection p;
                p.obj = (int)oi; p.sec = (int)si; p.kind = kind;
                p.size = s.size(); p.align = std::max(s.align, 1u);
                p.name = s.name;
                sec_placed[oi][si] = (int)placed.size();
                placed.push_back(p);
            }
    };
    // init/fini arrays first within data so bounds are contiguous:
    // collect them as their own groups by name.
    auto collect_named = [&](const std::string& name) {
        for (size_t oi = 0; oi < objects.size(); oi++)
            for (size_t si = 0; si < objects[oi].sections.size(); si++) {
                auto& s = objects[oi].sections[si];
                if (s.name != name || s.size() == 0) continue;
                if (sec_placed[oi][si] >= 0) continue;
                PlacedSection p;
                p.obj = (int)oi; p.sec = (int)si; p.kind = s.kind;
                p.size = s.size(); p.align = std::max(s.align, 8u);
                p.name = s.name;
                sec_placed[oi][si] = (int)placed.size();
                placed.push_back(p);
            }
    };

    // Synthesized _start + init/fini walkers (bytes patched later).
    // _start (offsets recorded for fixups):
    //  0: 31 ED                xor ebp,ebp
    //  2: 5E                   pop rsi
    //  3: 48 89 E2             mov rdx,rsp
    //  6: 48 83 E4 F0          and rsp,-16
    // 10: 50                   push rax
    // 11: 54                   push rsp
    // 12: 4C 8D 05 <fini>      lea r8,[rip+fini]
    // 19: 48 8D 0D <init>      lea rcx,[rip+init]
    // 26: 48 8D 3D <main>      lea rdi,[rip+main]
    // 33: E8 <plt>             call __libc_start_main@plt
    // 38: F4                   hlt
    // init walker at 39, fini walker after it (same shape).
    auto walker = [](std::vector<uint8_t>& code) {
        // push rbx; lea rbx,[rip+start]; lea rax,[rip+end];
        // loop: cmp rbx,rax; jae done; call [rbx]; add rbx,8; jmp loop
        // done: pop rbx; ret
        size_t base = code.size();
        code.insert(code.end(), {0x53,                       // push rbx
                                 0x48, 0x8D, 0x1D, 0, 0, 0, 0,  // lea rbx
                                 0x48, 0x8D, 0x05, 0, 0, 0, 0,  // lea rax
                                 0x48, 0x39, 0xC3,              // cmp rbx,rax
                                 0x73, 0x07,                    // jae +7
                                 0xFF, 0x13,                    // call [rbx]
                                 0x48, 0x83, 0xC3, 0x08,        // add rbx,8
                                 0xEB, 0xF2,                    // jmp loop
                                 0x5B, 0xC3});                  // pop rbx; ret
        return base;
    };
    std::vector<uint8_t> start_code = {
        0x49, 0x89, 0xD1,  // mov r9, rdx (rtld_fini from dynamic linker)
        0x31, 0xED, 0x5E, 0x48, 0x89, 0xE2, 0x48, 0x83, 0xE4, 0xF0,
        0x50, 0x54,
        0x4C, 0x8D, 0x05, 0, 0, 0, 0,
        0x48, 0x8D, 0x0D, 0, 0, 0, 0,
        0x48, 0x8D, 0x3D, 0, 0, 0, 0,
        0xE8, 0, 0, 0, 0,
        0xF4};
    size_t init_off = walker(start_code);
    size_t fini_off = walker(start_code);

    // Dynamic symbol table contents.
    std::vector<std::string> dynsym_names = {""};
    for (auto& n : plt_syms) dynsym_names.push_back(n);
    for (auto& n : copy_syms) dynsym_names.push_back(n);
    for (auto& n : got_syms)
        if (!plt_index.count(n) &&
            std::find(copy_syms.begin(), copy_syms.end(), n) == copy_syms.end())
            dynsym_names.push_back(n);
    std::map<std::string, int> dynsym_index;
    for (size_t i = 0; i < dynsym_names.size(); i++)
        dynsym_index[dynsym_names[i]] = (int)i;
    std::string dynstr(1, '\0');
    std::map<std::string, uint32_t> dynstr_off;
    auto intern_dyn = [&](const std::string& s) {
        if (!dynstr_off.count(s)) {
            dynstr_off[s] = (uint32_t)dynstr.size();
            dynstr += s; dynstr += '\0';
        }
        return dynstr_off[s];
    };
    for (auto& n : dynsym_names) if (!n.empty()) intern_dyn(n);
    for (auto& n : needed) intern_dyn(n);

    // Sizes of synthesized RX pieces.
    uint64_t interp_size = opts.interp.size() + 1;
    uint64_t hash_size = (2 + 251 + dynsym_names.size()) * 4;
    uint64_t dynsym_size = dynsym_names.size() * 24;
    uint64_t plt_size = 16 * (1 + plt_syms.size());
    uint64_t rela_count = plt_syms.size() + copy_syms.size() +
                          (all_got.size() - plt_syms.size());
    uint64_t rela_size = rela_count * 24;

    collect(XCU_TEXT);
    size_t text_begin = 0, text_end = placed.size();
    collect(XCU_RODATA);
    size_t rodata_end = placed.size();
    collect_named(".init_array");
    size_t init_end = placed.size();
    collect_named(".fini_array");
    size_t fini_end = placed.size();
    collect(XCU_DATA);
    size_t data_end = placed.size();
    collect(XCU_TDATA);
    size_t tdata_end = placed.size();
    collect(XCU_TBSS);
    size_t tbss_end = placed.size();
    collect(XCU_BSS);
    size_t bss_end = placed.size();

    // Assign addresses. RX segment at BASE; RW on next page after RX.
    uint64_t phnum = 6;  // PHDR, INTERP, LOAD RX, LOAD RW, DYNAMIC, TLS
    uint64_t cur = BASE + 64 + phnum * 56;
    auto place = [&](uint64_t& cursor, uint64_t size, uint64_t align) {
        cursor = align_up(cursor, align);
        uint64_t at = cursor;
        cursor += size;
        return at;
    };
    uint64_t interp_addr = place(cur, interp_size, 1);
    uint64_t hash_addr = place(cur, hash_size, 8);
    uint64_t dynsym_addr = place(cur, dynsym_size, 8);
    uint64_t dynstr_addr = place(cur, dynstr.size(), 1);
    uint64_t rela_addr = place(cur, rela_size, 8);
    uint64_t plt_addr = place(cur, plt_size, 16);
    uint64_t start_addr = place(cur, start_code.size(), 16);
    for (size_t i = text_begin; i < text_end; i++)
        placed[i].addr = place(cur, placed[i].size, placed[i].align);
    for (size_t i = text_end; i < rodata_end; i++)
        placed[i].addr = place(cur, placed[i].size, placed[i].align);
    uint64_t rx_end = cur;
    uint64_t rw_base = align_up(rx_end, 0x1000);
    cur = rw_base;
    uint64_t got_size = 8 * (3 + all_got.size());
    uint64_t got_addr = place(cur, got_size, 8);
    uint64_t dynamic_size = 16 * (needed.size() + 16);
    uint64_t dynamic_addr = place(cur, dynamic_size, 8);
    uint64_t init_array_addr = align_up(cur, 8), init_array_end = init_array_addr;
    for (size_t i = rodata_end; i < init_end; i++) {
        placed[i].addr = place(cur, placed[i].size, placed[i].align);
        init_array_end = placed[i].addr + placed[i].size;
    }
    uint64_t fini_array_addr = align_up(cur, 8), fini_array_end = fini_array_addr;
    for (size_t i = init_end; i < fini_end; i++) {
        placed[i].addr = place(cur, placed[i].size, placed[i].align);
        fini_array_end = placed[i].addr + placed[i].size;
    }
    for (size_t i = fini_end; i < data_end; i++)
        placed[i].addr = place(cur, placed[i].size, placed[i].align);
    // TLS: tdata (file) then tbss (mem only), contiguous.
    uint64_t tls_align = 1;
    for (size_t i = data_end; i < tbss_end; i++)
        tls_align = std::max<uint64_t>(tls_align, placed[i].align);
    cur = align_up(cur, tls_align);
    uint64_t tls_addr = cur;
    for (size_t i = data_end; i < tdata_end; i++)
        placed[i].addr = place(cur, placed[i].size, placed[i].align);
    uint64_t tls_filesz = cur - tls_addr;
    for (size_t i = tdata_end; i < tbss_end; i++)
        placed[i].addr = place(cur, placed[i].size, placed[i].align);
    uint64_t tls_memsz = cur - tls_addr;
    uint64_t rw_filesz = cur - rw_base;
    for (size_t i = tbss_end; i < bss_end; i++)
        placed[i].addr = place(cur, placed[i].size, placed[i].align);
    // Commons + copy space in bss.
    for (auto& [name, g] : globals) {
        if (g.common) {
            cur = align_up(cur, g.common_align);
            g.addr = cur;
            cur += g.common_size;
        }
    }
    for (auto& name : copy_syms) {
        auto& g = globals[name];
        cur = align_up(cur, 8);
        g.addr = cur;
        cur += g.copy_size;
    }
    uint64_t rw_memsz = cur - rw_base;

    auto section_addr = [&](int oi, int si) -> uint64_t {
        int p = sec_placed[oi][si];
        return p >= 0 ? placed[p].addr : 0;
    };
    std::function<bool(const std::string&, uint64_t&)> symbol_addr =
        [&](const std::string& name, uint64_t& out) -> bool {
        auto it = globals.find(name);
        if (it == globals.end()) return false;
        auto& g = it->second;
        if (g.common || g.is_copy) { out = g.addr; return true; }
        auto& s = objects[g.obj].symbols[g.sym];
        out = section_addr(g.obj, s.section) + s.value;
        return true;
    };
    uint64_t entry_addr = 0;
    symbol_addr(opts.entry, entry_addr);

    // ── Build output image ───────────────────────────────────
    uint64_t file_size = (rw_base - BASE) + rw_filesz;
    std::vector<uint8_t> img((size_t)file_size, 0);
    auto at = [&](uint64_t addr) -> size_t { return (size_t)(addr - BASE); };
    auto put_bytes = [&](uint64_t addr, const void* p, size_t n) {
        if (n) std::memcpy(img.data() + at(addr), p, n);
    };
    auto put_u16 = [&](uint64_t addr, uint16_t v) {
        img[at(addr)] = v & 0xff; img[at(addr) + 1] = (v >> 8) & 0xff;
    };
    auto put_u32 = [&](uint64_t addr, uint32_t v) {
        for (int i = 0; i < 4; i++) img[at(addr) + i] = (v >> (8 * i)) & 0xff;
    };
    auto put_u64 = [&](uint64_t addr, uint64_t v) {
        for (int i = 0; i < 8; i++) img[at(addr) + i] = (v >> (8 * i)) & 0xff;
    };
    auto put_i32 = [&](uint64_t addr, int32_t v) { put_u32(addr, (uint32_t)v); };

    // Section contents.
    for (auto& p : placed) {
        if (p.kind == XCU_BSS || p.kind == XCU_TBSS) continue;
        auto& data = objects[p.obj].sections[p.sec].data;
        put_bytes(p.addr, data.data(), data.size());
    }
    // _start fixups.
    auto rel32 = [&](uint64_t field_addr, uint64_t target) {
        put_i32(field_addr, (int32_t)((int64_t)target -
                                      (int64_t)(field_addr + 4)));
    };
    put_bytes(start_addr, start_code.data(), start_code.size());
    rel32(start_addr + 18, start_addr + fini_off);
    rel32(start_addr + 25, start_addr + init_off);
    rel32(start_addr + 32, entry_addr);
    auto plt_entry = [&](const std::string& name) -> uint64_t {
        return plt_addr + 16 * (1 + plt_index[name]);
    };
    rel32(start_addr + 37, plt_entry("__libc_start_main"));
    rel32(start_addr + init_off + 4, init_array_addr);
    rel32(start_addr + init_off + 11, init_array_end);
    rel32(start_addr + fini_off + 4, fini_array_addr);
    rel32(start_addr + fini_off + 11, fini_array_end);

    // PLT: PLT0 push GOT[1]; jmp GOT[2]; entries jmp *GOT[i].
    {
        uint8_t plt0[16] = {0xFF, 0x35, 0, 0, 0, 0,   // push [rip+got1]
                            0xFF, 0x25, 0, 0, 0, 0,   // jmp [rip+got2]
                            0x0F, 0x1F, 0x40, 0x00};
        put_bytes(plt_addr, plt0, 16);
        rel32(plt_addr + 2, got_addr + 8);
        rel32(plt_addr + 8, got_addr + 16);
        for (size_t i = 0; i < plt_syms.size(); i++) {
            uint64_t entry = plt_addr + 16 * (1 + i);
            uint8_t stub[16] = {0xFF, 0x25, 0, 0, 0, 0,  // jmp [rip+got]
                                0x68, 0, 0, 0, 0,        // push index
                                0xE9, 0, 0, 0, 0};       // jmp plt0
            put_bytes(entry, stub, 16);
            rel32(entry + 2, got_addr + 8 * (3 + got_index[plt_syms[i]]));
            put_u32(entry + 7, (uint32_t)i);
            rel32(entry + 12, plt_addr);
            // GOT slot initially points back to push instruction.
            put_u64(got_addr + 8 * (3 + got_index[plt_syms[i]]), entry + 6);
        }
    }
    put_bytes(interp_addr, opts.interp.c_str(), interp_size);
    put_bytes(dynstr_addr, dynstr.data(), dynstr.size());

    // Hash table (SysV): nbucket, nchain, buckets, chains.
    {
        uint32_t nbucket = 251;
        put_u32(hash_addr, nbucket);
        put_u32(hash_addr + 4, (uint32_t)dynsym_names.size());
        std::vector<uint32_t> buckets(nbucket, 0), chains(dynsym_names.size(), 0);
        for (size_t i = 1; i < dynsym_names.size(); i++) {
            uint32_t h = sysv_hash(dynsym_names[i]) % nbucket;
            chains[i] = buckets[h];
            buckets[h] = (uint32_t)i;
        }
        for (uint32_t i = 0; i < nbucket; i++)
            put_u32(hash_addr + 8 + i * 4, buckets[i]);
        for (size_t i = 0; i < chains.size(); i++)
            put_u32(hash_addr + 8 + (nbucket + i) * 4, chains[i]);
    }
    // Dynsym.
    for (size_t i = 1; i < dynsym_names.size(); i++) {
        uint64_t o = dynsym_addr + i * 24;
        auto& name = dynsym_names[i];
        put_u32(o, dynstr_off[name]);
        bool is_copy = std::find(copy_syms.begin(), copy_syms.end(), name) !=
                       copy_syms.end();
        img[at(o) + 4] = 0x10 | (is_copy ? 1 : 2);  // GLOBAL OBJECT/FUNC
        img[at(o) + 5] = 0;
        if (is_copy) {
            put_u16(o + 6, 1);  // defined (section index nominal)
            put_u64(o + 8, globals[name].addr);
            put_u64(o + 16, globals[name].copy_size);
        } else {
            put_u16(o + 6, 0);
            put_u64(o + 8, 0);
            put_u64(o + 16, 0);
        }
    }
    // Dynamic relocations.
    {
        uint64_t o = rela_addr;
        auto rela = [&](uint64_t off, uint32_t sym, uint32_t type, int64_t add) {
            put_u64(o, off);
            put_u64(o + 8, ((uint64_t)sym << 32) | type);
            put_u64(o + 16, (uint64_t)add);
            o += 24;
        };
        for (auto& name : plt_syms)
            rela(got_addr + 8 * (3 + got_index[name]), dynsym_index[name],
                 7 /* JUMP_SLOT */, 0);
        for (auto& name : got_syms) {
            if (plt_index.count(name)) continue;
            rela(got_addr + 8 * (3 + got_index[name]), dynsym_index[name],
                 6 /* GLOB_DAT */, 0);
        }
        for (auto& name : copy_syms)
            rela(globals[name].addr, dynsym_index[name], 5 /* COPY */, 0);
    }
    // Dynamic section.
    {
        uint64_t o = dynamic_addr;
        auto dyn = [&](int64_t tag, uint64_t val) {
            put_u64(o, (uint64_t)tag); put_u64(o + 8, val); o += 16;
        };
        for (auto& n : needed) dyn(1, dynstr_off[n]);       // NEEDED
        dyn(4, hash_addr);                                   // HASH
        dyn(5, dynstr_addr);                                 // STRTAB
        dyn(6, dynsym_addr);                                 // SYMTAB
        dyn(10, dynstr.size());                              // STRSZ
        dyn(11, 24);                                         // SYMENT
        dyn(7, rela_addr);                                   // RELA
        dyn(8, rela_size);                                   // RELASZ
        dyn(9, 24);                                          // RELAENT
        dyn(3, got_addr);                                    // PLTGOT
        dyn(2, plt_syms.size() * 24);                        // PLTRELSZ
        dyn(20, 7);                                          // PLTREL=RELA
        dyn(23, rela_addr);                                  // JMPREL
        dyn(24, 0);                                          // BIND_NOW
        dyn(30, 0x8);                                        // FLAGS BIND_NOW
        dyn(0, 0);
    }

    // ── Apply input relocations ──────────────────────────────
    uint64_t tls_block = align_up(tls_memsz, tls_align);
    for (size_t oi = 0; oi < objects.size(); oi++) {
        auto& o = objects[oi];
        for (auto& r : o.relocs) {
            int p = sec_placed[oi][r.section];
            if (p < 0) continue;
            uint64_t place_addr = placed[p].addr + r.offset;
            auto& sym = o.symbols[r.symbol];
            uint64_t S = 0;
            bool defined = false;
            if (sym.section >= 0) {
                S = section_addr((int)oi, sym.section) + sym.value;
                defined = true;
            } else if (sym.common) {
                auto it = globals.find(sym.name);
                if (it != globals.end() && it->second.common) {
                    S = it->second.addr; defined = true;
                }
            }
            if (!defined) defined = symbol_addr(sym.name, S);
            int64_t A = r.addend;
            switch (r.type) {
                case XCU_R_PC32: {
                    uint64_t target = defined ? S : plt_entry(sym.name);
                    put_i32(place_addr,
                            (int32_t)((int64_t)target + A - (int64_t)place_addr));
                    break;
                }
                case XCU_R_PLT32: {
                    uint64_t target = defined ? S : plt_entry(sym.name);
                    put_i32(place_addr,
                            (int32_t)((int64_t)target + A - (int64_t)place_addr));
                    break;
                }
                case XCU_R_ABS64:
                    put_u64(place_addr, S + (uint64_t)A);
                    break;
                case XCU_R_ABS32:
                    put_u32(place_addr, (uint32_t)(S + A));
                    break;
                case XCU_R_ABS32S:
                    put_i32(place_addr, (int32_t)(S + A));
                    break;
                case XCU_R_TPOFF32: {
                    // S is the TLS symbol's virtual address; its
                    // offset in the TLS block is S - tls_addr.
                    int64_t off = (int64_t)(S - tls_addr) + A -
                                  (int64_t)tls_block;
                    put_i32(place_addr, (int32_t)off);
                    break;
                }
                case XCU_R_GOTPCREL: {
                    uint64_t slot;
                    if (got_index.count(sym.name)) {
                        slot = got_addr + 8 * (3 + got_index[sym.name]);
                    } else {
                        // Defined symbol: no slot allocated; this
                        // happens for GOTPCREL to locals. Allocate
                        // on the fly is not possible post-layout.
                        return fail("lysogen link: GOTPCREL to defined symbol '" +
                                    sym.name + "' in " + o.origin +
                                    " is not supported yet");
                    }
                    put_i32(place_addr,
                            (int32_t)((int64_t)slot + A - (int64_t)place_addr));
                    break;
                }
                default:
                    return fail("lysogen link: unsupported relocation type " +
                                std::to_string(r.type) + " in " + o.origin);
            }
        }
    }

    // ── ELF header + program headers ─────────────────────────
    uint8_t ident[16] = {0x7f, 'E', 'L', 'F', 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0};
    put_bytes(BASE, ident, 16);
    put_u16(BASE + 16, 2);       // ET_EXEC
    put_u16(BASE + 18, 62);      // x86_64
    put_u32(BASE + 20, 1);
    put_u64(BASE + 24, start_addr);
    put_u64(BASE + 32, 64);      // phoff
    put_u64(BASE + 40, 0);       // shoff (no section headers needed)
    put_u32(BASE + 48, 0);
    put_u16(BASE + 52, 64);
    put_u16(BASE + 54, 56);
    put_u16(BASE + 56, (uint16_t)phnum);
    put_u16(BASE + 58, 0);
    put_u16(BASE + 60, 0);
    put_u16(BASE + 62, 0);
    auto phdr = [&](int idx, uint32_t type, uint32_t flags, uint64_t off,
                    uint64_t vaddr, uint64_t filesz, uint64_t memsz,
                    uint64_t align) {
        uint64_t o = BASE + 64 + idx * 56;
        put_u32(o, type); put_u32(o + 4, flags);
        put_u64(o + 8, off); put_u64(o + 16, vaddr); put_u64(o + 24, vaddr);
        put_u64(o + 32, filesz); put_u64(o + 40, memsz);
        put_u64(o + 48, align);
    };
    phdr(0, 6, 4, 64, BASE + 64, phnum * 56, phnum * 56, 8);          // PHDR
    phdr(1, 3, 4, interp_addr - BASE, interp_addr, interp_size, interp_size, 1);  // INTERP
    phdr(2, 1, 5, 0, BASE, rx_end - BASE, rx_end - BASE, 0x1000);      // LOAD RX
    phdr(3, 1, 6, rw_base - BASE, rw_base, rw_filesz, rw_memsz, 0x1000);  // LOAD RW
    phdr(4, 2, 6, dynamic_addr - BASE, dynamic_addr, dynamic_size, dynamic_size, 8);  // DYNAMIC
    phdr(5, 7, 4, tls_addr - BASE, tls_addr, tls_filesz, tls_memsz, tls_align);  // TLS

    std::ofstream f(opts.output_path, std::ios::binary);
    if (!f) return fail("lysogen link: cannot write " + opts.output_path);
    f.write((const char*)img.data(), img.size());
    if (!f) return fail("lysogen link: failed writing " + opts.output_path);
    f.close();
    // chmod +x via system (portable enough for the Linux target).
    std::string chmod_cmd = "chmod +x \"" + opts.output_path + "\"";
    (void)std::system(chmod_cmd.c_str());
    if (opts.verbose)
        std::cerr << "[lysogen] linked " << objects.size() << " objects, "
                  << plt_syms.size() << " PLT symbols, " << copy_syms.size()
                  << " copy relocs -> " << opts.output_path << "\n";
    result.success = true;
    return result;
}

} // namespace xphage::lysogen
