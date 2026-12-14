// XCU object format reader/writer. Layout: docs/xcu-format.md.
// All integers little-endian. The format is deliberately small:
// header, section table, symbol table, relocation table,
// string table, then section contents.
#include "lysogen.hpp"
#include <cstring>
#include <fstream>

namespace xphage::lysogen {
namespace {

void put_u16(std::vector<uint8_t>& b, uint16_t v) {
    b.push_back(v & 0xff); b.push_back((v >> 8) & 0xff);
}
void put_u32(std::vector<uint8_t>& b, uint32_t v) {
    for (int i = 0; i < 4; i++) b.push_back((v >> (8 * i)) & 0xff);
}
void put_u64(std::vector<uint8_t>& b, uint64_t v) {
    for (int i = 0; i < 8; i++) b.push_back((v >> (8 * i)) & 0xff);
}

struct Reader {
    const std::vector<uint8_t>& b;
    size_t pos = 0;
    bool ok = true;
    uint16_t u16() {
        if (pos + 2 > b.size()) { ok = false; return 0; }
        uint16_t v = b[pos] | (b[pos + 1] << 8); pos += 2; return v;
    }
    uint32_t u32() {
        if (pos + 4 > b.size()) { ok = false; return 0; }
        uint32_t v = 0;
        for (int i = 0; i < 4; i++) v |= (uint32_t)b[pos + i] << (8 * i);
        pos += 4; return v;
    }
    uint64_t u64() {
        if (pos + 8 > b.size()) { ok = false; return 0; }
        uint64_t v = 0;
        for (int i = 0; i < 8; i++) v |= (uint64_t)b[pos + i] << (8 * i);
        pos += 8; return v;
    }
    uint8_t u8() {
        if (pos + 1 > b.size()) { ok = false; return 0; }
        return b[pos++];
    }
};

} // namespace

bool is_xcu(const std::vector<uint8_t>& bytes) {
    return bytes.size() >= 4 && std::memcmp(bytes.data(), kXcuMagic, 4) == 0;
}

bool write_xcu(const std::string& path, const LinkObject& obj,
               std::string& err) {
    // String table: section names + symbol names.
    std::string strtab(1, '\0');
    auto intern = [&](const std::string& s) {
        uint32_t off = (uint32_t)strtab.size();
        strtab += s; strtab += '\0';
        return off;
    };
    std::vector<uint32_t> sec_name_off, sym_name_off;
    for (auto& s : obj.sections) sec_name_off.push_back(intern(s.name));
    for (auto& s : obj.symbols) sym_name_off.push_back(intern(s.name));

    const uint64_t header_size = 4 + 2 + 2 + 4 * 5;
    const uint64_t sec_entry = 4 + 1 + 3 + 4 + 8 + 8;   // 28
    const uint64_t sym_entry = 4 + 4 + 8 + 8 + 1 + 1 + 2;  // 28
    const uint64_t rel_entry = 4 + 4 + 8 + 4 + 4 + 8;   // 32
    uint64_t data_off = header_size + sec_entry * obj.sections.size() +
                        sym_entry * obj.symbols.size() +
                        rel_entry * obj.relocs.size() + strtab.size();
    std::vector<uint64_t> sec_offsets;
    for (auto& s : obj.sections) {
        if (s.kind == XCU_BSS || s.kind == XCU_TBSS) {
            sec_offsets.push_back(0);
        } else {
            uint64_t a = s.align ? s.align : 1;
            data_off = (data_off + a - 1) / a * a;
            sec_offsets.push_back(data_off);
            data_off += s.data.size();
        }
    }

    std::vector<uint8_t> b;
    b.insert(b.end(), kXcuMagic, kXcuMagic + 4);
    put_u16(b, kXcuVersion);
    put_u16(b, obj.arch);
    put_u32(b, 0);  // flags
    put_u32(b, (uint32_t)obj.sections.size());
    put_u32(b, (uint32_t)obj.symbols.size());
    put_u32(b, (uint32_t)obj.relocs.size());
    put_u32(b, (uint32_t)strtab.size());
    for (size_t i = 0; i < obj.sections.size(); i++) {
        auto& s = obj.sections[i];
        put_u32(b, sec_name_off[i]);
        b.push_back(s.kind);
        b.push_back(0); b.push_back(0); b.push_back(0);
        put_u32(b, s.align);
        put_u64(b, sec_offsets[i]);
        put_u64(b, s.size());
    }
    for (size_t i = 0; i < obj.symbols.size(); i++) {
        auto& s = obj.symbols[i];
        put_u32(b, sym_name_off[i]);
        put_u32(b, (uint32_t)s.section);
        put_u64(b, s.value);
        put_u64(b, s.size);
        b.push_back(s.weak ? 2 : (s.global ? 1 : 0));
        b.push_back((s.is_object ? 1 : 0) | (s.is_tls ? 2 : 0) |
                    (s.common ? 4 : 0));
        put_u16(b, 0);
    }
    for (auto& r : obj.relocs) {
        put_u32(b, r.section);
        put_u32(b, r.type);
        put_u64(b, r.offset);
        put_u32(b, r.symbol);
        put_u32(b, 0);
        put_u64(b, (uint64_t)r.addend);
    }
    b.insert(b.end(), strtab.begin(), strtab.end());
    for (size_t i = 0; i < obj.sections.size(); i++) {
        auto& s = obj.sections[i];
        if (s.kind == XCU_BSS || s.kind == XCU_TBSS) continue;
        while (b.size() < sec_offsets[i]) b.push_back(0);
        b.insert(b.end(), s.data.begin(), s.data.end());
    }
    std::ofstream f(path, std::ios::binary);
    if (!f) { err = "cannot write XCU object: " + path; return false; }
    f.write((const char*)b.data(), b.size());
    if (!f) { err = "failed writing XCU object: " + path; return false; }
    return true;
}

bool read_xcu(const std::vector<uint8_t>& bytes,
              const std::string& origin, LinkObject& obj,
              std::string& err) {
    if (!is_xcu(bytes)) { err = origin + ": not an XCU object"; return false; }
    Reader r{bytes, 4, true};
    uint16_t version = r.u16();
    if (version != kXcuVersion) {
        err = origin + ": unsupported XCU version " + std::to_string(version);
        return false;
    }
    obj.origin = origin;
    obj.arch = r.u16();
    r.u32();  // flags
    uint32_t nsec = r.u32(), nsym = r.u32(), nrel = r.u32();
    uint32_t strtab_size = r.u32();
    struct RawSec { uint32_t name; uint8_t kind; uint32_t align;
                    uint64_t off, size; };
    std::vector<RawSec> raw_secs;
    for (uint32_t i = 0; i < nsec; i++) {
        RawSec s; s.name = r.u32(); s.kind = r.u8();
        r.u8(); r.u8(); r.u8();
        s.align = r.u32(); s.off = r.u64(); s.size = r.u64();
        raw_secs.push_back(s);
    }
    struct RawSym { uint32_t name; int32_t sec; uint64_t value, size;
                    uint8_t bind, flags; };
    std::vector<RawSym> raw_syms;
    for (uint32_t i = 0; i < nsym; i++) {
        RawSym s; s.name = r.u32(); s.sec = (int32_t)r.u32();
        s.value = r.u64(); s.size = r.u64();
        s.bind = r.u8(); s.flags = r.u8(); r.u16();
        raw_syms.push_back(s);
    }
    for (uint32_t i = 0; i < nrel; i++) {
        LinkReloc rel;
        rel.section = r.u32(); rel.type = r.u32();
        rel.offset = r.u64(); rel.symbol = r.u32(); r.u32();
        rel.addend = (int64_t)r.u64();
        obj.relocs.push_back(rel);
    }
    if (!r.ok || r.pos + strtab_size > bytes.size()) {
        err = origin + ": truncated XCU object"; return false;
    }
    std::string strtab((const char*)bytes.data() + r.pos, strtab_size);
    auto name_at = [&](uint32_t off) -> std::string {
        if (off >= strtab.size()) return "";
        return std::string(strtab.c_str() + off);
    };
    for (auto& rs : raw_secs) {
        LinkSection s;
        s.name = name_at(rs.name);
        s.kind = rs.kind;
        s.align = rs.align ? rs.align : 1;
        if (rs.kind == XCU_BSS || rs.kind == XCU_TBSS) {
            s.bss_size = rs.size;
        } else {
            if (rs.off + rs.size > bytes.size()) {
                err = origin + ": section " + s.name + " out of bounds";
                return false;
            }
            s.data.assign(bytes.begin() + rs.off,
                          bytes.begin() + rs.off + rs.size);
        }
        obj.sections.push_back(std::move(s));
    }
    for (auto& rs : raw_syms) {
        LinkSymbol s;
        s.name = name_at(rs.name);
        s.section = rs.sec;
        s.value = rs.value;
        s.size = rs.size;
        s.global = rs.bind == 1;
        s.weak = rs.bind == 2;
        s.is_object = rs.flags & 1;
        s.is_tls = rs.flags & 2;
        s.common = rs.flags & 4;
        obj.symbols.push_back(std::move(s));
    }
    return true;
}

} // namespace xphage::lysogen
