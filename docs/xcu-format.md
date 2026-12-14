# XCU object format + Lysogen linker

**Lysogen** is XPhage's own native backend (formerly
`--backend=xil-native`; that spelling still works as an alias).
It lowers XIL IR straight to machine code and emits **XCU**
objects — XPhage's own relocatable object format — which the
**Lysogen linker** links into an executable without invoking
`cc`/`ld`.

```sh
xphage build --backend=lysogen app.xp     # XCU + own linker (Linux x86_64)
xphage --emit=xcu app.xp                  # app.xcu only
xphage link -o app app.xcu xprt/libxprt.a # standalone linker
xphage --emit=obj --backend=lysogen app.xp  # ELF object (interop)
```

## XCU format (version 1)

All integers little-endian. Layout:

| Field | Size | Meaning |
|---|---|---|
| magic | 4 | `X C U \0` |
| version | u16 | 1 |
| arch | u16 | 1 = x86_64, 2 = AArch64 |
| flags | u32 | reserved, 0 |
| section_count | u32 | |
| symbol_count | u32 | |
| reloc_count | u32 | |
| strtab_size | u32 | bytes |

Then, in order: section table, symbol table, relocation
table, string table, section contents (each aligned).

**Section entry (28 bytes):** name offset (u32, into strtab),
kind (u8: 1 text, 2 rodata, 3 data, 4 bss, 5 tdata, 6 tbss),
3 reserved bytes, alignment (u32), file offset (u64, 0 for
bss/tbss), size (u64).

**Symbol entry (28 bytes):** name offset (u32), section index
(i32, -1 = undefined), value (u64, offset in section; for
commons the alignment), size (u64), bind (u8: 0 local,
1 global, 2 weak), flags (u8: 1 object, 2 TLS, 4 common),
reserved (u16).

**Relocation entry (32 bytes):** section index (u32), type
(u32), offset (u64), symbol index (u32), reserved (u32),
addend (i64). Types are architecture-neutral:

| # | Name | Meaning |
|---|---|---|
| 1 | PC32 | S + A − P |
| 2 | PLT32 | PLT entry + A − P (undefined) |
| 3 | ABS64 | S + A |
| 4 | ABS32 | S + A (32-bit) |
| 5 | ABS32S | S + A (32-bit signed) |
| 6 | TPOFF32 | S + A − TLS block size (local-exec) |
| 7 | CALL26 | AArch64 BL |
| 8 | ADR_PG_HI21 | AArch64 ADRP |
| 9 | ADD_LO12 | AArch64 ADD imm12 |
| 10 | LDST64_LO12 | AArch64 LDR/STR imm12 |
| 11 | GOTPCREL | GOT slot + A − P |

## Lysogen linker

`xphage link -o <out> <inputs...> [-lfoo] [-Ldir]
[--entry=main]` links XCU objects, ELF64 relocatable objects
and `ar` archives (members pulled only when they define a
currently-undefined symbol, rescanned to fixpoint) into a
dynamically linked ELF64 executable:

- synthesized `_start` calling `__libc_start_main`, with
  `.init_array`/`.fini_array` walkers;
- PLT/GOT with `JUMP_SLOT`/`GLOB_DAT` dynamic relocations,
  `DT_BIND_NOW`, SysV hash, `DT_NEEDED` for libc/libm plus
  any `-l` libraries;
- copy relocations for undefined data symbols (e.g. `stderr`),
  sized from the shared libraries found via `-L`/system dirs;
- TLS: `PT_TLS` segment from `.tdata`/`.tbss`, `TPOFF32`
  local-exec offsets;
- common symbols allocated in `.bss`.

### Honest limits

- The linker targets **Linux x86_64** executables (ET_EXEC,
  glibc). AArch64 XCU objects are emitted by the backend, but
  linking them still needs a cross toolchain until the
  AArch64 linker target lands; macOS/Windows/BSD Lysogen
  builds emit ELF objects and use the system linker driver.
- No DWARF/debug info, no section headers in the output
  (program headers only), no `--gc-sections`, no linker
  scripts, no version-script/`DT_VERNEED` emission (copy
  relocations bind unversioned, which glibc accepts for the
  symbols xprt uses).
- `GOTPCREL` to a defined symbol is a named error, not a
  silent wrong address.
