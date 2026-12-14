# XCU object format + Lysogen linker

**Lysogen** is XPhage's own native backend (formerly
`--backend=xil-native`; that spelling still works as an alias).
It lowers XIL IR straight to machine code and emits **XCU**
objects — XPhage's own relocatable object format — which the
**Lysogen linker** links into an executable without invoking
`cc`/`ld`.

```sh
xphage build --backend=lysogen app.xp     # XCU + own linker
xphage build --backend=lysogen --target=aarch64-unknown-freebsd app.xp  # cross, own linker (needs target libxprt.a: XPHAGE_CROSS_XPRT)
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
| 12 | GOT_PAGE | AArch64 ADRP to GOT slot |
| 13 | GOT_LO12 | AArch64 LDR GOT slot imm12 |
| 14 | PREL32 | S + A − P (`.eh_frame`) |
| 15–17 | LDST32/16/8_LO12 | AArch64 LDR/STR imm12 (scaled) |
| 18–19 | TPREL_HI12/LO12 | AArch64 TLS local-exec offset |
| 20–21 | TLSIE_GOT_PAGE/LO12 | AArch64 TLS initial-exec GOT slot |
| 22–25 | TPREL_LDST*_LO12 | AArch64 TLS local-exec LDST imm12 |
| 26 | TLSIE_GOTPCREL | x86_64 TLS initial-exec GOT slot |
| 27 | JUMP26 | AArch64 B (tail call) |
| 28 | LDST128_LO12 | AArch64 LDR/STR imm12 (16-byte) |

## Lysogen linker

`xphage link -o <out> <inputs...> [-lfoo] [-Ldir]
[--entry=main] [--interp=PATH]
[--platform=linux-gnu|linux-musl|android|freebsd|netbsd|openbsd]
[--needed=SONAME]` links XCU objects, ELF64 relocatable objects
and `ar` archives (members pulled only when they define a
currently-undefined symbol, rescanned to fixpoint) into a
dynamically linked ELF64 executable. `--target=` on a Lysogen
build selects the platform automatically.

| Platform | Arch | Loader (`PT_INTERP`) | Default `DT_NEEDED` | Entry |
|---|---|---|---|---|
| Linux glibc | x86_64, AArch64 | `/lib64/ld-linux-x86-64.so.2`, `/lib/ld-linux-aarch64.so.1` | `libc.so.6`, `libm.so.6` | `__libc_start_main` |
| Linux musl | x86_64, AArch64 | `/lib/ld-musl-x86_64.so.1`, `/lib/ld-musl-aarch64.so.1` | `libc.musl-*.so.1` | `__libc_start_main` |
| Android | AArch64 | `/system/bin/linker64` | `libc.so`, `libm.so`, `libdl.so` | `__libc_init` |
| FreeBSD | AArch64 | `/libexec/ld-elf.so.1` | `libc.so.7`, `libm.so.5`, `libthr.so.3` | `__libc_start1` |
| NetBSD | AArch64 | `/libexec/ld.elf_so` | `libc.so.12`, `libm.so.0`, `libpthread.so.1` | synthesized CRT (`_rtld_setup`, `_libc_init`) |
| OpenBSD | AArch64 | `/usr/libexec/ld.so` | versioned `libc.so.*`/`libm.so.*` (see below) | `_csu_finish` |

- synthesized platform `_start` (table above), with
  `.preinit_array`/`.init_array`/`.fini_array` handling:
  Linux walkers run from the start path (init forward, fini
  reverse, sentinel entries skipped); on Android/BSD the
  dynamic linker runs the arrays via `DT_INIT_ARRAY` /
  `DT_FINI_ARRAY` (FreeBSD gated by the `NT_FREEBSD_NOINIT_TAG`
  note; Android fini registered through Bionic's structors
  array). Priority-suffixed array sections sort by priority.
  Linker-defined symbols (`_DYNAMIC`, `__executable_start`,
  `__{preinit,init,fini}_array_{start,end}`, and on NetBSD
  `environ`/`__progname`/`__ps_strings`) are emitted defined.
  BSD identity `PT_NOTE`s and `EI_OSABI` are emitted
  (FreeBSD minimum 13.0, NetBSD minimum 9.0);
- PLT/GOT with `JUMP_SLOT`/`GLOB_DAT` dynamic relocations,
  `DT_BIND_NOW`, `DT_DEBUG`, SysV hash, platform `DT_NEEDED`
  defaults plus any `-l` libraries (`--needed=SONAME`
  replaces the defaults exactly);
- copy relocations for undefined data symbols (e.g. `stderr`),
  sized from the shared libraries found via `-L`/system dirs;
- TLS: `PT_TLS` segment from `.tdata`/`.tbss`, local-exec
  offsets (`TPOFF32` on x86_64, `TPREL` on AArch64) and
  initial-exec GOT slots (`TLS_TPREL64` dynamic relocations);
- common symbols allocated in `.bss`;
- AArch64 outline-atomic helpers (`__aarch64_cas*`/`swp*`/
  `ldadd*`/`ldclr*`/`ldeor*`/`ldset*`, sizes 1/2/4/8, all
  orderings) synthesized as LL/SC loops — no libgcc archive
  needed; unknown `__aarch64_*` helpers are a hard error
  naming the libgcc-archive workaround.

### Honest limits

- The linker targets ELF executables (ET_EXEC; architecture
  taken from the inputs, which must all agree — mixed inputs
  are a hard error): **AArch64 for Linux glibc/musl, Android,
  FreeBSD, NetBSD and OpenBSD; x86_64 for Linux glibc/musl**.
  x86_64 BSD/Android, DragonFly, macOS (Mach-O) and Windows
  (PE) Lysogen builds emit ELF objects and use the system
  linker driver; an explicit own-linker request for x86_64
  BSD/Android is a hard error naming the limit. Cross builds
  need a target-architecture/platform `libxprt.a`
  (`XPHAGE_CROSS_XPRT`) and, for copy-relocation sizing, the
  target sysroot lib dir via `-L`.
- OpenBSD `DT_NEEDED` sonames are versioned per release and
  are never invented: pass `--needed=libc.so.<major>.<minor>`
  (and libm), or add the target sysroot lib dir with `-L` and
  they are discovered there; otherwise linking is a hard
  error naming the requirement.
- Proof levels, stated plainly: Linux x86_64 execution is
  verified by the native harness on every run; Linux AArch64
  execution runs in the ARM64 CI leg. The musl/Android/BSD
  AArch64 legs are verified structurally (loader, OSABI,
  notes, sonames, entry symbols, relocation types) in
  `tests/native/run_aarch64.sh`; execution on those operating
  systems needs a target device/VM and is not claimed here.
- No DWARF/debug info, no section headers in the output
  (program headers only), no `--gc-sections`, no linker
  scripts, no version-script/`DT_VERNEED` emission (copy
  relocations bind unversioned, which glibc accepts for the
  symbols xprt uses).
- GOT/TLSIE relocations to *local* symbols are a named error,
  not a silent wrong address. An undefined data symbol whose
  copy-relocation size cannot be found in the `-L` libraries
  is likewise a hard error naming the symbol.
