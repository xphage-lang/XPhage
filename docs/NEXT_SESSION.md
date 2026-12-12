# Next session: how to resume, and what to do (step by step)

> **HISTORICAL / INTERNAL — do not follow as current instructions.**
> This file is a pre-v0.1.0 working note kept for its restore
> procedure and working rules. Everything it describes as pending
> has since landed: v0.1.0 shipped 2026-12-11 (the first real
> stable release, with XPM/Spore/xforge and a real `net` module),
> and the upcoming v0.1.1 adds closures/function values, XIL
> native codegen, `crypt`, `task` concurrency and `gfx` graphics.
> For the current state see `CHANGELOG.md` (`[Unreleased]`),
> `library/README.md` and `RELEASING.md`. The checkpoint-zip
> workflow below is obsolete — the project lives on GitHub under
> the `xphage-lang` organisation.

> **SUPERSEDED — kept for the restore procedure and working rules only.**
> All seven tasks in section E are **complete** (LLVM `ref`/`mut_ref` forge
> parameters; `math`, `io`/`os` and typed `collections` rewritten in XPhage;
> the two XIL failures; `core` completeness; docs cleanup). Section D's
> "current verified state" is out of date: the golden suite now passes
> **171/171 (transpiler), 172/172 (LLVM), 171/171 (XIL)**, and `core`,
> `string`, `math`, `io`, `os` and `collections` are all XPhage source on
> all three backends. For the current state see the top of
> `XPHAGE_SESSION_REPORT.md` and `library/README.md`. Remaining pre-v0.1.0
> work: the version-string cleanup, XPM/Spore/xforge, and a real `net`
> module.

The working environment RESETS without warning (home directory, build, background jobs are lost).
Only the files you upload and the files in `/mnt/user-data/outputs` survive. So: restore first, work in
small verified steps, and save a checkpoint zip after every finished step.

## A. What to upload at the start of a session
1. The newest checkpoint zip (`X-Phage-v3_5_0-checkpoint-2.zip` or newer).
2. `llvm-18-dev_18_1_8-18_b1_amd64_2.deb` (the LLVM headers/libs the LLVM backend builds against).
3. `xphage-book.md` and `xphage-ecosystem-specification.md` (language reference; not inside the zip).
4. This file, and paste the prompt in section F.

## B. Restore the toolchain (copy these commands; ~5 minutes the first time)
```
mkdir -p /home/claude/latest /home/claude/llvm18 /home/claude/work
cd /home/claude/latest && unzip -q /mnt/user-data/uploads/<the checkpoint zip>
cd /home/claude/llvm18 && dpkg-deb -x /mnt/user-data/uploads/llvm-18-dev_*.deb .
cd /home/claude/latest/X-Phage
timeout 280 make LLVM=1 LLVM_ROOT=/home/claude/llvm18/usr -j1     # if it times out, run it again: make resumes
make xprt                                                          # builds xprt/libxprt.a (LLVM backend runtime)
for be in transpiler llvm xil; do
  XPHAGE=$(pwd)/build/llvm/xphage bash tests/golden/run_golden.sh --backend=$be 2>&1 | sed 's/\x1b\[[0-9;]*m//g' | grep -E "PASS:|^  ✗"
done
```
Expected right after restoring: **transpiler 138/138, LLVM 138/138, XIL 136/138** (the 2 XIL failures are known:
"multi-field variants Point(x,y)" and "Option<int>+Option<str>+Result"). If the numbers differ, STOP and report before
changing anything.

To run a scratch program: use a directory that has `library/` and `xprt/` copied from the tree, and
`XPHAGE_HOME=<that dir> <tree>/build/llvm/xphage prog.xp --backend=transpiler|xil|llvm`.

## C. Working rules that avoid repeating this session's problems
- **Checkpoint after every finished step**: `cd /home/claude/latest && zip -qr /mnt/user-data/outputs/<name>.zip X-Phage -x "X-Phage/build/*" "X-Phage/xprt/libxprt.a" "*/a.out" "*/a.out_gen.cpp" "*/a.out_xil_gen.cpp" "*/a.out.o" "*/*.o"`. Update `XPHAGE_SESSION_REPORT.md` (top section) and `CHANGELOG.md` first.
- Every change must pass the golden suite on ALL THREE backends (or be listed as a known failure). A feature is "done" only with a
  value-checked test whose expected output was computed independently (a Python oracle, see `tests/gen/gen_string_tests.py`),
  not copied from the compiler's own output.
- Silent wrong answers are the worst bug class here. Whenever something is unsupported on a backend it must be a hard error, never
  a constant 0 / empty string. (Past examples: LLVM `elif`, 32-bit ints on the C++ backend, `flux` reading 0, method calls.)
- Tool quirks: pipe compiler/tool output through `iconv -f utf-8 -t ascii//TRANSLIT -c` (sources contain em-dashes; raw output
  can make the tool fail); in edit scripts anchor on ASCII text or use line-based edits; background processes die between calls
  (run builds in the foreground with `timeout 280`); f-strings cannot contain a nested `"` (bind the value to an `atom` first);
  the compiler writes `a.out*` into the current directory.
- Read before coding: `README.md` (stale, see task 7), `docs/STDLIB_ROADMAP.md`, `docs/NUMERIC_TYPES.md`, top of
  `CHANGELOG.md`, top section of `XPHAGE_SESSION_REPORT.md`, `library/README.md`, the headers of `library/core/core.xh` and
  `library/string/string.xh`.

## D. Current verified state (end of this session)
- Written in XPhage and identical on all three backends: `core` (Option/Result/panic helpers) and `string` (~60 functions,
  ~416 value-checked cases from a Python oracle). Still C++-prelude only (no LLVM): `io`, `math`, `collections`; declared-only:
  `os`, `net`, `crypt`, `ai`.
- Language facts established while testing: module-level mutable state is `flux` only (`global` is a string-typed constant);
  `for x in vec` works only on the C++ backend (use index loops); `elif` / `else` / `break` / `continue` now work everywhere;
  `int` is 64-bit everywhere; `mut_ref`/`ref` on a **Vec** parameter works everywhere; on a **forge** parameter it works on the
  C++ backends and XIL but NOT on LLVM (task 1).

## E. Tasks, in order (do one, verify, checkpoint, then the next)

### Task 1 - LLVM: `ref` / `mut_ref` forge parameters (silent wrong semantics today)
Repro (`r3.xp`): 
```
forge Rng { state: u64 }
pulse rng_next(r: mut_ref Rng) -> u64 {
    r.state = r.state + 11400714819323198485u64
    shadow z = r.state
    z = (z ^ (z >> 30u64)) * 13787848793156543929u64
    z = (z ^ (z >> 27u64)) * 10723151780598845931u64
    return z ^ (z >> 31u64)
}
pulse main() {
    atom r: Rng = spawn Rng { state: 42u64 }
    beam rng_next(r)
    beam rng_next(r)
    beam rng_next(r)
    beam r.state
}
```
Correct output (Python splitmix64, seed 42): `13679457532755275413`, `2949826092126892291`, `5139283748462763858`,
`15755400384260043881`. LLVM prints the first value three times and `42` (the struct is copied, never mutated).
Plan (copy-in / copy-out, in `compiler/xphage_codegen_llvm/src/llvm_backend.cpp`):
1. Helper: a parameter whose type string starts with `ref ` or `mut_ref ` and whose inner type is a forge is "by-reference":
   its LLVM parameter type is `ptr`. Use the helper in EVERY place a parameter type is computed: Pass 2 forward declaration
   (search "Pass 2: forward-declare all pulses"), `gen_pulse` (two `FunctionType::get(ret, param_types` sites) and the impl-method
   declaration. They must agree or LLVM creates a duplicate function.
2. Record per function which parameters are by-reference (map name -> vector).
3. In `gen_pulse`'s parameter loop: for a by-reference parameter make a local struct alloca, copy-in (load the struct through the
   incoming pointer), `def_var(name, local, structType)`; for `mut_ref` remember (incoming ptr, local, type).
4. Copy-out (store the local back through the incoming pointer) immediately before EVERY return emitted inside the function:
   the `?` failure path (`gen_propagate`), `ReturnStmt` void and value, and the implicit return at the end of `gen_pulse`.
5. Call site: for a by-reference parameter pass the caller variable's alloca address (`lookup(name)`), not a loaded copy; for a
   non-lvalue argument store it to a temporary and pass that address.
Acceptance: the program above on all three backends, plus a `ref` (read-only) variant and a function that mutates and then returns early.

### Task 2 - `math` module in XPhage (same method as `string`)
First read `library/math/math.xh`. Verify on all three backends BEFORE designing: (a) `extern "C" { pulse sqrt(x: float) -> float }`
(libm calls; try sqrt, pow, floor, sin; the C++ backend must not clash with `<cmath>`), (b) u64 wrapping arithmetic and `>>`/`^`
(already confirmed identical). Then: libm-backed functions via `extern "C"`; min/max/clamp/gcd/lcm/sign/lerp/smoothstep/map_range/
bit operations in plain XPhage; statistics on `Vec<float>` (replace the `*_list(csv: str)` string-handle versions; empty input
returns `Option`/`Result`, never 0); random numbers with an EXPLICIT state (`forge Rng`, `rng_new(seed)`, `rng_next_u64(mut_ref r)`,
`rng_float`, `rng_int(lo, hi)` unbiased) because hidden-state `rand()` needs `flux` and is not reproducible; Python reimplements
the same algorithm as the oracle. `mat4_*` are declared but have no implementation anywhere: implement them or remove the
declarations and say so in `library/README.md` (do not leave declared-only functions). Then delete the math prelude from both C++
emitters and the sema `math_names` list (see how the string prelude was removed in `CHANGELOG.md` 3.6.0-dev), regenerate tests with a
Python oracle in `tests/gen/`, and run all three backends.

### Task 3 - the two remaining XIL failures
"multi-field variants Point(x,y)" (XIL's EnumMatch binds only the first binding) and "Option<int>+Option<str>+Result" (several
instantiations of Option/Result in one program).

### Task 4 - `core` completeness (written in XPhage, uses the trait system)
`cmp` (Ordering, min/max for ints/floats/str), `Default`/`Clone` nexuses with impls on primitives, numeric helpers (abs, pow with
overflow behaviour documented, checked ops returning `Option`), `fmt`. Check what `docs/NUMERIC_TYPES.md` already guarantees first.

### Task 5 - `io` and `os` with `Result`
Fallible calls (open/read/write/env/args/time) return `Result<_, IoError>`; native syscalls are the only C code, exposed as a few
`extern "C"` primitives, everything else in XPhage. Needs LLVM forge payload in enums (`Result<T, IoError>` with a forge error is
rejected on LLVM today: either implement it or make the error an enum/str first). Tests must use temp files and clean up.

### Task 6 - typed `collections` ("alloc")
Replace the string-handle API (still in `library/collections/collections.xh`, marked DEPRECATED). Needs, in this order: LLVM runtime
`Map`/`Set` (open-addressing hash keyed by int or str), `clear`/`insert`/`remove-at`/`is_empty` and Map/Set iteration on all three
backends, then generic helpers written in XPhage on top. Function values (closures) are NOT available, so no `map`/`filter` yet.

### Task 7 - fix the docs that contradict the compiler
`README.md` (says v4.0.0, "Generics: Planned", tests 28/28), `docs/manual.md` (no sized numerics / `char` / traits; wrong lambda and
generics status), `docs/reference/language.md` (describes `~link io/file` / `core/types` import paths that do not exist; the real form
is `~link "<module>"` for the module names listed in `library/README.md`). State only what a test proves.

## F. Prompt to paste (after uploading the files in section A)
```
Resume the X-Phage work. I uploaded the latest checkpoint zip, the LLVM 18 .deb, the book and the ecosystem spec.
1) Follow docs/NEXT_SESSION.md sections B and C exactly: restore the toolchain, run the golden suite on all three backends, and
   tell me the three pass counts BEFORE changing anything (expect 138/138, 138/138, 136/138).
2) Then do Task 1 from section E. Verify on all three backends with independently computed expected values.
3) After each finished task: update XPHAGE_SESSION_REPORT.md and CHANGELOG.md, save a checkpoint zip to /mnt/user-data/outputs,
   and tell me what is verified and what is not. Do not move to the next task until I say so.
```
