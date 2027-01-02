# ============================================================
# XPhage — cmake-free build (make only)
#
#   make                       transpiler-only compiler  -> build/std/xphage
#   make LLVM=1 LLVM_ROOT=DIR  + native LLVM backend     -> build/llvm/xphage
#   make LLVM=1 LLVM_VERSION=23 LLVM_ROOT=DIR
#                              same, against LLVM 23 (default 18;
#                              backend verified on 18.1.3 + 23.1.7,
#                              version guards cover LLVM 16-23)
#   make xprt                  runtime archive           -> xprt/libxprt.a
#   make xprt-wasm WASI_SDK=D  wasm32 runtime archive    -> xprt/libxprt-wasm32.a
#                              (for --backend=llvm --target=wasm32-wasi;
#                              D = wasi-sdk install dir)
#   make check                 golden suite (default backend)
#   make check BACKEND=xil     golden suite (xil | llvm | transpiler)
#   make test                  golden suite, all built backends,
#                              sequentially (transpiler + xil, plus
#                              llvm when build/llvm/xphage exists),
#                              then the lysogen harness on
#                              x86_64 Linux (loudly skipped elsewhere:
#                              the native backend is ELF64/x86_64 only)
#   make check-native          lysogen harness only (tests/native/)
#   make check-formal          formal core semantics + differential
#                              (tests/formal/, docs/formal-core.md)
#   make check-fuzz            frontend fuzz campaign under
#                              ASan/UBSan (tests/fuzz/)
#   make install               stage the release tree under
#                              $(DESTDIR)$(PREFIX) (default /usr/local)
#   make clean                 remove build/ and a.out* outputs
#
# Every object tracks its header dependencies (-MMD), so editing any
# header rebuilds every translation unit that includes it. (A stale
# object silently keeping an old struct default cost real debugging
# time on the hand-built LLVM tree before this file existed.)
#
# LLVM_ROOT is the directory that contains include/llvm-$(LLVM_VERSION)
# and lib/llvm-$(LLVM_VERSION) (e.g. an extracted llvm-18-dev .deb:
# <dir>/usr, or /usr itself for a system apt install of
# llvm-$(LLVM_VERSION)-dev — that is auto-detected when LLVM=1 and
# LLVM_ROOT is unset). The versioned Debian layout is
# include/llvm-$(LLVM_VERSION) + lib/llvm-$(LLVM_VERSION)/lib; the
# official llvmorg tarball layout (include/llvm + lib/libLLVM*.a
# directly under LLVM_ROOT) is also accepted and auto-detected.
#
# Switching LLVM versions: rm -rf build/llvm first. Object header
# dependencies (-MMD) still point at the previous LLVM tree, so make
# alone will not rebuild against the new one.
# ============================================================

CXX      ?= g++
CC       ?= gcc
BACKEND  ?= transpiler
LLVM     ?= 0
LLVM_ROOT?=
LLVM_VERSION ?= 18

CXXFLAGS ?= -O1
CXXFLAGS += -std=c++17 -Wno-unused-parameter -Wno-unused-function -MMD -MP

INCS := -Iinclude -Ixprt \
        $(addprefix -I,$(wildcard compiler/*/include))

SRCS := $(wildcard src/runtime/*.cpp) $(wildcard compiler/*/src/*.cpp)

UNAME_S := $(shell uname -s)

ifeq ($(LLVM),1)
  # Auto-detect a system LLVM (apt llvm-$(LLVM_VERSION)-dev lays out
  # as /usr/include/llvm-$(LLVM_VERSION) +
  # /usr/lib/llvm-$(LLVM_VERSION), i.e. LLVM_ROOT=/usr).
  ifeq ($(LLVM_ROOT),)
    ifneq ($(wildcard /usr/include/llvm-$(LLVM_VERSION)),)
      LLVM_ROOT := /usr
    else
      $(error LLVM=1 requires LLVM_ROOT=<dir containing include/llvm-$(LLVM_VERSION) or include/llvm> (no system llvm-$(LLVM_VERSION)-dev found))
    endif
  endif
  BUILD     := build/llvm
  CXXFLAGS  += -DENABLE_LLVM
  ifneq ($(wildcard $(LLVM_ROOT)/include/llvm-$(LLVM_VERSION)),)
    # Versioned Debian/apt layout.
    INCS      += -I$(LLVM_ROOT)/include/llvm-$(LLVM_VERSION) -I$(LLVM_ROOT)/include/llvm-c-$(LLVM_VERSION)
    LLVM_LIBS := $(wildcard $(LLVM_ROOT)/lib/llvm-$(LLVM_VERSION)/lib/libLLVM*.a)
    ifeq ($(LLVM_LIBS),)
      $(error no libLLVM*.a under $(LLVM_ROOT)/lib/llvm-$(LLVM_VERSION)/lib — is llvm-$(LLVM_VERSION)-dev installed there?)
    endif
  else ifneq ($(wildcard $(LLVM_ROOT)/include/llvm),)
    # Official llvmorg tarball layout (unversioned include/ + lib/).
    INCS      += -I$(LLVM_ROOT)/include
    LLVM_LIBS := $(wildcard $(LLVM_ROOT)/lib/libLLVM*.a)
    ifeq ($(LLVM_LIBS),)
      $(error no libLLVM*.a under $(LLVM_ROOT)/lib — is this an extracted llvmorg LLVM tarball?)
    endif
  else
    $(error no LLVM headers under $(LLVM_ROOT)/include (looked for llvm-$(LLVM_VERSION)/ and llvm/))
  endif
  ifeq ($(UNAME_S),Linux)
    # zstd/xml2/tinfo often lack an unversioned .so (no -dev package);
    # link the versioned runtime objects directly when that is the case.
    SYSLIB = $(firstword $(wildcard \
               /usr/lib/x86_64-linux-gnu/$(1).so /usr/lib/x86_64-linux-gnu/$(1).so.* \
               /usr/lib/aarch64-linux-gnu/$(1).so /usr/lib/aarch64-linux-gnu/$(1).so.* \
               /usr/lib/$(1).so /usr/lib/$(1).so.*))
    LDLIBS    := -Wl,--start-group $(LLVM_LIBS) -Wl,--end-group \
                 -lz $(call SYSLIB,libzstd) $(call SYSLIB,libxml2) \
                 $(call SYSLIB,libtinfo) -lffi -lpthread -lm -ldl
  else
    # Non-Linux (e.g. macOS): the CMake build is the supported path
    # there (see scripts/build.sh --llvm); this Makefile's LLVM link
    # line is GNU-ld-specific. Best effort only.
    LDLIBS    := $(LLVM_LIBS) -lz -lpthread -lm
  endif
else
  BUILD     := build/std
  LDLIBS    := -lpthread -lm
endif

# MinGW/MSYS2: xprt's net primitives are Winsock2-backed.
ifneq ($(findstring MINGW,$(UNAME_S)),)
  LDLIBS += -lws2_32
endif

OBJS := $(patsubst %.cpp,$(BUILD)/%.o,$(SRCS)) $(BUILD)/xprt/xprt.o $(BUILD)/xprt/xprt_numeric.o
BIN  := $(BUILD)/xphage

.PHONY: all xprt xprt-wasm check check-xprt check-native check-aarch64 check-formal check-fuzz test clean install
all: $(BIN)

# ── Install: stage the self-contained release tree ─────────────
#   $(DESTDIR)$(PREFIX)/bin/xphage      compiler binary
#   $(DESTDIR)$(PREFIX)/library/        stdlib .xh source
#   $(DESTDIR)$(PREFIX)/xprt/libxprt.a  runtime archive (binary)
#   $(DESTDIR)$(PREFIX)/xprt/xprt.h     runtime header
#   $(DESTDIR)$(PREFIX)/include/        public headers
#   $(DESTDIR)$(PREFIX)/{LICENSE,README.md,VERSION}
# The binary finds library/ and xprt/ relative to its own path
# (bin/../) when XPHAGE_HOME is unset, so this tree works as-is
# after extraction — this is exactly the release tarball layout.
PREFIX  ?= /usr/local
DESTDIR ?=
install: $(BIN) xprt
	install -d $(DESTDIR)$(PREFIX)/bin
	install -m 0755 $(BIN) $(DESTDIR)$(PREFIX)/bin/xphage
	install -d $(DESTDIR)$(PREFIX)/library
	cp -R library/. $(DESTDIR)$(PREFIX)/library/
	install -d $(DESTDIR)$(PREFIX)/xprt
	install -m 0644 xprt/libxprt.a $(DESTDIR)$(PREFIX)/xprt/libxprt.a
	install -m 0644 xprt/xprt.h $(DESTDIR)$(PREFIX)/xprt/xprt.h
	install -m 0644 xprt/xprt_numeric.h $(DESTDIR)$(PREFIX)/xprt/xprt_numeric.h
	install -d $(DESTDIR)$(PREFIX)/include
	cp -R include/. $(DESTDIR)$(PREFIX)/include/
	install -m 0644 LICENSE README.md VERSION $(DESTDIR)$(PREFIX)/
	@echo "installed XPhage $$(cat VERSION) -> $(DESTDIR)$(PREFIX)"

$(BIN): $(OBJS)
	$(CXX) $(OBJS) $(LDLIBS) -o $@

$(BUILD)/%.o: %.cpp
	@mkdir -p $(dir $@)
	$(CXX) $(CXXFLAGS) $(INCS) -c $< -o $@

$(BUILD)/xprt/xprt.o: xprt/xprt.c xprt/xprt_numeric.h
	@mkdir -p $(dir $@)
	$(CC) -O2 -MMD -MP -Ixprt -c $< -o $@

$(BUILD)/xprt/xprt_numeric.o: xprt/xprt_numeric.c xprt/xprt_numeric.h
	@mkdir -p $(dir $@)
	$(CC) -O2 -MMD -MP -Ixprt -c $< -o $@

# The LLVM backend shells out to `cc ... <xprt_lib>`; interface.cpp looks
# for ./build/xprt/libxprt.a, ./xprt/libxprt.a, ./libxprt.a (relative to
# the CWD of the run), so keep an archive in xprt/.
# wasm32-wasi runtime archive. xprt is built against wasi-libc
# with the emulated getpid/signal/process-clocks/pthread stubs;
# net/TLS/crypt/gfx/Vulkan report their loud unavailable errors
# in the sandbox (no sockets, no dlopen, no subprocess).
WASI_SDK ?=
xprt-wasm: xprt/libxprt-wasm32.a
# wasm64 twin. Upstream wasi-sdk/wasi-libc ship no wasm64
# sysroot yet (checked wasi-sdk 25: only wasm32 sysroots), so
# this fails loudly in the SDK clang today; the target exists
# so the archive builds unchanged the day upstream lands one.
xprt-wasm64: xprt/libxprt-wasm64.a
xprt/libxprt-wasm64.a: xprt/xprt.c xprt/xprt_numeric.c xprt/xprt.h xprt/xprt_numeric.h
	@if [ -z "$(WASI_SDK)" ]; then echo "make xprt-wasm64 needs WASI_SDK=<wasi-sdk install dir>"; exit 1; fi
	@mkdir -p build/xprt-wasm64
	$(WASI_SDK)/bin/clang --target=wasm64-wasi -O2 \
	    -D_WASI_EMULATED_GETPID -D_WASI_EMULATED_SIGNAL \
	    -D_WASI_EMULATED_PROCESS_CLOCKS -D_WASI_EMULATED_PTHREAD \
	    -Ixprt -c xprt/xprt.c -o build/xprt-wasm64/xprt.o
	$(WASI_SDK)/bin/clang --target=wasm64-wasi -O2 -Ixprt -c xprt/xprt_numeric.c -o build/xprt-wasm64/xprt_numeric.o
	$(WASI_SDK)/bin/llvm-ar rcs $@ build/xprt-wasm64/xprt.o build/xprt-wasm64/xprt_numeric.o
xprt/libxprt-wasm32.a: xprt/xprt.c xprt/xprt_numeric.c xprt/xprt.h xprt/xprt_numeric.h
	@if [ -z "$(WASI_SDK)" ]; then echo "make xprt-wasm needs WASI_SDK=<wasi-sdk install dir>"; exit 1; fi
	@mkdir -p build/xprt-wasm
	$(WASI_SDK)/bin/clang --target=wasm32-wasi -O2 \
	    -D_WASI_EMULATED_GETPID -D_WASI_EMULATED_SIGNAL \
	    -D_WASI_EMULATED_PROCESS_CLOCKS -D_WASI_EMULATED_PTHREAD \
	    -Ixprt -c xprt/xprt.c -o build/xprt-wasm/xprt.o
	$(WASI_SDK)/bin/clang --target=wasm32-wasi -O2 -Ixprt -c xprt/xprt_numeric.c -o build/xprt-wasm/xprt_numeric.o
	$(WASI_SDK)/bin/llvm-ar rcs $@ build/xprt-wasm/xprt.o build/xprt-wasm/xprt_numeric.o

xprt: xprt/libxprt.a
xprt/libxprt.a: xprt/xprt.c xprt/xprt_numeric.c xprt/xprt.h xprt/xprt_numeric.h
	@mkdir -p build
	$(CC) -O2 -Ixprt -c xprt/xprt.c -o build/xprt_lib.o
	$(CC) -O2 -Ixprt -c xprt/xprt_numeric.c -o build/xprt_numeric_lib.o
	ar rcs $@ build/xprt_lib.o build/xprt_numeric_lib.o

check: $(BIN) xprt
	XPHAGE=$(abspath $(BIN)) bash tests/golden/run_golden.sh --backend=$(BACKEND)

# Runtime C-level test: xprt_agg_free under ASan/UBSan+LSan
# where available (tests/xprt/).
check-xprt:
	bash tests/xprt/run_agg_free.sh
	bash tests/xprt/run_sanitizer_golden.sh

# AArch64 native backend: object emission + ELF/disassembly/
# link verification (execution needs qemu-aarch64 or ARM64 host).
check-aarch64:
	$(MAKE) --no-print-directory LLVM=0 all
	XPHAGE=$(abspath build/std/xphage) bash tests/native/run_aarch64.sh

# Lysogen backend harness: each case is built natively and with
# the transpiler (independent oracle); stdout + exit code must match,
# and unsupported constructs must hard-error with no binary produced.
# The native backend emits x86_64 ELF64 only, so on other hosts this
# is a loud skip, never a silent pass.
check-native: xprt
	$(MAKE) --no-print-directory LLVM=0 all
	@if [ "$$(uname -s)-$$(uname -m)" = "Linux-x86_64" ]; then \
		echo "== lysogen harness =="; \
		XPHAGE=$(abspath build/std/xphage) bash tests/native/run_native.sh; \
	else \
		echo "== lysogen SKIPPED (needs x86_64 Linux; this host is $$(uname -s)-$$(uname -m)) =="; \
	fi

# Lysogen formal core (Phase 7): executable small-step semantics
# of the core language (docs/formal-core.md). Random well-typed
# programs are stepped on the abstract machine with progress +
# preservation checked at every step, translated to .xp, and run
# on the real backends; stdout must agree with the machine.
check-formal: xprt
	$(MAKE) --no-print-directory LLVM=0 all
	XPHAGE=$(abspath build/std/xphage) XPHAGE_HOME=$(abspath .) python3 tests/formal/core_spec.py --programs 8
	python3 tests/formal/check_refinement.py
	python3 tests/formal/check_lex_behaviour.py
	python3 tests/formal/check_parse_behaviour.py
	python3 tests/formal/check_sema_behaviour.py
	python3 tests/formal/check_diag_behaviour.py
	python3 tests/formal/check_backend_behaviour.py
	python3 tests/formal/check_ownership_behaviour.py
	python3 tests/formal/check_ownership_rest_behaviour.py
	python3 tests/formal/check_ownership_linkage.py
	python3 tests/formal/check_emitter_linkage.py
	python3 tests/formal/check_join_linkage.py
	python3 tests/formal/check_loan_linkage.py
	python3 tests/formal/check_placeholder_linkage.py
	python3 tests/formal/check_scope_linkage.py
	python3 tests/formal/check_summary_linkage.py
	python3 tests/formal/check_lambda_linkage.py
	python3 tests/formal/check_sendsync_linkage.py
	python3 tests/formal/check_finally_linkage.py
	python3 tests/formal/check_ffi_linkage.py
	python3 tests/formal/check_zone_behaviour.py
	python3 tests/formal/check_llvm_behaviour.py
	python3 tests/formal/check_secondary_behaviour.py
	python3 tests/formal/check_colour_behaviour.py
	python3 tests/formal/check_multiline_behaviour.py
	python3 tests/formal/check_renderer_behaviour.py
	XPHAGE=$(abspath build/std/xphage) XPHAGE_HOME=$(abspath .) python3 tests/formal/check_algo_linkage.py
	@if command -v lake >/dev/null 2>&1; then \
		echo "== mechanized core subset (Lean) =="; \
		(cd tests/formal/lean && lake build) && echo "lean: OK (no sorry)"; \
	elif [ -x "$$HOME/.elan/bin/lake" ]; then \
		echo "== mechanized core subset (Lean) =="; \
		(cd tests/formal/lean && "$$HOME/.elan/bin/lake" build) && echo "lean: OK (no sorry)"; \
	else \
		echo "== lean SKIPPED (no Lean toolchain; mechanized subset not checked) =="; \
	fi

# Frontend fuzz campaign (Phase 7): mutated seed programs fed to
# an ASan/UBSan-built compiler; crashes, sanitizer reports and
# timeouts are failures (tests/fuzz/).
check-fuzz:
	bash tests/fuzz/run_fuzz.sh

# Full golden suite across every backend this tree can run.
# Suites MUST run sequentially: the compiler writes ./a.out* into
# the working directory, so overlapping runs corrupt each other.
# The LLVM leg runs only when the LLVM binary has been built
# (make LLVM=1 ...); its absence is reported, never silent.
test: xprt
	$(MAKE) --no-print-directory LLVM=0 all
	@echo "== golden: transpiler =="
	XPHAGE=$(abspath build/std/xphage) bash tests/golden/run_golden.sh --backend=transpiler
	@echo "== golden: xil =="
	XPHAGE=$(abspath build/std/xphage) bash tests/golden/run_golden.sh --backend=xil
	@if [ -x build/llvm/xphage ]; then \
		echo "== golden: llvm =="; \
		XPHAGE=$(abspath build/llvm/xphage) bash tests/golden/run_golden.sh --backend=llvm; \
	else \
		echo "== golden: llvm SKIPPED (build/llvm/xphage not built; run: make LLVM=1) =="; \
	fi
	$(MAKE) --no-print-directory check-native
	$(MAKE) --no-print-directory check-formal

clean:
	rm -rf build build_llvm xprt/libxprt.a
	rm -f a.out a.out.o a.out_gen.cpp a.out_xil_gen.cpp

-include $(OBJS:.o=.d)
