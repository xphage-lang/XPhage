#!/bin/sh
# ============================================================
# XPhage release packaging (modelled on Rust's distribution)
#
# Produces one self-contained archive per target triple:
#   xphage-<version>-<triple>.tar.gz      (unix)
#   xphage-<version>-<triple>.zip         (windows triples)
# containing a single top-level directory
#   xphage-<version>-<triple>/
#     bin/xphage(.exe)   compiler binary
#     library/           stdlib .xh SOURCE (platform-independent;
#                        compiled together with user code — our
#                        analogue of Rust's per-target std rlibs)
#     xprt/libxprt.a     runtime static library (a real,
#                        platform-specific BINARY that generated
#                        programs link — built per platform, like
#                        rust-std is per-target)
#     xprt/xprt.h        runtime header
#     include/           public headers
#     LICENSE README.md VERSION BUILD-INFO
#
# The binary finds library/ and xprt/ relative to its own path
# when XPHAGE_HOME is unset, so the extracted tree just works.
#
# Usage:
#   scripts/package_release.sh [--version V] [--triple T]
#       [--binary PATH | --staged-dir DIR]
#       [--backends LIST] [--out DIR]
#
#   --binary PATH    stage the tree around this compiler binary
#                    (default: build/llvm/xphage if present,
#                    else build/xphage (CMake), else
#                    build/std/xphage). xprt/libxprt.a is
#                    taken from the repo (run `make xprt` first).
#   --staged-dir DIR archive an already-installed tree (the
#                    output of `make install` / `cmake --install`
#                    with the release layout) instead of staging.
#   --xprt-lib PATH  runtime archive to stage (default:
#                    xprt/libxprt.a in the repo; cross builds
#                    pass their target archive)
#   --backends LIST  comma list recorded in BUILD-INFO, e.g.
#                    "transpiler,llvm,xil". Default: probed by
#                    actually running the binary with
#                    --backend=llvm. Never claim a backend that
#                    was not built.
#
#   --triple wasm32-wasi
#                    cross-target archive: NO compiler binary
#                    (the compiler itself is not a wasm module);
#                    stages library/, include/ and the wasm32
#                    runtime archive xprt/libxprt-wasm32.a (run
#                    `make xprt-wasm WASI_SDK=<dir>` first) for
#                    use with a host xphage binary:
#                      xphage build --backend=llvm \
#                        --target=wasm32-wasi app.xp
# ============================================================
set -eu

SCRIPT_DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
ROOT=$(dirname "$SCRIPT_DIR")
cd "$ROOT"

VERSION=$(cat VERSION)
TRIPLE=""
BINARY=""
STAGED_DIR=""
BACKENDS=""
XPRT_LIB=""
OUT="dist"

while [ $# -gt 0 ]; do
    case "$1" in
        --version)    VERSION=$2; shift 2 ;;
        --triple)     TRIPLE=$2; shift 2 ;;
        --binary)     BINARY=$2; shift 2 ;;
        --staged-dir) STAGED_DIR=$2; shift 2 ;;
        --backends)   BACKENDS=$2; shift 2 ;;
        --xprt-lib)   XPRT_LIB=$2; shift 2 ;;
        --out)        OUT=$2; shift 2 ;;
        -h|--help)    sed -n '2,45p' "$0"; exit 0 ;;
        *) echo "error: unknown arg: $1" >&2; exit 2 ;;
    esac
done

detect_triple() {
    os=$(uname -s); arch=$(uname -m)
    case "$arch" in
        x86_64|amd64) arch=x86_64 ;;
        arm64|aarch64) arch=aarch64 ;;
        *) echo "error: unsupported arch: $arch" >&2; exit 2 ;;
    esac
    case "$os" in
        Linux)  echo "$arch-unknown-linux-gnu" ;;
        Darwin) echo "$arch-apple-darwin" ;;
        MINGW*|MSYS*|CYGWIN*)
            # x86_64: UCRT64/GCC -> -gnu. ARM64: CLANGARM64
            # (clang + libc++, no GCC port) -> -gnullvm.
            if [ "$arch" = aarch64 ]; then echo "aarch64-pc-windows-gnullvm";
            else echo "x86_64-pc-windows-gnu"; fi ;;
        *) echo "error: unsupported OS: $os" >&2; exit 2 ;;
    esac
}
[ -n "$TRIPLE" ] || TRIPLE=$(detect_triple)
NAME="xphage-$VERSION-$TRIPLE"
mkdir -p "$OUT"
OUT=$(CDPATH= cd -- "$OUT" && pwd)

STAGE_PARENT=$(mktemp -d "${TMPDIR:-/tmp}/xphage-pkg.XXXXXX")
trap 'rm -rf "$STAGE_PARENT"' EXIT INT TERM
STAGE="$STAGE_PARENT/$NAME"
mkdir -p "$STAGE"

case "$TRIPLE" in wasm32-wasi|wasm64-wasi) WASM_WIDTH=${TRIPLE#wasm}; WASM_WIDTH=${WASM_WIDTH%-wasi} ;; *) WASM_WIDTH="" ;; esac
if [ -n "$WASM_WIDTH" ]; then
    [ -f "xprt/libxprt-wasm$WASM_WIDTH.a" ] || { echo "error: xprt/libxprt-wasm$WASM_WIDTH.a missing (run: make xprt-wasm$([ "$WASM_WIDTH" = 64 ] && echo 64) WASI_SDK=<wasi-sdk dir>)" >&2; exit 1; }
    mkdir -p "$STAGE/xprt"
    cp -R library "$STAGE/library"
    cp "xprt/libxprt-wasm$WASM_WIDTH.a" "$STAGE/xprt/libxprt-wasm$WASM_WIDTH.a"
    cp xprt/xprt.h "$STAGE/xprt/xprt.h"
    cp -R include "$STAGE/include"
    cp LICENSE README.md VERSION "$STAGE"/
    BIN_IN_STAGE=""
    [ -n "$BACKENDS" ] || BACKENDS="llvm-cross-target"
elif [ -n "$STAGED_DIR" ]; then
    # Archive an install tree produced by make/cmake install.
    cp -R "$STAGED_DIR"/. "$STAGE"/
    BIN_IN_STAGE=$(ls "$STAGE"/bin/xphage "$STAGE"/bin/xphage.exe 2>/dev/null | head -1 || true)
else
    if [ -z "$BINARY" ]; then
        if [ -x build/llvm/xphage ]; then BINARY=build/llvm/xphage;
        elif [ -x build/xphage ]; then BINARY=build/xphage;
        elif [ -x build/std/xphage ]; then BINARY=build/std/xphage;
        else echo "error: no compiler binary found (build first, or pass --binary)" >&2; exit 1; fi
    fi
    [ -n "$XPRT_LIB" ] || XPRT_LIB=xprt/libxprt.a
    [ -f "$XPRT_LIB" ] || { echo "error: runtime archive $XPRT_LIB missing (run: make xprt, or pass --xprt-lib)" >&2; exit 1; }
    mkdir -p "$STAGE/bin" "$STAGE/xprt"
    case "$TRIPLE" in
        *windows*) BIN_NAME=xphage.exe ;;
        *)         BIN_NAME=xphage ;;
    esac
    cp "$BINARY" "$STAGE/bin/$BIN_NAME"
    chmod +x "$STAGE/bin/$BIN_NAME"
    cp -R library "$STAGE/library"
    cp "$XPRT_LIB" "$STAGE/xprt/libxprt.a"
    cp xprt/xprt.h "$STAGE/xprt/xprt.h"
    cp -R include "$STAGE/include"
    cp LICENSE README.md VERSION "$STAGE"/
    BIN_IN_STAGE="$STAGE/bin/$BIN_NAME"
fi

# ── Honest backend list: probe, don't assume ─────────────────
if [ -z "$BACKENDS" ]; then
    BACKENDS="transpiler,xil"
    if [ -n "${BIN_IN_STAGE:-}" ] && [ -x "$BIN_IN_STAGE" ]; then
        probe_dir=$(mktemp -d "${TMPDIR:-/tmp}/xphage-probe.XXXXXX")
        printf 'beam "probe"\n' > "$probe_dir/probe.xp"
        if (cd "$probe_dir" && "$BIN_IN_STAGE" --backend=llvm probe.xp >/dev/null 2>&1); then
            BACKENDS="transpiler,llvm,xil"
        fi
        # Lysogen emits x86_64 ELF64 only; probe it the same way
        # (it hard-errors on other targets, so it is only recorded
        # where it actually runs).
        if (cd "$probe_dir" && "$BIN_IN_STAGE" --backend=lysogen probe.xp >/dev/null 2>&1); then
            BACKENDS="$BACKENDS,Lysogen"
        fi
        rm -rf "$probe_dir"
    fi
fi

# ── BUILD-INFO: what is actually in this archive ─────────────
{
    echo "name = \"xphage\""
    echo "version = \"$VERSION\""
    echo "target = \"$TRIPLE\""
        echo "backends = \"$BACKENDS\""
    case "$TRIPLE" in
        *-linux-android)
            echo "note = \"Android (bionic, API 24+) compiler archive: transpiler+XIL+Lysogen codegen, no LLVM backend in this build; compiling programs needs a C++ compiler on device (Termux clang++) for the final link; execution proof on a real device is stated in the release notes, never implied\"" ;;
    esac
    if [ -n "$WASM_WIDTH" ]; then
        echo "note = \"cross-target runtime + stdlib only; no compiler binary in this archive — build with a host xphage: xphage build --backend=llvm --target=$TRIPLE (needs wasi-sdk, XPHAGE_WASI_SDK)\""
    fi
    if git rev-parse --short HEAD >/dev/null 2>&1; then
        echo "commit = \"$(git rev-parse HEAD)\""
    fi
} > "$STAGE/BUILD-INFO"

# ── Archive ──────────────────────────────────────────────────
case "$TRIPLE" in
    *windows*)
        ARCHIVE="$OUT/$NAME.zip"
        rm -f "$ARCHIVE"
        if command -v zip >/dev/null 2>&1; then
            (cd "$STAGE_PARENT" && zip -qr "$ARCHIVE" "$NAME")
        else
            (cd "$STAGE_PARENT" && python3 -m zipfile -c "$ARCHIVE" "$NAME")
        fi
        ;;
    *)
        ARCHIVE="$OUT/$NAME.tar.gz"
        # Normalise ownership so archives built as root (CI)
        # extract cleanly for unprivileged users. GNU tar and
        # bsdtar (macOS) spell this differently.
        if tar --version 2>/dev/null | grep -q GNU; then
            tar --owner=0 --group=0 --numeric-owner \
                -czf "$ARCHIVE" -C "$STAGE_PARENT" "$NAME"
        elif tar --uid 0 --gid 0 --uname root --gname root \
                -czf "$ARCHIVE" -C "$STAGE_PARENT" "$NAME" 2>/dev/null; then
            :
        else
            # OpenBSD tar: no long options at all.
            tar -czf "$ARCHIVE" -C "$STAGE_PARENT" "$NAME"
        fi
        ;;
esac

echo "packaged: $ARCHIVE"
echo "backends: $BACKENDS"
if command -v sha256sum >/dev/null 2>&1; then
    (cd "$OUT" && sha256sum "$(basename "$ARCHIVE")")
elif command -v shasum >/dev/null 2>&1; then
    (cd "$OUT" && shasum -a 256 "$(basename "$ARCHIVE")")
fi
