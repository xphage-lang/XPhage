#!/usr/bin/env bash
# ============================================================
# X-Phage compiler build script (CMake)
#
#   scripts/build.sh              transpiler + XIL backends
#   scripts/build.sh --llvm       + LLVM native backend (LLVM 16-23;
#                                 verified 18.1.3 + 23.1.7, see below)
#   scripts/build.sh --debug      Debug build (ASan/UBSan)
#   scripts/build.sh --clean      wipe build/ first (incl. Makefile
#                                 build/std + build/llvm outputs)
#   scripts/build.sh -j N         parallel jobs
#   scripts/build.sh --prefix D   install prefix (default /usr/local)
#   scripts/build.sh --x86_64|--arm64   macOS target arch
#
# Binary: build/xphage   (install: cmake --install build)
# The cmake-free alternative is the Makefile:
#   make            -> build/std/xphage
#   make LLVM=1     -> build/llvm/xphage   (LLVM_ROOT auto-detected)
# ============================================================
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(dirname "$SCRIPT_DIR")"
BUILD_DIR="$ROOT/build"
INSTALL_DIR="${INSTALL_PREFIX:-/usr/local}"

info()    { printf '\033[1;36m[xphage build]\033[0m %s\n' "$*"; }
success() { printf '\033[1;32m[ok]\033[0m %s\n' "$*"; }
warn()    { printf '\033[1;33m[warn]\033[0m %s\n' "$*"; }
error()   { printf '\033[1;31m[error]\033[0m %s\n' "$*" >&2; exit 1; }

case "$(uname -s)" in
    Linux*)  PLATFORM=linux ;;
    Darwin*) PLATFORM=macos ;;
    MINGW*|MSYS*) PLATFORM=windows ;;
    *)       PLATFORM=unknown ;;
esac
info "Platform: $PLATFORM"

BUILD_TYPE="Release"
ENABLE_LLVM="OFF"
JOBS=$(nproc 2>/dev/null || sysctl -n hw.ncpu 2>/dev/null || echo 4)
CLEAN=false
ARCH_FLAG=""

while [[ $# -gt 0 ]]; do
    case $1 in
        --debug)        BUILD_TYPE="Debug"; shift ;;
        --llvm)         ENABLE_LLVM="ON";   shift ;;
        --clean)        CLEAN=true;         shift ;;
        --jobs|-j)      JOBS=$2;            shift 2 ;;
        -j*)            JOBS=${1#-j};       shift ;;
        --prefix)       INSTALL_DIR=$2;     shift 2 ;;
        --x86_64)       ARCH_FLAG="-DCMAKE_OSX_ARCHITECTURES=x86_64"; shift ;;
        --arm64)        ARCH_FLAG="-DCMAKE_OSX_ARCHITECTURES=arm64";   shift ;;
        --help|-h)
            sed -n '2,20p' "$0"
            exit 0 ;;
        *) error "Unknown arg: $1 (try --help)" ;;
    esac
done

command -v cmake >/dev/null 2>&1 || error "cmake not found"
if ! command -v c++ >/dev/null 2>&1 && ! command -v g++ >/dev/null 2>&1 \
   && ! command -v clang++ >/dev/null 2>&1; then
    error "no C++ compiler found (need g++ or clang++)"
fi

# ── Locate LLVM (only for --llvm) ────────────────────────────
# The backend supports LLVM 16-23 (version guards in
# llvm_backend.cpp; verified on 18.1.3 and 23.1.7). CMake
# rejects versions outside that range. Auto-discovery below
# finds the pinned LLVM 18; for another supported version
# (e.g. an extracted llvmorg LLVM 23 tarball, or Homebrew
# `llvm` 23.1.7 on macOS) set LLVM_DIR to its lib/cmake/llvm.
# Resolution order:
#   $LLVM_DIR  >  llvm-config-18  >  Homebrew llvm@18  >  /usr/lib/llvm-18
LLVM_CMAKE_DIR=""
if [ "$ENABLE_LLVM" = "ON" ]; then
    if [ -n "${LLVM_DIR:-}" ]; then
        LLVM_CMAKE_DIR="$LLVM_DIR"
    elif command -v llvm-config-18 >/dev/null 2>&1; then
        LLVM_CMAKE_DIR="$(llvm-config-18 --prefix)/lib/cmake/llvm"
    elif [ "$PLATFORM" = "macos" ] && command -v brew >/dev/null 2>&1 \
         && [ -d "$(brew --prefix llvm@18 2>/dev/null)/lib/cmake/llvm" ]; then
        LLVM_CMAKE_DIR="$(brew --prefix llvm@18)/lib/cmake/llvm"
    elif [ -f /usr/lib/llvm-18/lib/cmake/llvm/LLVMConfig.cmake ]; then
        LLVM_CMAKE_DIR="/usr/lib/llvm-18/lib/cmake/llvm"
    fi
    [ -n "$LLVM_CMAKE_DIR" ] && [ -f "$LLVM_CMAKE_DIR/LLVMConfig.cmake" ] || error \
        "LLVM not found. Install LLVM 18 (Ubuntu: apt install llvm-18-dev; \
macOS: brew install llvm@18), or set LLVM_DIR to a supported \
LLVM's (16-23) lib/cmake/llvm."
    info "LLVM: $LLVM_CMAKE_DIR"
fi

if [ "$PLATFORM" = "macos" ]; then
    export MACOSX_DEPLOYMENT_TARGET="${MACOSX_DEPLOYMENT_TARGET:-11.0}"
    info "macOS deployment target: $MACOSX_DEPLOYMENT_TARGET"
fi

if $CLEAN && [ -d "$BUILD_DIR" ]; then
    info "Cleaning $BUILD_DIR..."
    rm -rf "$BUILD_DIR"
fi

info "Configuring (${BUILD_TYPE}, LLVM=${ENABLE_LLVM})..."
cmake -S "$ROOT" -B "$BUILD_DIR" \
    -DCMAKE_BUILD_TYPE="$BUILD_TYPE" \
    -DCMAKE_INSTALL_PREFIX="$INSTALL_DIR" \
    -DENABLE_LLVM="$ENABLE_LLVM" \
    ${LLVM_CMAKE_DIR:+-DLLVM_DIR="$LLVM_CMAKE_DIR"} \
    $ARCH_FLAG \
    -DCMAKE_EXPORT_COMPILE_COMMANDS=ON

info "Building with $JOBS jobs..."
cmake --build "$BUILD_DIR" --parallel "$JOBS"

BIN="$BUILD_DIR/xphage"
[ -x "$BIN" ] || BIN="$BUILD_DIR/Release/xphage.exe"
[ -x "$BIN" ] || error "build finished but no binary at $BUILD_DIR/xphage"
success "Build complete! Binary: $BIN"
"$BIN" --version

# ── Smoke test (hard failure — a broken compiler must not
#    report a successful build) ───────────────────────────────
SMOKE_DIR="$(mktemp -d "${TMPDIR:-/tmp}/xphage-smoke.XXXXXX")"
trap 'rm -rf "$SMOKE_DIR"' EXIT
cat > "$SMOKE_DIR/smoke.xp" <<'EOF'
beam "Hello from X-Phage v0.1.0"
atom x: int = 42
beam f"x = {x}"
EOF
info "Running smoke test..."
(cd "$SMOKE_DIR" && XPHAGE_HOME="$ROOT" "$BIN" --backend=transpiler smoke.xp) \
    || error "smoke test failed (transpiler backend)"
if [ "$ENABLE_LLVM" = "ON" ]; then
    (cd "$SMOKE_DIR" && XPHAGE_HOME="$ROOT" "$BIN" --backend=llvm smoke.xp) \
        || error "smoke test failed (llvm backend)"
fi
success "Smoke test passed"

echo ""
echo "To install:  cmake --install $BUILD_DIR"
echo "To use:      $BIN --version"
echo "REPL:        $BIN repl"
echo ""
