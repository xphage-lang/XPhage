#!/bin/sh
# ============================================================
# XPhage Android compiler archive build (Stage 4b).
#
# Cross-compiles the compiler (transpiler+XIL+Lysogen codegen,
# no LLVM backend in this build) and the xprt runtime for
# Android/bionic API 24+ with the NDK, then packages the
# self-contained release tree:
#   xphage-<version>-aarch64-linux-android.tar.gz   (phones)
#   xphage-<version>-x86_64-linux-android.tar.gz    (emulator)
#
# Usage:
#   ANDROID_NDK_HOME=<ndk dir> sh scripts/build_android.sh [abi...]
#   abi: aarch64 (default) | x86_64
#
# Proof level, stated plainly: this script proves the archive
# cross-compiles and packages. Execution proof is a real
# device/emulator running `xphage --version` + building a
# program (Termux clang++ for the final link) — the release
# notes say which level was reached, never imply more.
# ============================================================
set -eu
SCRIPT_DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
ROOT=$(dirname "$SCRIPT_DIR")
cd "$ROOT"

NDK=${ANDROID_NDK_HOME:-${ANDROID_NDK:-}}
[ -n "$NDK" ] || { echo "error: set ANDROID_NDK_HOME to the Android NDK directory" >&2; exit 2; }
CLANG_DIR="$NDK/toolchains/llvm/prebuilt/linux-x86_64/bin"
[ -d "$CLANG_DIR" ] || CLANG_DIR="$NDK/toolchains/llvm/prebuilt/darwin-x86_64/bin"
[ -d "$CLANG_DIR" ] || { echo "error: no NDK clang under $NDK/toolchains/llvm/prebuilt" >&2; exit 2; }
API=${ANDROID_API:-24}
VERSION=$(cat VERSION)
ABIS=${*:-aarch64}

for abi in $ABIS; do
    case "$abi" in
        aarch64) target="aarch64-linux-android$API"; triple="aarch64-linux-android" ;;
        x86_64)  target="x86_64-linux-android$API";  triple="x86_64-linux-android" ;;
        *) echo "error: unknown abi: $abi (use aarch64 or x86_64)" >&2; exit 2 ;;
    esac
    BUILD_DIR="build/android-$abi"
    echo "== $triple (API $API, NDK clang)"
    # Bionic has pthread in libc: -lpthread does not exist.
    # -static-libstdc++ is load-bearing: NDK clang++ otherwise
    # links libc++_shared.so dynamically, which is neither an
    # Android system library nor in the archive, so the binary
    # cannot start on a device/Termux at all (v0.2.1 bug:
    # install.sh "installed binary does not run"). Static
    # libc++ leaves only bionic system libs in DT_NEEDED.
    make LLVM=0 BUILD="$BUILD_DIR" \
        CXX="$CLANG_DIR/$target-clang++" \
        CC="$CLANG_DIR/$target-clang" \
        LDLIBS="-static-libstdc++ -lm -ldl" -j"$(nproc 2>/dev/null || echo 4)"
    # Guard the exact failure above: every DT_NEEDED entry must
    # be an Android system library. Anything else (notably
    # libc++_shared.so) means the archive cannot run on device.
    for lib in $("$CLANG_DIR/llvm-readelf" -d "$BUILD_DIR/xphage" \
            | sed -n 's/.*Shared library: \[\(.*\)\]/\1/p'); do
        case "$lib" in
            libc.so|libm.so|libdl.so) ;;
            *) echo "error: $BUILD_DIR/xphage needs non-system library $lib (will not run on Android/Termux)" >&2; exit 1 ;;
        esac
    done
    echo "DT_NEEDED OK (Android system libraries only)"
    "$CLANG_DIR/$target-clang" -O2 -Ixprt -c xprt/xprt.c -o "$BUILD_DIR/xprt_lib.o"
    "$CLANG_DIR/llvm-ar" rcs "$BUILD_DIR/libxprt.a" "$BUILD_DIR/xprt_lib.o"
    file "$BUILD_DIR/xphage" || true
    sh scripts/package_release.sh \
        --version "$VERSION" \
        --triple "$triple" \
        --binary "$BUILD_DIR/xphage" \
        --xprt-lib "$BUILD_DIR/libxprt.a" \
        --backends transpiler,xil,lysogen \
        --out dist
done
ls -lh dist/
