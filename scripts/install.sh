#!/bin/sh
# ============================================================
# XPhage installer (rustup-style, modelled on Rust's flow)
#
#   curl -sSf https://raw.githubusercontent.com/xphage-lang/XPhage/main/scripts/install.sh | sh
#   sh install.sh [VERSION]          # e.g. sh install.sh 0.1.1
#   sh install.sh --from-local xphage-0.1.1-x86_64-unknown-linux-gnu.tar.gz
#
# What it does, like rustup:
#   1. detects OS/arch -> target triple
#   2. downloads xphage-<version>-<triple>.tar.gz + SHA256SUMS
#      from GitHub Releases (xphage-lang/XPhage)
#   3. verifies the archive's SHA-256 against SHA256SUMS
#   4. installs into the xforge layout:
#        $XFORGE_HOME/toolchains/<version>/src/   release tree
#        $XFORGE_HOME/toolchains/<version>/bin/xphage
#        $XFORGE_HOME/toolchains/<version>/toolchain.toml
#        $XFORGE_HOME/current                     pointer file
#        $XFORGE_HOME/bin/xphage                  shim
#      ($XFORGE_HOME defaults to ~/.xphage, same as xforge, so
#      `xforge list/use` see release installs too.)
#   5. prints the PATH line to add.
#
# The release tree is self-contained: bin/xphage + library/
# (stdlib source) + xprt/libxprt.a (runtime binary). Produced
# programs still link with the system C++ compiler — see
# RELEASING.md ("the linker reality").
# ============================================================
set -eu

REPO="xphage-lang/XPhage"
XFORGE_HOME="${XFORGE_HOME:-$HOME/.xphage}"
VERSION=""
FROM_LOCAL=""
SET_DEFAULT=1

while [ $# -gt 0 ]; do
    case "$1" in
        --from-local) FROM_LOCAL=$2; shift 2 ;;
        --no-default) SET_DEFAULT=0; shift ;;
        -h|--help) sed -n '2,35p' "$0"; exit 0 ;;
        -*) echo "error: unknown arg: $1" >&2; exit 2 ;;
        *) VERSION=$1; shift ;;
    esac
done
VERSION=${VERSION#v}

info() { printf 'info: %s\n' "$*"; }
die()  { printf 'error: %s\n' "$*" >&2; exit 1; }

detect_triple() {
    os=$(uname -s); arch=$(uname -m)
    # Android/Termux reports uname -s = Linux; uname -o says Android.
    if [ "$(uname -o 2>/dev/null)" = "Android" ]; then os=Android; fi
    case "$arch" in
        x86_64|amd64) arch=x86_64 ;;
        arm64|aarch64) arch=aarch64 ;;
        *) die "unsupported architecture: $arch" ;;
    esac
    case "$os" in
        Android) echo "$arch-linux-android" ;;
        Linux)  echo "$arch-unknown-linux-gnu" ;;
        Darwin)
            if [ "$arch" != "aarch64" ]; then
                die "macOS x86_64 (Intel) is no longer supported (dropped 2026-12-12); macOS archives are arm64-only — build from source if you need Intel"
            fi
            echo "$arch-apple-darwin" ;;
        *) die "unsupported OS: $os (on Windows use scripts/install.ps1)" ;;
    esac
}

sha256_of() {
    if command -v sha256sum >/dev/null 2>&1; then
        sha256sum "$1" | awk '{print $1}'
    elif command -v shasum >/dev/null 2>&1; then
        shasum -a 256 "$1" | awk '{print $1}'
    else
        die "no sha256sum/shasum available to verify the download"
    fi
}

download() {  # url dest
    if command -v curl >/dev/null 2>&1; then
        curl -sSfL "$1" -o "$2"
    elif command -v wget >/dev/null 2>&1; then
        wget -qO "$2" "$1"
    else
        die "need curl or wget to download"
    fi
}

TRIPLE=$(detect_triple)
info "default host triple is $TRIPLE"
TMP=$(mktemp -d "${TMPDIR:-/tmp}/xphage-install.XXXXXX")
trap 'rm -rf "$TMP"' EXIT INT TERM

if [ -n "$FROM_LOCAL" ]; then
    [ -f "$FROM_LOCAL" ] || die "no such file: $FROM_LOCAL"
    ARCHIVE="$TMP/$(basename "$FROM_LOCAL")"
    cp "$FROM_LOCAL" "$ARCHIVE"
    # Verify against a SHA256SUMS sitting next to the archive, if any.
    sums="$(dirname "$FROM_LOCAL")/SHA256SUMS"
    if [ -f "$sums" ]; then
        expected=$(awk -v f="$(basename "$FROM_LOCAL")" '$2 == f || $2 == "*"f {print $1}' "$sums")
        [ -n "$expected" ] || die "$(basename "$FROM_LOCAL") not listed in $sums"
        actual=$(sha256_of "$ARCHIVE")
        [ "$actual" = "$expected" ] || die "SHA-256 mismatch for $FROM_LOCAL"
        info "checksum verified"
    else
        info "no SHA256SUMS next to the archive; skipping verification (local file)"
    fi
    # Version from the archive name when not given.
    base=$(basename "$FROM_LOCAL")
    if [ -z "$VERSION" ]; then
        VERSION=$(printf '%s' "$base" | sed -n 's/^xphage-\([0-9][^-]*\)-.*/\1/p')
    fi
else
    if [ -z "$VERSION" ]; then
        info "resolving latest release of $REPO"
        # /releases/latest redirects to /releases/tag/vX.Y.Z
        if command -v curl >/dev/null 2>&1; then
            url=$(curl -sSI "https://github.com/$REPO/releases/latest" \
                  | tr -d '\r' | awk 'tolower($1)=="location:"{print $2}')
        else
            die "need curl to resolve the latest release (or pass a version)"
        fi
        VERSION=$(printf '%s' "$url" | sed -n 's|.*/tag/v\{0,1\}||p')
        [ -n "$VERSION" ] || die "could not resolve latest version"
    fi
    ASSET="xphage-$VERSION-$TRIPLE.tar.gz"
    BASE="https://github.com/$REPO/releases/download/v$VERSION"
    info "downloading xphage $VERSION ($TRIPLE)"
    download "$BASE/$ASSET" "$TMP/$ASSET" \
        || die "download failed: $BASE/$ASSET (is v$VERSION released for $TRIPLE?)"
    download "$BASE/SHA256SUMS" "$TMP/SHA256SUMS" \
        || die "download failed: $BASE/SHA256SUMS"
    expected=$(awk -v f="$ASSET" '$2 == f || $2 == "*"f {print $1}' "$TMP/SHA256SUMS")
    [ -n "$expected" ] || die "$ASSET not listed in SHA256SUMS"
    actual=$(sha256_of "$TMP/$ASSET")
    [ "$actual" = "$expected" ] || die "SHA-256 mismatch for $ASSET (expected $expected, got $actual)"
    info "checksum verified"
    ARCHIVE="$TMP/$ASSET"
fi

[ -n "$VERSION" ] || die "could not determine version (pass it explicitly)"
info "installing xphage $VERSION"

mkdir -p "$TMP/extract"
# --no-same-owner: archives built on CI (root) must extract
# cleanly for unprivileged users.
tar --no-same-owner -xzf "$ARCHIVE" -C "$TMP/extract"
# Archive holds one top-level dir xphage-<version>-<triple>/
TREE=$(find "$TMP/extract" -mindepth 1 -maxdepth 1 -type d | head -1)
[ -n "$TREE" ] && [ -x "$TREE/bin/xphage" ] \
    || die "archive does not contain the expected release tree (bin/xphage)"

# Backends actually in this build, from the archive's BUILD-INFO.
BACKENDS=$(sed -n 's/^backends = "\(.*\)"/\1/p' "$TREE/BUILD-INFO" 2>/dev/null || true)
[ -n "$BACKENDS" ] || BACKENDS="transpiler,xil"
case ",$BACKENDS," in *,llvm,*) BUILD_KIND=llvm ;; *) BUILD_KIND=std ;; esac
COMMIT=$(sed -n 's/^commit = "\(.*\)"/\1/p' "$TREE/BUILD-INFO" 2>/dev/null || true)

TC="$XFORGE_HOME/toolchains/$VERSION"
if [ -e "$TC" ]; then
    die "toolchain $VERSION already installed at $TC (remove it first: xforge remove $VERSION)"
fi
mkdir -p "$TC/bin" "$XFORGE_HOME/bin"
cp -R "$TREE" "$TC/src"
# bin/xphage as a symlink into the tree, so exe-relative home
# resolution (<exe>/../) lands on src/ with library/ + xprt/.
ln -s ../src/bin/xphage "$TC/bin/xphage" 2>/dev/null \
    || cp "$TC/src/bin/xphage" "$TC/bin/xphage"

cat > "$TC/toolchain.toml" <<EOF
version = "$VERSION"
source = "https://github.com/$REPO/releases/download/v$VERSION/$(basename "$ARCHIVE")"
commit = "$COMMIT"
build = "$BUILD_KIND"
backends = "$BACKENDS"
llvm_root = ""
binary = "bin/xphage"
tree = "src"
installed = "$(date '+%Y-%m-%d %H:%M:%S')"
EOF

# Shim: only write ours if xforge hasn't generated one (xforge's
# shim additionally honours .xphage-version project pins).
if [ ! -e "$XFORGE_HOME/bin/xphage" ]; then
    cat > "$XFORGE_HOME/bin/xphage" <<'SHIM'
#!/bin/sh
# xphage shim (written by install.sh; xforge generates an
# equivalent pin-aware shim — either is fine).
XFORGE_HOME="${XFORGE_HOME:-$HOME/.xphage}"
ver=""
if [ -f "$XFORGE_HOME/current" ]; then
    ver=$(tr -d ' \t\r\n' < "$XFORGE_HOME/current")
fi
if [ -z "$ver" ]; then
    echo "error: no default xphage toolchain (run install.sh or xforge use <version>)" >&2
    exit 1
fi
TC="$XFORGE_HOME/toolchains/$ver"
if [ ! -x "$TC/bin/xphage" ]; then
    echo "error: toolchain $ver is not installed under $XFORGE_HOME/toolchains" >&2
    exit 1
fi
XPHAGE_HOME="$TC/src" exec "$TC/bin/xphage" "$@"
SHIM
    chmod +x "$XFORGE_HOME/bin/xphage"
fi

if [ "$SET_DEFAULT" = 1 ] || [ ! -f "$XFORGE_HOME/current" ]; then
    printf '%s\n' "$VERSION" > "$XFORGE_HOME/current"
    info "default toolchain set to '$VERSION'"
fi

# Verify the installed binary runs. Show the real error (e.g.
# the Android linker's "library not found") instead of hiding
# it — a bare "does not run" is undiagnosable from a report.
if ! ver_out=$("$TC/bin/xphage" --version 2>&1); then
    printf '%s\n' "$ver_out" >&2
    die "installed binary does not run: $TC/bin/xphage"
fi

echo ""
echo "  $VERSION installed - xphage $VERSION ($TRIPLE)"
echo "  backends: $BACKENDS"
echo ""
echo "XPhage is installed now. Great!"
echo ""
case ":$PATH:" in
    *":$XFORGE_HOME/bin:"*)
        echo "To get started, verify the installation:"
        ;;
    *)
        echo "To get started, add XPhage's bin directory to your PATH:"
        echo "  export PATH=\"$XFORGE_HOME/bin:\$PATH\""
        echo ""
        echo "Then verify the installation:"
        ;;
esac
echo "  xphage --version"
echo ""
echo "Note: compiling programs also needs a system C++ compiler"
echo "      (g++/clang++) for the final link — see RELEASING.md."
