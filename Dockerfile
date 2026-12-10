# ============================================================
# X-Phage compiler image
#
# Multi-stage: build with LLVM 18 on Ubuntu 24.04, then ship
# only the self-contained release tree (bin/xphage + library/
# stdlib source + xprt/libxprt.a runtime binary) plus a C++
# toolchain — produced programs link with the system C++
# compiler, the same prerequisite as a release tarball
# (see RELEASING.md, "the linker reality").
#
# Build:
#   docker build -t xphage:0.1.0 .
#   docker build --build-arg XPHAGE_VERSION=0.1.0 -t xphage:0.1.0 .
#   (XPHAGE_VERSION must match the VERSION file or the build fails)
#
# Run:
#   docker run --rm xphage:0.1.0 --version
#   docker run --rm -v "$PWD":/workspace xphage:0.1.0 /workspace/main.xp
#   docker run --rm -it -v "$PWD":/workspace xphage:0.1.0 repl
# ============================================================

# ── Build stage ───────────────────────────────────────────────
FROM ubuntu:24.04 AS build

ENV DEBIAN_FRONTEND=noninteractive

# LLVM 18 from the Ubuntu archive (llvm-18-dev lays out as
# /usr/include/llvm-18 + /usr/lib/llvm-18, i.e. LLVM_ROOT=/usr).
# The -dev packages cover the Makefile's LLVM link line
# (-lz -lffi and the zstd/xml2/tinfo runtime objects).
RUN apt-get update && apt-get install -y --no-install-recommends \
        build-essential \
        llvm-18-dev \
        zlib1g-dev \
        libffi-dev \
        libzstd-dev \
        libxml2-dev \
        libncurses-dev \
    && rm -rf /var/lib/apt/lists/*

WORKDIR /src
COPY . .

ARG XPHAGE_VERSION=0.1.0
RUN test "$(cat VERSION)" = "$XPHAGE_VERSION" || { \
        echo "error: XPHAGE_VERSION=$XPHAGE_VERSION does not match VERSION file ($(cat VERSION))" >&2; \
        exit 1; }

# Build the LLVM-backend compiler + runtime archive, then stage
# the release tree exactly as `make install` lays it out.
RUN make LLVM=1 LLVM_ROOT=/usr -j"$(nproc)" \
    && make xprt \
    && make LLVM=1 LLVM_ROOT=/usr install DESTDIR=/stage PREFIX=/opt/xphage

# Smoke-test the staged tree before it ships: foreign cwd, no
# XPHAGE_HOME — the binary must find library/ + xprt/ relative
# to itself, on every backend.
RUN mkdir -p /tmp/smoke && cd /tmp/smoke \
    && printf '%s\n' \
        '~link "json"' \
        'pulse main() {' \
        '    probe json_parse("{\"a\":1}") {' \
        '        diverge Result.Ok(j) -> beam json_stringify(j)' \
        '        diverge Result.Err(e) -> beam "parse error"' \
        '    }' \
        '}' > smoke.xp \
    && /stage/opt/xphage/bin/xphage --version \
    && for be in transpiler xil llvm; do \
         echo "== backend: $be"; \
         /stage/opt/xphage/bin/xphage --backend=$be smoke.xp || exit 1; \
       done

# ── Runtime stage ─────────────────────────────────────────────
FROM ubuntu:24.04

ARG XPHAGE_VERSION=0.1.0
LABEL org.opencontainers.image.title="X-Phage"
LABEL org.opencontainers.image.description="X-Phage compiler (transpiler, XIL and LLVM backends) with standard library"
LABEL org.opencontainers.image.version="${XPHAGE_VERSION}"
LABEL org.opencontainers.image.licenses="AGPL-3.0"
LABEL org.opencontainers.image.source="https://github.com/xphage-lang/XPhage"

ENV DEBIAN_FRONTEND=noninteractive

# g++ is required at RUN time: generated programs finish their
# link with the system C++ compiler. The libraries cover the
# compiler binary's own dynamic dependencies (LLVM is static).
RUN apt-get update && apt-get install -y --no-install-recommends \
        g++ \
        zlib1g \
        libzstd1 \
        libtinfo6 \
        ca-certificates \
    && rm -rf /var/lib/apt/lists/*

COPY --from=build /stage/opt/xphage /opt/xphage

# Non-root user; /workspace is the mount point for user code.
RUN useradd --create-home --shell /bin/bash xphage \
    && mkdir -p /workspace \
    && chown xphage:xphage /workspace
USER xphage
WORKDIR /workspace

# The binary resolves library/ + xprt/ relative to itself
# (/opt/xphage/bin/../), so no XPHAGE_HOME is needed.
ENTRYPOINT ["/opt/xphage/bin/xphage"]
CMD ["--version"]
