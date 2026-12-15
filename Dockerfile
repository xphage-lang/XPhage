# ============================================================
# XPhage compiler image
#
# Multi-stage: build with LLVM 18 on Ubuntu 24.04, then ship
# only the self-contained release tree (bin/xphage + library/
# stdlib source + xprt/libxprt.a runtime binary) plus a C++
# toolchain — produced programs link with the system C++
# compiler, the same prerequisite as a release tarball
# (see RELEASING.md, "the linker reality").
#
# Build:
#   docker build -t xphage:0.3.1 .
#   docker build --build-arg XPHAGE_VERSION=0.3.1 -t xphage:0.3.1 .
#   (XPHAGE_VERSION must match the VERSION file or the build fails)
#
# Run:
#   docker run --rm xphage:0.3.1 --version
#   docker run --rm -v "$PWD":/workspace xphage:0.3.1 /workspace/main.xp
#   docker run --rm -it -v "$PWD":/workspace xphage:0.3.1 repl
# ============================================================

# ── Build stage ───────────────────────────────────────────────
FROM ubuntu:24.04 AS build

ENV DEBIAN_FRONTEND=noninteractive

# LLVM 18 from the Ubuntu archive (llvm-18-dev lays out as
# /usr/include/llvm-18 + /usr/lib/llvm-18, i.e. LLVM_ROOT=/usr).
# The -dev packages cover the Makefile's LLVM link line
# (-lz -lffi and the zstd/xml2/tinfo runtime objects).
RUN for i in 1 2 3; do \
        apt-get -o Acquire::Retries=3 update && break; \
        [ "$i" = 3 ] && exit 1; \
        rm -rf /var/lib/apt/lists/*; sleep 20; \
    done \
    && apt-get install -y --no-install-recommends \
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

ARG XPHAGE_VERSION=0.3.1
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
    && printf '%s\n' \
        '~link "regex"' \
        '~link "datetime"' \
        '~link "task"' \
        'pulse main() {' \
        '    probe regex_compile("[0-9]+") {' \
        '        diverge Result.Ok(re) -> {' \
        '            probe regex_find(re, "abc42") {' \
        '                diverge Option.Some(m) -> beam m.text' \
        '                diverge Option.None -> beam "no match"' \
        '            }' \
        '        }' \
        '        diverge Result.Err(e) -> beam e' \
        '    }' \
        '    probe datetime_parse_iso8601("2024-04-05T12:34:56Z") {' \
        '        diverge Result.Ok(dt) -> beam datetime_format_iso8601(dt)' \
        '        diverge Result.Err(e) -> beam e' \
        '    }' \
        '    atom g = echo_spawn(|| -> int { return 42 })' \
        '    beam echo_wait(g)' \
        '    echo_free(g)' \
        '}' > features.xp \
    && /stage/opt/xphage/bin/xphage --version \
    && for be in transpiler xil llvm; do \
         echo "== backend: $be"; \
         /stage/opt/xphage/bin/xphage --backend=$be smoke.xp || exit 1; \
         /stage/opt/xphage/bin/xphage --backend=$be features.xp || exit 1; \
       done \
    && case "$(uname -m)" in \
         x86_64|aarch64) \
           echo "== backend: lysogen ($(uname -m))"; \
           printf '%s\n' 'pulse main() { beam 6 * 7 }' > native.xp; \
           /stage/opt/xphage/bin/xphage --backend=lysogen native.xp || exit 1; \
           /stage/opt/xphage/bin/xphage --backend=lysogen features.xp || exit 1 ;; \
         *) \
           echo "== backend: lysogen SKIPPED (x86_64/AArch64 only; this image is $(uname -m))" ;; \
       esac

# ── Runtime stage ─────────────────────────────────────────────
FROM ubuntu:24.04

ARG XPHAGE_VERSION=0.3.1
LABEL org.opencontainers.image.title="XPhage"
LABEL org.opencontainers.image.description="XPhage compiler (transpiler, XIL, Lysogen and LLVM backends) with standard library"
LABEL org.opencontainers.image.version="${XPHAGE_VERSION}"
LABEL org.opencontainers.image.licenses="AGPL-3.0"
LABEL org.opencontainers.image.source="https://github.com/xphage-lang/XPhage"

ENV DEBIAN_FRONTEND=noninteractive

# g++ is required at RUN time: generated programs finish their
# link with the system C++ compiler (the lysogen backend
# links with cc instead, which g++ pulls in). The libraries
# cover the compiler binary's own dynamic dependencies (LLVM
# is static) plus libssl3t64: the crypt module and TLS load
# OpenSSL at runtime, so without it they panic loudly naming
# the missing library.
RUN for i in 1 2 3; do \
        apt-get -o Acquire::Retries=3 update && break; \
        [ "$i" = 3 ] && exit 1; \
        rm -rf /var/lib/apt/lists/*; sleep 20; \
    done \
    && apt-get install -y --no-install-recommends \
        g++ \
        zlib1g \
        libzstd1 \
        libtinfo6 \
        libssl3t64 \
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
