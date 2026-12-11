# ============================================================
# X-Phage compiler build script (Windows, MSYS2)
#
#   .\scripts\build.ps1              transpiler + XIL + LLVM
#   .\scripts\build.ps1 -NoLlvm      transpiler + XIL only
#   .\scripts\build.ps1 -Clean       wipe the build directory first
#   .\scripts\build.ps1 -Jobs 8      parallel jobs
#   .\scripts\build.ps1 -InstallDeps pacman-install the packages
#
# Binary: build\xphage.exe (runtime DLLs copied next to it, so
# it also runs from PowerShell with no MSYS2 on PATH).
# Install tree: stage\ (bin\xphage.exe + DLLs, library\, xprt\).
#
# Why MSYS2/MinGW (not MSVC + the llvmorg tarball): the
# official Windows LLVM installer / `choco install llvm` is
# toolchain-only (no headers, no LLVMConfig.cmake, no import
# libraries) and cannot build our LLVM backend. The llvmorg
# MSVC tarball can, but downloading + extracting it took
# 20-48 minutes in CI and timed out repeatedly (2026-12-10).
# MSYS2's mingw-w64-ucrt-x86_64-llvm pacman package ships headers +
# lib/cmake/llvm + libLLVM-<major>.dll.a as a small package
# (LLVM 23.1.7 as of 2026-12-10, a backend-verified version;
# CMake rejects LLVM outside 16-23 loudly). Compiler, xprt
# and generated programs are then all MinGW-built — one
# toolchain, matching the compiler's hardcoded `g++` link
# step — so the x86_64 target triple is x86_64-pc-windows-gnu.
# On Windows ARM64 the same script uses the CLANGARM64
# environment instead (clang + libc++; no GCC port exists for
# Windows ARM64, gcc-compat supplies gcc/g++ wrappers) and the
# triple is aarch64-pc-windows-gnullvm. CI (ci.yml /
# release.yml) builds exactly this way via msys2/setup-msys2
# on windows-2022 / windows-11-arm.
#
# Prerequisites: MSYS2 (https://www.msys2.org) at C:\msys64
# (or set $env:MSYS2_ROOT), with packages:
#   x86_64: pacman -S mingw-w64-ucrt-x86_64-llvm mingw-w64-ucrt-x86_64-gcc `
#             mingw-w64-ucrt-x86_64-cmake mingw-w64-ucrt-x86_64-ninja
#   ARM64:  pacman -S mingw-w64-clang-aarch64-llvm `
#             mingw-w64-clang-aarch64-clang `
#             mingw-w64-clang-aarch64-gcc-compat `
#             mingw-w64-clang-aarch64-cmake `
#             mingw-w64-clang-aarch64-ninja
# (-InstallDeps runs that for you.) MSYS2 g++ on PATH is also
# what links generated programs at run time.
#
# NOTE: written to match CI; not yet run on a real Windows
# machine — the first green CI run is the verification.
# ============================================================
param(
    [switch]$NoLlvm,
    [switch]$Clean,
    [switch]$InstallDeps,
    [int]$Jobs = 0,
    [string]$Msys2Root = $(if ($env:MSYS2_ROOT) { $env:MSYS2_ROOT } else { "C:\msys64" })
)
$ErrorActionPreference = "Stop"

$Root = Split-Path -Parent $PSScriptRoot
$BuildDir = Join-Path $Root "build"
# Host arch selects the MSYS2 environment (PROCESSOR_ARCHITEW6432
# covers an x64-emulated PowerShell on ARM64 Windows).
$IsArm = ($env:PROCESSOR_ARCHITECTURE -eq "ARM64") -or
         ($env:PROCESSOR_ARCHITEW6432 -eq "ARM64")
$Msystem   = if ($IsArm) { "CLANGARM64" } else { "UCRT64" }
$Prefix    = if ($IsArm) { "/clangarm64" } else { "/ucrt64" }
$PrefixDir = $Prefix.TrimStart('/')
$PkgPrefix = if ($IsArm) { "mingw-w64-clang-aarch64" } else { "mingw-w64-ucrt-x86_64" }
$Packages  = if ($IsArm) { "$PkgPrefix-llvm $PkgPrefix-clang $PkgPrefix-gcc-compat $PkgPrefix-cmake $PkgPrefix-ninja" }
             else        { "$PkgPrefix-llvm $PkgPrefix-gcc $PkgPrefix-cmake $PkgPrefix-ninja" }
if ($Jobs -le 0) { $Jobs = [Environment]::ProcessorCount }

function Info($msg)  { Write-Host "[xphage build] $msg" -ForegroundColor Cyan }
function Die($msg)   { Write-Host "[error] $msg" -ForegroundColor Red; exit 1 }

$Bash = Join-Path $Msys2Root "usr\bin\bash.exe"
if (-not (Test-Path $Bash)) {
    Die "MSYS2 not found at $Msys2Root (install from https://www.msys2.org, or set MSYS2_ROOT)"
}

# Run a command in the host arch's MSYS2 environment
# (UCRT64 /ucrt64 on x86_64, CLANGARM64 /clangarm64 on
# ARM64), from the repo root. CHERE_INVOKING keeps bash in
# the current directory; MSYSTEM selects the prefix.
function Invoke-Msys2($cmd) {
    $env:MSYSTEM = $Msystem
    $env:CHERE_INVOKING = "1"
    Push-Location $Root
    try {
        & $Bash -lc $cmd
        if ($LASTEXITCODE -ne 0) { Die "MSYS2 command failed (exit $LASTEXITCODE): $cmd" }
    } finally { Pop-Location }
}

if ($InstallDeps) {
    Info "Installing $Msystem packages via pacman..."
    Invoke-Msys2 "pacman -S --noconfirm --needed $Packages"
}

# Fail early and clearly if the toolchain is missing, rather
# than with a cryptic CMake error.
Invoke-Msys2 "command -v g++ >/dev/null && command -v cmake >/dev/null && command -v ninja >/dev/null || { echo '$Msystem toolchain incomplete; run: pacman -S $Packages (or re-run with -InstallDeps)'; exit 1; }"
if (-not $NoLlvm) {
    Invoke-Msys2 "test -f $Prefix/lib/cmake/llvm/LLVMConfig.cmake || { echo 'MSYS2 LLVM not installed; run: pacman -S $PkgPrefix-llvm (or re-run with -InstallDeps, or build -NoLlvm)'; exit 1; }"
    Invoke-Msys2 "$Prefix/bin/llvm-config.exe --version"
}

if ($Clean -and (Test-Path $BuildDir)) {
    Info "Cleaning $BuildDir..."
    Remove-Item -Recurse -Force $BuildDir
}

$LlvmFlag = if ($NoLlvm) { "OFF" } else { "ON" }
Info "Configuring (LLVM=$LlvmFlag, $Msystem g++ + Ninja)..."
Invoke-Msys2 "cmake -B build -G Ninja -DCMAKE_BUILD_TYPE=Release -DCMAKE_PREFIX_PATH=$Prefix -DENABLE_LLVM=$LlvmFlag -DLLVM_DIR=$Prefix/lib/cmake/llvm"
Info "Building with $Jobs jobs..."
Invoke-Msys2 "cmake --build build --parallel $Jobs"

# Bundle the MSYS2 runtime DLLs the exe depends on (MSYS2 LLVM
# is a shared libLLVM-<major>.dll) next to the exe, so it runs
# outside the MSYS2 shell too — same as the release archive.
Invoke-Msys2 "ldd build/xphage.exe | awk '/\/$PrefixDir\/bin\// {print `$3}' | sort -u | while read -r dll; do cp -v `"`$dll`" build/; done"

$Bin = Join-Path $BuildDir "xphage.exe"
if (-not (Test-Path $Bin)) { Die "build finished but no binary at $Bin" }
Info "Build complete! Binary: $Bin"
& $Bin --version
if ($LASTEXITCODE -ne 0) { Die "built binary does not run outside MSYS2 (missing bundled DLL?)" }

# ── Smoke test (hard failure) ─────────────────────────────────
# Stage the release layout and smoke from there, so library/
# and the MSYS2-built xprt/libxprt.a resolve as shipped (the
# source tree's xprt/libxprt.a is a Linux archive).
Invoke-Msys2 "cmake --install build --prefix `"`$PWD/stage`" && ldd stage/bin/xphage.exe | awk '/\/$PrefixDir\/bin\// {print `$3}' | sort -u | while read -r dll; do cp `"`$dll`" stage/bin/; done"
$smoke = Join-Path $env:TEMP "xphage-smoke-$PID"
New-Item -ItemType Directory -Force $smoke | Out-Null
try {
    Set-Content -Path (Join-Path $smoke "smoke.xp") -Value @(
        'beam "Hello from X-Phage v0.1.1"',
        'atom x: int = 42',
        'beam f"x = {x}"'
    )
    $env:XPHAGE_HOME = Join-Path $Root "stage"
    # Generated programs link via MSYS2 g++: put it on PATH.
    $env:PATH = "$Msys2Root\$PrefixDir\bin;$env:PATH"
    $StageBin = Join-Path $Root "stage\bin\xphage.exe"
    Push-Location $smoke
    Info "Running smoke test..."
    & $StageBin --backend=transpiler smoke.xp
    if ($LASTEXITCODE -ne 0) { Die "smoke test failed (transpiler backend)" }
    if (-not $NoLlvm) {
        & $StageBin --backend=llvm smoke.xp
        if ($LASTEXITCODE -ne 0) { Die "smoke test failed (llvm backend)" }
    }
    Pop-Location
    Info "Smoke test passed"
} finally {
    Remove-Item -Recurse -Force $smoke -ErrorAction SilentlyContinue
}

Write-Host ""
Write-Host "To use:      $Bin --version"
Write-Host "Release tree: $Root\stage (bin\xphage.exe + DLLs, library\, xprt\)"
Write-Host ""
