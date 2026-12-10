# ============================================================
# X-Phage compiler build script (Windows)
#
#   .\scripts\build.ps1              transpiler + XIL backends
#   .\scripts\build.ps1 -Llvm        + LLVM native backend
#   .\scripts\build.ps1 -Clean       wipe the build directory first
#   .\scripts\build.ps1 -Jobs 8      parallel jobs
#
# Binary: build\Release\xphage.exe (install: cmake --install build
#         --config Release)
#
# Why CMake + Visual Studio generator (not make/MinGW):
# the LLVM backend links the official llvmorg Windows tarball
# (clang+llvm-18.1.8-x86_64-pc-windows-msvc.tar.xz), which is
# built with MSVC. Linking those .lib files requires building
# this compiler with MSVC (cl.exe, matching CRT) — MinGW g++
# cannot link them reliably, and make is not native on Windows.
#
# Do NOT use the official LLVM installer or `choco install llvm`
# for the backend: that package is toolchain-only (no headers,
# no LLVMConfig.cmake, no import libraries) and cannot build
# against the LLVM C++ API. -Llvm below downloads the correct
# tarball and verifies its SHA-256.
#
# Prerequisites: Visual Studio 2022 (or Build Tools) with the
# C++ workload, CMake. MinGW g++ on PATH is additionally needed
# to LINK generated programs (the compiler currently invokes
# `g++` for that step — unverified on Windows, see RELEASING.md).
#
# NOTE: written to match CI (release.yml / ci.yml); not yet run
# on a real Windows machine.
# ============================================================
param(
    [switch]$Llvm,
    [switch]$Clean,
    [int]$Jobs = 0,
    [string]$LlvmDir = $env:LLVM_DIR
)
$ErrorActionPreference = "Stop"

$Root = Split-Path -Parent $PSScriptRoot
$BuildDir = Join-Path $Root "build"
if ($Jobs -le 0) { $Jobs = [Environment]::ProcessorCount }

function Info($msg)  { Write-Host "[xphage build] $msg" -ForegroundColor Cyan }
function Die($msg)   { Write-Host "[error] $msg" -ForegroundColor Red; exit 1 }

if (-not (Get-Command cmake -ErrorAction SilentlyContinue)) {
    Die "cmake not found (install Visual Studio 2022 with the C++ workload, or CMake standalone)"
}

# ── Locate / fetch LLVM 18 (only for -Llvm) ───────────────────
if ($Llvm -and -not $LlvmDir) {
    $cache = Join-Path $Root ".llvm"
    $existing = Get-ChildItem -Directory -Path $cache -Filter "clang+llvm-*" `
        -ErrorAction SilentlyContinue | Select-Object -First 1
    if ($existing) {
        $LlvmDir = Join-Path $existing.FullName "lib\cmake\llvm"
    } else {
        $url = "https://github.com/llvm/llvm-project/releases/download/llvmorg-18.1.8/clang+llvm-18.1.8-x86_64-pc-windows-msvc.tar.xz"
        $sha = "22c5907db053026cc2a8ff96d21c0f642a90d24d66c23c6d28ee7b1d572b82e8"
        Info "Downloading LLVM 18.1.8 (llvmorg tarball)..."
        New-Item -ItemType Directory -Force $cache | Out-Null
        $tarball = Join-Path $cache "llvm.tar.xz"
        # curl.exe + selective extract (headers, CMake package,
        # LLVM*.lib, llvm-config.exe only): a full extract of the
        # clang toolchain is extremely slow on Windows (AV scans
        # every file; it timed out CI at 48+ min, 2026-12-10).
        $sw = [System.Diagnostics.Stopwatch]::StartNew()
        curl.exe -fL --retry 3 -o $tarball $url
        if ($LASTEXITCODE -ne 0) { Die "LLVM tarball download failed (curl exit $LASTEXITCODE)" }
        Info "Download: $([math]::Round($sw.Elapsed.TotalSeconds))s"
        $actual = (Get-FileHash -Algorithm SHA256 $tarball).Hash.ToLower()
        if ($actual -ne $sha) { Die "LLVM tarball SHA-256 mismatch: $actual" }
        Info "Checksum verified; extracting (selective)..."
        $sw.Restart()
        $root = "clang+llvm-18.1.8-x86_64-pc-windows-msvc"
        tar -xf $tarball -C $cache "$root/include" "$root/lib/cmake" "$root/lib/LLVM*.lib" "$root/bin/llvm-config.exe"
        if ($LASTEXITCODE -ne 0) { Die "LLVM selective extract failed (tar exit $LASTEXITCODE)" }
        if (-not (Get-ChildItem (Join-Path $cache "$root/lib/LLVM*.lib") -ErrorAction SilentlyContinue)) {
            Info "No LLVM*.lib from wildcard pattern; extracting lib/ whole"
            tar -xf $tarball -C $cache "$root/lib"
            if ($LASTEXITCODE -ne 0) { Die "LLVM lib extract failed (tar exit $LASTEXITCODE)" }
        }
        Info "Extract: $([math]::Round($sw.Elapsed.TotalSeconds))s"
        $dir = Get-ChildItem -Directory -Path $cache -Filter "clang+llvm-*" |
            Select-Object -First 1
        if (-not $dir) { Die "LLVM extraction failed" }
        $LlvmDir = Join-Path $dir.FullName "lib\cmake\llvm"
    }
}
if ($Llvm) {
    if (-not (Test-Path (Join-Path $LlvmDir "LLVMConfig.cmake"))) {
        Die "LLVMConfig.cmake not found under $LlvmDir"
    }
    Info "LLVM 18: $LlvmDir"
}

if ($Clean -and (Test-Path $BuildDir)) {
    Info "Cleaning $BuildDir..."
    Remove-Item -Recurse -Force $BuildDir
}

# ── Configure + build (MSVC via Visual Studio generator) ──────
# Pick the newest installed Visual Studio: VS2022 preferred (what
# CI pins), VS2026 accepted (windows-latest moved to it in 2026;
# hardcoding "Visual Studio 17 2022" fails there with "could not
# find any instance of Visual Studio").
$VsGenerator = "Visual Studio 17 2022"
$vswhere = Join-Path ${env:ProgramFiles(x86)} "Microsoft Visual Studio\Installer\vswhere.exe"
if (Test-Path $vswhere) {
    $vsVersion = & $vswhere -latest -products * -requires Microsoft.VisualStudio.Component.VC.Tools.x86.x64 -property catalog_productLineVersion 2>$null
    if ($vsVersion -match '^2026') { $VsGenerator = "Visual Studio 18 2026" }
}
Info "CMake generator: $VsGenerator"
$cmakeArgs = @(
    "-S", $Root, "-B", $BuildDir,
    "-G", $VsGenerator, "-A", "x64",
    "-DENABLE_LLVM=$(if ($Llvm) { 'ON' } else { 'OFF' })"
)
if ($Llvm) { $cmakeArgs += "-DLLVM_DIR=$LlvmDir" }
Info "Configuring (LLVM=$(if ($Llvm) { 'ON' } else { 'OFF' }))..."
& cmake @cmakeArgs
if ($LASTEXITCODE -ne 0) { Die "cmake configure failed" }

Info "Building with $Jobs jobs..."
& cmake --build $BuildDir --config Release --parallel $Jobs
if ($LASTEXITCODE -ne 0) { Die "build failed" }

$Bin = Join-Path $BuildDir "Release\xphage.exe"
if (-not (Test-Path $Bin)) { Die "build finished but no binary at $Bin" }
Info "Build complete! Binary: $Bin"
& $Bin --version

# ── Smoke test (hard failure) ─────────────────────────────────
$smoke = Join-Path $env:TEMP "xphage-smoke-$PID"
New-Item -ItemType Directory -Force $smoke | Out-Null
try {
    Set-Content -Path (Join-Path $smoke "smoke.xp") -Value @(
        'beam "Hello from X-Phage v0.1.0"',
        'atom x: int = 42',
        'beam f"x = {x}"'
    )
    $env:XPHAGE_HOME = $Root
    Push-Location $smoke
    Info "Running smoke test..."
    & $Bin --backend=transpiler smoke.xp
    if ($LASTEXITCODE -ne 0) { Die "smoke test failed (transpiler backend)" }
    if ($Llvm) {
        & $Bin --backend=llvm smoke.xp
        if ($LASTEXITCODE -ne 0) { Die "smoke test failed (llvm backend)" }
    }
    Pop-Location
    Info "Smoke test passed"
} finally {
    Remove-Item -Recurse -Force $smoke -ErrorAction SilentlyContinue
}

Write-Host ""
Write-Host "To install:  cmake --install $BuildDir --config Release"
Write-Host "To use:      $Bin --version"
Write-Host ""
