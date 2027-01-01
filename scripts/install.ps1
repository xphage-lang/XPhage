# ============================================================
# XPhage installer for Windows (rustup-style; PowerShell
# companion to install.sh — same layout, same checks).
#
#   irm https://raw.githubusercontent.com/xphage-lang/XPhage/main/scripts/install.ps1 | iex
#   .\install.ps1 [-Version 0.1.1]
#   .\install.ps1 -FromLocal xphage-0.1.1-x86_64-pc-windows-gnu.zip
#
# Detects arch -> target triple, downloads the matching asset +
# SHA256SUMS from GitHub Releases (xphage-lang/XPhage), verifies
# SHA-256, installs into the xforge layout under
# $env:XFORGE_HOME (default $env:USERPROFILE\.xphage):
#   toolchains\<version>\src\          release tree
#   toolchains\<version>\bin\xphage.exe
#   toolchains\<version>\toolchain.toml
#   current                            pointer file
#   bin\xphage.cmd                     shim
#
# NOTE: written carefully but NOT executed in the Linux dev
# environment (no Windows available there). See RELEASING.md.
# ============================================================
param(
    [string]$Version = "",
    [string]$FromLocal = "",
    [switch]$NoDefault
)
$ErrorActionPreference = "Stop"

$Repo = "xphage-lang/XPhage"
$XforgeHome = if ($env:XFORGE_HOME) { $env:XFORGE_HOME }
              else { Join-Path $env:USERPROFILE ".xphage" }
$Version = $Version -replace '^v', ''

function Info($m) { Write-Host "info: $m" }
function Die($m)  { Write-Host "error: $m" -ForegroundColor Red; exit 1 }

# PROCESSOR_ARCHITEW6432 is set when a 32-bit/x64-emulated
# PowerShell runs on ARM64 Windows; check both so an emulated
# shell still installs the native ARM64 archive.
$IsArm = ($env:PROCESSOR_ARCHITECTURE -eq "ARM64") -or
         ($env:PROCESSOR_ARCHITEW6432 -eq "ARM64")
# x86_64 archive is MinGW/GCC-built (MSYS2 UCRT64) -> -gnu.
# ARM64 archive is clang/libc++-built (MSYS2 CLANGARM64; no
# GCC port exists for Windows ARM64) -> -gnullvm, the Rust
# spelling for that LLVM/MinGW ABI. Neither is -msvc.
$Triple = if ($IsArm) { "aarch64-pc-windows-gnullvm" }
          else        { "x86_64-pc-windows-gnu" }

Info "default host triple is $Triple"
$Tmp = Join-Path $env:TEMP "xphage-install-$PID"
New-Item -ItemType Directory -Force -Path $Tmp | Out-Null

try {
    if ($FromLocal) {
        if (-not (Test-Path $FromLocal)) { Die "no such file: $FromLocal" }
        $Archive = Join-Path $Tmp (Split-Path -Leaf $FromLocal)
        Copy-Item $FromLocal $Archive
        $sums = Join-Path (Split-Path -Parent (Resolve-Path $FromLocal)) "SHA256SUMS"
        if (Test-Path $sums) {
            $name = Split-Path -Leaf $FromLocal
            $line = Get-Content $sums | Where-Object { $_ -match "\s\*?$([regex]::Escape($name))$" } | Select-Object -First 1
            if (-not $line) { Die "$name not listed in $sums" }
            $expected = ($line -split '\s+')[0].ToLower()
            $actual = (Get-FileHash -Algorithm SHA256 $Archive).Hash.ToLower()
            if ($actual -ne $expected) { Die "SHA-256 mismatch for $FromLocal" }
            Info "checksum verified"
        } else {
            Info "no SHA256SUMS next to the archive; skipping verification (local file)"
        }
        if (-not $Version -and (Split-Path -Leaf $FromLocal) -match '^xphage-([0-9][^-]*)-') {
            $Version = $Matches[1]
        }
    } else {
        if (-not $Version) {
            Info "resolving latest release of $Repo"
            $rel = Invoke-RestMethod -Uri "https://api.github.com/repos/$Repo/releases/latest" `
                -Headers @{ Accept = "application/vnd.github+json" }
            $Version = $rel.tag_name -replace '^v', ''
            if (-not $Version) { Die "could not resolve latest version" }
        }
        $Asset = "xphage-$Version-$Triple.zip"
        $Base = "https://github.com/$Repo/releases/download/v$Version"
        Info "downloading xphage $Version ($Triple)"
        Invoke-WebRequest -Uri "$Base/$Asset" -OutFile (Join-Path $Tmp $Asset)
        Invoke-WebRequest -Uri "$Base/SHA256SUMS" -OutFile (Join-Path $Tmp "SHA256SUMS")
        $line = Get-Content (Join-Path $Tmp "SHA256SUMS") |
            Where-Object { $_ -match "\s\*?$([regex]::Escape($Asset))$" } | Select-Object -First 1
        if (-not $line) { Die "$Asset not listed in SHA256SUMS" }
        $expected = ($line -split '\s+')[0].ToLower()
        $Archive = Join-Path $Tmp $Asset
        $actual = (Get-FileHash -Algorithm SHA256 $Archive).Hash.ToLower()
        if ($actual -ne $expected) { Die "SHA-256 mismatch for $Asset" }
        Info "checksum verified"
    }

    if (-not $Version) { Die "could not determine version (pass -Version)" }
    Info "installing xphage $Version"

    $Extract = Join-Path $Tmp "extract"
    Expand-Archive -Path $Archive -DestinationPath $Extract
    $Tree = Get-ChildItem $Extract -Directory | Select-Object -First 1
    if (-not $Tree -or -not (Test-Path (Join-Path $Tree.FullName "bin\xphage.exe"))) {
        Die "archive does not contain the expected release tree (bin\xphage.exe)"
    }

    $Backends = "transpiler,xil"; $Commit = ""
    $infoFile = Join-Path $Tree.FullName "BUILD-INFO"
    if (Test-Path $infoFile) {
        foreach ($l in Get-Content $infoFile) {
            if ($l -match '^backends = "(.*)"') { $Backends = $Matches[1] }
            if ($l -match '^commit = "(.*)"')   { $Commit = $Matches[1] }
        }
    }
    $BuildKind = if (",$Backends," -match ',llvm,') { "llvm" } else { "std" }

    $Tc = Join-Path $XforgeHome "toolchains\$Version"
    if (Test-Path $Tc) {
        Die "toolchain $Version already installed at $Tc (remove it first: xforge remove $Version)"
    }
    New-Item -ItemType Directory -Force -Path (Join-Path $Tc "bin") | Out-Null
    New-Item -ItemType Directory -Force -Path (Join-Path $XforgeHome "bin") | Out-Null
    Copy-Item -Recurse $Tree.FullName (Join-Path $Tc "src")
    # Copy (not symlink: unprivileged symlinks are unreliable on
    # Windows). The shim sets XPHAGE_HOME, so home resolution
    # does not depend on the exe location.
    Copy-Item (Join-Path $Tc "src\bin\xphage.exe") (Join-Path $Tc "bin\xphage.exe")
    # The exe needs its bundled MSYS2 runtime DLLs (libLLVM-*.dll
    # etc.) next to it — copy them alongside, or the toolchain
    # bin copy will not start on a machine without MSYS2.
    Get-ChildItem (Join-Path $Tc "src\bin\*.dll") -ErrorAction SilentlyContinue |
        ForEach-Object { Copy-Item $_.FullName (Join-Path $Tc "bin\$($_.Name)") }

    $stamp = Get-Date -Format "yyyy-MM-dd HH:mm:ss"
    @(
        "version = `"$Version`""
        "source = `"https://github.com/$Repo/releases/download/v$Version/$(Split-Path -Leaf $Archive)`""
        "commit = `"$Commit`""
        "build = `"$BuildKind`""
        "backends = `"$Backends`""
        'llvm_root = ""'
        'binary = "bin/xphage.exe"'
        'tree = "src"'
        "installed = `"$stamp`""
    ) | Set-Content -Encoding ascii (Join-Path $Tc "toolchain.toml")

    $shim = Join-Path $XforgeHome "bin\xphage.cmd"
    if (-not (Test-Path $shim)) {
        @(
            '@echo off'
            'rem xphage shim (written by install.ps1)'
            'if not defined XFORGE_HOME set "XFORGE_HOME=%USERPROFILE%\.xphage"'
            'set /p VER=<"%XFORGE_HOME%\current"'
            'set "XPHAGE_HOME=%XFORGE_HOME%\toolchains\%VER%\src"'
            '"%XFORGE_HOME%\toolchains\%VER%\bin\xphage.exe" %*'
        ) | Set-Content -Encoding ascii $shim
    }

    $currentFile = Join-Path $XforgeHome "current"
    if (-not $NoDefault -or -not (Test-Path $currentFile)) {
        Set-Content -Encoding ascii $currentFile $Version
        Info "default toolchain set to '$Version'"
    }

    & (Join-Path $Tc "bin\xphage.exe") --version | Out-Null
    if ($LASTEXITCODE -ne 0) { Die "installed binary does not run" }

    Write-Host ""
    Write-Host "  $Version installed - xphage $Version ($Triple)"
    Write-Host "  backends: $Backends"
    Write-Host ""
    Write-Host "XPhage is installed now. Great!"
    Write-Host ""
    if (($env:PATH -split ';') -contains "$XforgeHome\bin") {
        Write-Host "To get started, verify the installation:"
    } else {
        Write-Host "To get started, add XPhage's bin directory to your PATH:"
        Write-Host "  $XforgeHome\bin"
        Write-Host ""
        Write-Host "Then verify the installation:"
    }
    Write-Host "  xphage --version"
    Write-Host ""
    Write-Host "Note: compiling programs also needs MSYS2 g++ on PATH"
    Write-Host "      for the final link (not yet verified on Windows)"
    Write-Host "      - see RELEASING.md."
}
finally {
    Remove-Item -Recurse -Force $Tmp -ErrorAction SilentlyContinue
}
