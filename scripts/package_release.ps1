# ============================================================
# X-Phage release packaging for Windows (PowerShell companion
# to package_release.sh; same layout, same naming).
#
# Produces xphage-<version>-<triple>.zip (x86_64-pc-windows-gnu
# on x86_64, aarch64-pc-windows-gnullvm on ARM64 — the default
# -Triple follows the host arch) with a single top-level
# directory containing:
#   bin\xphage.exe + bin\*.dll (bundled MSYS2 runtime DLLs,
#   incl. libLLVM-<major>.dll)  library\  xprt\libxprt.a
#   xprt\xprt.h
#   include\  LICENSE  README.md  VERSION  BUILD-INFO
#
# Usage:
#   .\scripts\package_release.ps1 [-Version V] [-Triple T]
#       [-StagedDir DIR] [-Backends LIST] [-Out DIR]
# -StagedDir is the output of `cmake --install build --prefix DIR`
# (the release layout). BUILD-INFO records the backends that
# were actually built — never claim LLVM when it wasn't.
#
# NOTE: written carefully but not executed in the Linux dev
# environment; exercised by the release workflow on
# windows-2022 / windows-11-arm. See RELEASING.md.
# ============================================================
param(
    [string]$Version = "",
    [string]$Triple = "",  # default: host arch (see below)
    [string]$StagedDir = "",
    [string]$Backends = "transpiler,xil",
    [string]$Out = "dist"
)
$ErrorActionPreference = "Stop"

$Root = Split-Path -Parent $PSScriptRoot
Set-Location $Root
if (-not $Version) { $Version = (Get-Content VERSION -Raw).Trim() }
if (-not $Triple) {
    $IsArm = ($env:PROCESSOR_ARCHITECTURE -eq "ARM64") -or
             ($env:PROCESSOR_ARCHITEW6432 -eq "ARM64")
    $Triple = if ($IsArm) { "aarch64-pc-windows-gnullvm" }
              else        { "x86_64-pc-windows-gnu" }
}
$Name = "xphage-$Version-$Triple"

if (-not $StagedDir) { throw "pass -StagedDir (cmake --install output)" }
if (-not (Test-Path "$StagedDir\bin\xphage.exe")) {
    throw "no bin\xphage.exe under $StagedDir"
}

New-Item -ItemType Directory -Force -Path $Out | Out-Null
$Out = (Resolve-Path $Out).Path
$StageParent = Join-Path $env:TEMP "xphage-pkg-$PID"
$Stage = Join-Path $StageParent $Name
New-Item -ItemType Directory -Force -Path $Stage | Out-Null
Copy-Item -Recurse -Force "$StagedDir\*" $Stage

$info = @(
    'name = "xphage"'
    "version = `"$Version`""
    "target = `"$Triple`""
    "backends = `"$Backends`""
)
$commit = git rev-parse HEAD 2>$null
if ($LASTEXITCODE -eq 0 -and $commit) { $info += "commit = `"$commit`"" }
$info | Set-Content -Encoding ascii (Join-Path $Stage "BUILD-INFO")

$Archive = Join-Path $Out "$Name.zip"
if (Test-Path $Archive) { Remove-Item $Archive }
Compress-Archive -Path $Stage -DestinationPath $Archive
Remove-Item -Recurse -Force $StageParent

Write-Host "packaged: $Archive"
Write-Host "backends: $Backends"
$hash = (Get-FileHash -Algorithm SHA256 $Archive).Hash.ToLower()
Write-Host "$hash  $Name.zip"
