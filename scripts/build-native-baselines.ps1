# Builds the native baseline that the benchmarks compare SLH-DSA with: the SPHINCS+ reference implementation with
# AVX2 (https://github.com/sphincs/sphincsplus, the code that PQClean and liboqs also ship), one DLL per parameter
# set, into artifacts\native. The benchmark program loads the DLLs from there when they exist.
#
# Like scripts\build-native-blst.ps1 of bls-net, it downloads the portable w64devkit compiler into
# artifacts\native-tools and changes nothing outside this repository.
#
# The reference implements SPHINCS+ of round 3.1, not FIPS 205: the signatures differ in a few bytes of encoding
# (the message prefix, the order of bits in the FORS indices), the amount of hashing is the same. So it is a fair
# baseline for speed and not a source of test vectors.
#
# -Arch is what gcc gets as -march: "native" (the default) lets the compiler use everything this processor has,
# AVX-512 included; "x86-64-v3" stops at AVX2, which is what a processor without AVX-512 would run. -Output names
# the folder under artifacts; the benchmark reads "native" unless the environment variable NETHERMIND_PQ_NATIVE names
# another one:
#
#     pwsh scripts\build-native-baselines.ps1 -Arch x86-64-v3 -Output native-avx2
param(
    [string]$W64DevkitVersion = "2.7.0",
    [string]$W64DevkitSha256 = "0ed4248d260d823c2fca5a71d6be8e6332d3c46fe15f92181fc01f3f1297be93",
    [string]$SphincsPlusCommit = "7ec789ace6874d875f4bb84cb61b81155398167e",
    [string]$Arch = "native",
    [string]$Output = "native"
)

$ErrorActionPreference = "Stop"

$repoRoot = Resolve-Path (Join-Path $PSScriptRoot "..")
$outputRoot = Join-Path $repoRoot "artifacts\$Output"
$toolsRoot = Join-Path $repoRoot "artifacts\native-tools"
$sourceRoot = Join-Path $repoRoot "artifacts\native-src"
$extractRoot = Join-Path $toolsRoot "extract"
$kitBin = Join-Path $extractRoot "w64devkit\bin"
$gcc = Join-Path $kitBin "gcc.exe"
New-Item -ItemType Directory -Force -Path $outputRoot, $toolsRoot, $sourceRoot | Out-Null

if (!(Test-Path -LiteralPath $gcc)) {
    $archiveName = "w64devkit-x64-$W64DevkitVersion.7z.exe"
    $archive = Join-Path $toolsRoot $archiveName
    if (!(Test-Path -LiteralPath $archive)) {
        Write-Host "Downloading $archiveName..."
        Invoke-WebRequest -Uri "https://github.com/skeeto/w64devkit/releases/download/v$W64DevkitVersion/$archiveName" -OutFile $archive
    }
    $actual = (Get-FileHash -LiteralPath $archive -Algorithm SHA256).Hash.ToLowerInvariant()
    if ($actual -ne $W64DevkitSha256) { throw "$archiveName has SHA-256 $actual, expected $W64DevkitSha256" }
    Write-Host "Extracting w64devkit..."
    New-Item -ItemType Directory -Force -Path $extractRoot | Out-Null
    & $archive -y "-o$extractRoot" | Out-Host
    if ($LASTEXITCODE -ne 0 -or !(Test-Path -LiteralPath $gcc)) { throw "w64devkit extraction failed" }
}

$sphincs = Join-Path $sourceRoot "sphincsplus-$SphincsPlusCommit"
if (!(Test-Path -LiteralPath (Join-Path $sphincs "sha2-avx2\sign.c"))) {
    $zip = Join-Path $sourceRoot "sphincsplus-$SphincsPlusCommit.zip"
    Write-Host "Downloading sphincsplus $SphincsPlusCommit..."
    Invoke-WebRequest -Uri "https://github.com/sphincs/sphincsplus/archive/$SphincsPlusCommit.zip" -OutFile $zip
    Expand-Archive -LiteralPath $zip -DestinationPath $sourceRoot -Force
}

# The repository keeps the files that the AVX2 code shares with the plain code as symbolic links. A zip archive
# unpacks each of them as a small text file that holds the path of its target; put a copy of the target there.
foreach ($folder in "sha2-avx2", "shake-avx2") {
    Get-ChildItem -LiteralPath (Join-Path $sphincs $folder) -Recurse -File | Where-Object { $_.Length -lt 200 } | ForEach-Object {
        $text = [System.IO.File]::ReadAllText($_.FullName)
        if ($text -match '^\.\./[\w./-]+$') {
            $target = Join-Path $_.DirectoryName $text
            if (Test-Path -LiteralPath $target -PathType Leaf) { Copy-Item -LiteralPath $target -Destination $_.FullName -Force }
        }
    }
}

# The reference reads /dev/urandom; on Windows the randomness comes from the system generator instead.
$random = Join-Path $outputRoot "randombytes_windows.c"
Set-Content -LiteralPath $random -Encoding ascii -Value @'
#include <windows.h>
#include <bcrypt.h>
#include <stdlib.h>
void randombytes(unsigned char *x, unsigned long long xlen)
{
    if (BCryptGenRandom(NULL, x, (ULONG)xlen, BCRYPT_USE_SYSTEM_PREFERRED_RNG) != 0) abort();
}
'@

$families = @{
    "sha2"  = @{ Folder = "sha2-avx2"; Sources = @("hash_sha2.c", "hash_sha2x8.c", "thash_sha2_simple.c", "thash_sha2_simplex8.c", "sha2.c", "sha256x8.c", "sha512x4.c", "sha256avx.c", "address.c", "merkle.c", "wots.c", "utils.c", "utilsx8.c", "fors.c", "sign.c") }
    "shake" = @{ Folder = "shake-avx2"; Sources = @("hash_shake.c", "hash_shakex4.c", "thash_shake_simple.c", "thash_shake_simplex4.c", "address.c", "merkle.c", "wots.c", "utils.c", "utilsx4.c", "fors.c", "sign.c", "fips202.c", "fips202x4.c", "keccak4x/KeccakP-1600-times4-SIMD256.c") }
}

$previousPath = $env:PATH
$env:PATH = "$kitBin;$env:PATH"
try {
    foreach ($family in "sha2", "shake") {
        $folder = Join-Path $sphincs $families[$family].Folder
        $sources = $families[$family].Sources | ForEach-Object { Join-Path $folder $_ }
        foreach ($size in "128", "192", "256") {
            foreach ($kind in "s", "f") {
                $name = "sphincs-$family-$size$kind"
                $dll = Join-Path $outputRoot "$name-simple-avx2.dll"
                Write-Host "Building $name..."
                # No -flto: the functions that the benchmark calls must stay visible in the DLL.
                & $gcc -O3 -std=gnu99 "-march=$Arch" -mtune=native -fomit-frame-pointer "-DPARAMS=$name" "-I$folder" -shared -o $dll @sources $random -lbcrypt
                if ($LASTEXITCODE -ne 0) { throw "gcc failed for $name" }
            }
        }
    }
    Get-ChildItem -LiteralPath $outputRoot -Filter "*.dll"
}
finally {
    $env:PATH = $previousPath
}
