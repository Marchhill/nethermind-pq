/* Times the Keccak-f[1600] permutation of eight states in AVX-512 registers of the eXtended Keccak Code Package
   (github.com/XKCP/XKCP, lib/low/KeccakP-1600-times8/AVX512), the code of the Keccak team, as the native measure
   for this library's eight-state kernel. Built and run by scripts/build-native-references.ps1; prints
   "operation,microseconds" lines. */
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <windows.h>
#include "KeccakP-1600-times8-AVX512.h"

static double now(void)
{
    LARGE_INTEGER t, f;
    QueryPerformanceCounter(&t);
    QueryPerformanceFrequency(&f);
    return (double)t.QuadPart * 1e6 / (double)f.QuadPart;
}

int main(void)
{
    static __attribute__((aligned(64))) KeccakP1600times8_SIMD512_states states;
    uint64_t *lanes = (uint64_t *)&states, check = 0;
    for (int i = 0; i < 200; i++) lanes[i] = 0x9E3779B97F4A7C15ULL * (uint64_t)(i + 1);

    const int calls = 200000;
    double best = 1e300;
    for (int round = 0; round < 25; round++)
    {
        double start = now();
        for (int i = 0; i < calls; i++) KeccakP1600times8_AVX512_PermuteAll_24rounds(&states);
        double t = (now() - start) / calls;
        if (round >= 4 && t < best) best = t;
    }
    for (int i = 0; i < 200; i++) check ^= lanes[i];
    printf("Keccak-f[1600] eight states (XKCP AVX-512),%.4f\n", best);
    printf("# checksum %016llx\n", (unsigned long long)check);
    return 0;
}
