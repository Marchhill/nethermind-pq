/* Times the LMS and HSS reference implementation of the authors of RFC 8554 (github.com/cisco/hash-sigs) on the
   parameter sets of the C# benchmark. Built and run by scripts/build-native-references.ps1; prints
   "operation,microseconds" lines. One thread (the library's single-thread build). */
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <windows.h>
#include "hss.h"

static unsigned char private_key[HSS_MAX_PRIVATE_KEY_LEN];
static unsigned long long counter;

static bool update_key(unsigned char *key, size_t length, void *context)
{
    (void)context;
    memcpy(private_key, key, length);
    return true;
}

static bool read_key(unsigned char *key, size_t length, void *context)
{
    (void)context;
    memcpy(key, private_key, length);
    return true;
}

/* Not random: the timing does not depend on the seed, and a fixed sequence makes runs repeatable. */
static bool fill(void *output, size_t length)
{
    unsigned char *p = output;
    for (size_t i = 0; i < length; i++) p[i] = (unsigned char)(counter++ * 0x9E3779B97F4A7C15ULL >> 56);
    return true;
}

static double now(void)
{
    LARGE_INTEGER t, f;
    QueryPerformanceCounter(&t);
    QueryPerformanceFrequency(&f);
    return (double)t.QuadPart * 1e6 / (double)f.QuadPart;
}

static void run(const char *name, unsigned levels, param_set_t lm, param_set_t ots, int keygens, int signatures)
{
    param_set_t lm_type[2] = { lm, lm }, ots_type[2] = { ots, ots };
    size_t public_length = hss_get_public_key_len(levels, lm_type, ots_type);
    size_t signature_length = hss_get_signature_len(levels, lm_type, ots_type);
    size_t aux_length = hss_get_aux_data_len(1 << 20, levels, lm_type, ots_type);
    unsigned char public_key[HSS_MAX_PUBLIC_KEY_LEN];
    unsigned char *aux = malloc(aux_length ? aux_length : 1);
    unsigned char *all = malloc(signature_length * (size_t)signatures);
    unsigned char message[32];
    memset(message, 7, sizeof message);

    double best = 1e300;
    for (int round = 0; round < keygens; round++)
    {
        double start = now();
        if (!hss_generate_private_key(fill, levels, lm_type, ots_type, update_key, NULL, public_key, public_length, aux, aux_length, NULL))
        {
            printf("keygen %s,failed\n", name);
            return;
        }
        double t = now() - start;
        if (t < best) best = t;
    }
    printf("keygen %s,%.3f\n", name, best);

    struct hss_working_key *key = hss_load_private_key(read_key, NULL, (size_t)1 << 30, aux, aux_length, NULL);
    if (!key)
    {
        printf("load %s,failed\n", name);
        return;
    }
    double start = now();
    for (int i = 0; i < signatures; i++)
    {
        message[0] = (unsigned char)i;
        message[1] = (unsigned char)(i >> 8);
        if (!hss_generate_signature(key, update_key, NULL, message, sizeof message, all + (size_t)i * signature_length, signature_length, NULL))
        {
            printf("sign %s,failed\n", name);
            return;
        }
    }
    printf("sign %s,%.3f\n", name, (now() - start) / signatures);

    best = 1e300;
    for (int round = 0; round < 7; round++)
    {
        bool valid = true;
        start = now();
        for (int i = 0; i < signatures; i++)
        {
            message[0] = (unsigned char)i;
            message[1] = (unsigned char)(i >> 8);
            valid &= hss_validate_signature(public_key, message, sizeof message, all + (size_t)i * signature_length, signature_length, NULL);
        }
        double t = (now() - start) / signatures;
        if (!valid)
        {
            printf("verify %s,failed\n", name);
            return;
        }
        if (t < best) best = t;
    }
    printf("verify %s,%.3f\n", name, best);
    fflush(stdout);
    hss_free_working_key(key);
    free(aux);
    free(all);
}

int main(void)
{
    run("LMS_SHA256_M32_H10/LMOTS_SHA256_N32_W4", 1, LMS_SHA256_N32_H10, LMOTS_SHA256_N32_W4, 5, 512);
    run("LMS_SHA256_M32_H10/LMOTS_SHA256_N32_W8", 1, LMS_SHA256_N32_H10, LMOTS_SHA256_N32_W8, 3, 512);
    run("LMS_SHA256_M32_H15/LMOTS_SHA256_N32_W4", 1, LMS_SHA256_N32_H15, LMOTS_SHA256_N32_W4, 3, 512);
    run("HSS LMS_SHA256_M32_H10/LMOTS_SHA256_N32_W4+LMS_SHA256_M32_H10/LMOTS_SHA256_N32_W4", 2, LMS_SHA256_N32_H10, LMOTS_SHA256_N32_W4, 5, 512);
    return 0;
}
