/* Times the XMSS reference implementation of the authors of RFC 8391 (github.com/XMSS/xmss-reference, the fast
   variant with the BDS traversal state in the secret key) on the parameter sets of the C# benchmark. Built and
   run by scripts/build-native-references.ps1; prints "operation,microseconds" lines. One thread. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <windows.h>
#include "params.h"
#include "xmss.h"

static double now(void)
{
    LARGE_INTEGER t, f;
    QueryPerformanceCounter(&t);
    QueryPerformanceFrequency(&f);
    return (double)t.QuadPart * 1e6 / (double)f.QuadPart;
}

static void run(const char *name, int multi, int keygens, int signatures)
{
    xmss_params params;
    uint32_t oid;
    if ((multi ? xmssmt_str_to_oid(&oid, name) : xmss_str_to_oid(&oid, name)) != 0
        || (multi ? xmssmt_parse_oid(&params, oid) : xmss_parse_oid(&params, oid)) != 0)
    {
        printf("keygen %s,failed\n", name);
        return;
    }
    const unsigned long long mlen = 32;
    unsigned char *pk = malloc(XMSS_OID_LEN + params.pk_bytes);
    unsigned char *sk = malloc(XMSS_OID_LEN + params.sk_bytes);
    unsigned char *all = signatures ? malloc((size_t)signatures * (params.sig_bytes + mlen)) : NULL;
    unsigned char *out = malloc(params.sig_bytes + mlen);
    unsigned char message[32];
    unsigned long long length;
    memset(message, 7, sizeof message);

    double best = 1e300;
    for (int round = 0; round < keygens; round++)
    {
        double start = now();
        if ((multi ? xmssmt_keypair(pk, sk, oid) : xmss_keypair(pk, sk, oid)) != 0)
        {
            printf("keygen %s,failed\n", name);
            return;
        }
        double t = now() - start;
        if (t < best) best = t;
    }
    printf("keygen %s,%.3f\n", name, best);
    fflush(stdout);
    if (!signatures) return;

    double start = now();
    for (int i = 0; i < signatures; i++)
    {
        message[0] = (unsigned char)i;
        message[1] = (unsigned char)(i >> 8);
        unsigned char *sm = all + (size_t)i * (params.sig_bytes + mlen);
        if ((multi ? xmssmt_sign(sk, sm, &length, message, mlen) : xmss_sign(sk, sm, &length, message, mlen)) != 0)
        {
            printf("sign %s,failed\n", name);
            return;
        }
    }
    printf("sign %s,%.3f\n", name, (now() - start) / signatures);

    best = 1e300;
    for (int round = 0; round < 7; round++)
    {
        int bad = 0;
        start = now();
        for (int i = 0; i < signatures; i++)
        {
            unsigned char *sm = all + (size_t)i * (params.sig_bytes + mlen);
            bad |= multi ? xmssmt_sign_open(out, &length, sm, params.sig_bytes + mlen, pk) : xmss_sign_open(out, &length, sm, params.sig_bytes + mlen, pk);
        }
        double t = (now() - start) / signatures;
        if (bad)
        {
            printf("verify %s,failed\n", name);
            return;
        }
        if (t < best) best = t;
    }
    printf("verify %s,%.3f\n", name, best);
    fflush(stdout);
}

int main(void)
{
    run("XMSS-SHA2_10_256", 0, 3, 512);
    run("XMSSMT-SHA2_20/2_256", 1, 3, 512);
    run("XMSS-SHA2_16_256", 0, 1, 0);
    return 0;
}
