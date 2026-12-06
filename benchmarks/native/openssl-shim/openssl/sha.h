/* The few declarations of OpenSSL's <openssl/sha.h> that the LMS and XMSS reference implementations use, so that
   they can be built against a libcrypto that came without headers (the one of Git for Windows). The layout of
   SHA256_CTX is that of OpenSSL 3. */
#ifndef NETHERMIND_PQ_OPENSSL_SHA_SHIM_H
#define NETHERMIND_PQ_OPENSSL_SHA_SHIM_H

#include <stddef.h>

#define SHA_LONG unsigned int
#define SHA_LBLOCK 16
#define SHA256_DIGEST_LENGTH 32
#define SHA512_DIGEST_LENGTH 64

typedef struct SHA256state_st {
    SHA_LONG h[8];
    SHA_LONG Nl, Nh;
    SHA_LONG data[SHA_LBLOCK];
    unsigned int num, md_len;
} SHA256_CTX;

int SHA256_Init(SHA256_CTX *c);
int SHA256_Update(SHA256_CTX *c, const void *data, size_t len);
int SHA256_Final(unsigned char *md, SHA256_CTX *c);
unsigned char *SHA256(const unsigned char *d, size_t n, unsigned char *md);
unsigned char *SHA512(const unsigned char *d, size_t n, unsigned char *md);

#endif
