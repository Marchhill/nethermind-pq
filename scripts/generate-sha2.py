"""Generate src/Nethermind.PQ/Hashing/Sha2Kernels.cs.

    python scripts/generate-sha2.py [output path]

The compression functions of SHA-256 and SHA-512 (FIPS 180-4, 6.2.2 and 6.4.2): for one state in general registers,
for eight (four) states in AVX2 registers and for sixteen (eight) states in AVX-512 registers, plus the
transpositions between byte blocks and message words or states kept word by word. The round and the message
schedule are written once here and printed for each register type. The round constants are computed from their
definition (the first bits of the fractional parts of the cube roots of the first primes, FIPS 180-4, 4.2.2 and
4.2.3), not typed in.

Layout of the multi-state kernels: element W * i + k is word i of state (or message block) k, where W is 16 for
SHA-256 and 8 for SHA-512. An AVX2 kernel handles half of the states: it is called on the elements from 0 and from
W / 2.
"""
import sys
from pathlib import Path

TARGET = Path(__file__).resolve().parent.parent / "src" / "Nethermind.PQ" / "Hashing" / "Sha2Kernels.cs"

# The rounds after the first sixteen are written out one by one (True) or as a loop over groups of sixteen (False).
# On Zen 5 with .NET 11 the AVX-512 kernels are as fast either way, so the loop (half the code) is kept; the scalar
# kernels keep the message schedule in sixteen named locals, which needs the rounds written out. (The AVX2 kernels
# do not use this: see SCHEDULE_IN_MEMORY.)
FULL_UNROLL = {"Scalar": True, "Avx2": True, "Avx512": False}


def primes(count):
    out, n = [], 2
    while len(out) < count:
        if all(n % p for p in out if p * p <= n):
            out.append(n)
        n += 1
    return out


def iroot(n, k):
    """floor(n ** (1 / k)) for a positive integer n."""
    x = 1 << -(-n.bit_length() // k)
    while True:
        y = ((k - 1) * x + n // x ** (k - 1)) // k
        if y >= x:
            break
        x = y
    while x ** k > n:
        x -= 1
    while (x + 1) ** k <= n:
        x += 1
    return x


def fraction_bits(p, k, bits):
    """The first `bits` bits of the fractional part of the k-th root of p."""
    return iroot(p << (k * bits), k) & ((1 << bits) - 1)


class Spec:
    def __init__(self, cls, bits, rounds, big0, big1, small0, small1):
        self.cls, self.bits, self.rounds = cls, bits, rounds
        self.t = "uint" if bits == 32 else "ulong"
        self.as_t = "AsUInt32" if bits == 32 else "AsUInt64"
        self.width = 16 if bits == 32 else 8
        self.k = [fraction_bits(p, 3, bits) for p in primes(rounds)]
        self.h = [fraction_bits(p, 2, bits) for p in primes(8)]
        self.big0, self.big1, self.small0, self.small1 = big0, big1, small0, small1

    def literal(self, v):
        return f"0x{v:0{self.bits // 4}X}{'U' if self.bits == 32 else 'UL'}"


# FIPS 180-4, 4.1.2 and 4.1.3: the rotation and shift amounts of the four sigma functions.
SHA256 = Spec("Sha256", 32, 64, (2, 13, 22), (6, 11, 25), (7, 18, 3), (17, 19, 10))
SHA512 = Spec("Sha512", 64, 80, (28, 34, 39), (14, 18, 41), (1, 8, 7), (19, 61, 6))


class Scalar:
    name = "Scalar"
    maj_trick = True  # Maj(a, b, c) = ((a ^ b) & (b ^ c)) ^ b, where b ^ c is the a ^ b of the previous round.

    def __init__(self, spec):
        self.spec = spec
        self.type_ = spec.t

    def ror(self, x, n): return f"BitOperations.RotateRight({x}, {n})"
    def shr(self, x, n): return f"({x} >> {n})"
    def xor3(self, a, b, c): return f"({a} ^ {b} ^ {c})"
    def ch(self, e, f, g): return f"((({f} ^ {g}) & {e}) ^ {g})"
    def k_literal(self, v): return self.spec.literal(v)
    def k_load(self, index): return f"Unsafe.Add(ref k, {index})"

    # ror(x, a) ^ ror(x, b) ^ ror(x, c) as ror(x ^ ror(x ^ ror(x, c - b), b - a), a): one temporary instead of three.
    nested = True

    def big(self, x, r):
        if self.nested:
            return self.ror(f"{x} ^ {self.ror(f'{x} ^ {self.ror(x, r[2] - r[1])}', r[1] - r[0])}", r[0])
        return self.xor3(*(self.ror(x, n) for n in r))

    def small(self, x, r):
        if self.nested:
            return f"({self.ror(f'{x} ^ {self.ror(x, r[1] - r[0])}', r[0])} ^ {self.shr(x, r[2])})"
        return self.xor3(self.ror(x, r[0]), self.ror(x, r[1]), self.shr(x, r[2]))


class Avx2(Scalar):
    name = "Avx2"
    nested = False

    def __init__(self, spec):
        super().__init__(spec)
        self.type_ = f"Vector256<{spec.t}>"

    def ror(self, x, n):
        if self.spec.bits == 64 and n == 8:
            return f"Avx2.Shuffle({x}.AsByte(), rotate8).AsUInt64()"
        return f"(Avx2.ShiftRightLogical({x}, {n}) | Avx2.ShiftLeftLogical({x}, {self.spec.bits - n}))"

    def shr(self, x, n): return f"Avx2.ShiftRightLogical({x}, {n})"
    def k_literal(self, v): return f"Vector256.Create({self.spec.literal(v)})"
    def k_load(self, index): return f"Vector256.Create(Unsafe.Add(ref k, {index}))"


class Avx512(Scalar):
    name = "Avx512"
    maj_trick = False
    nested = False

    def __init__(self, spec):
        super().__init__(spec)
        self.type_ = f"Vector512<{spec.t}>"

    def ror(self, x, n): return f"Avx512F.RotateRight({x}, {n})"
    def shr(self, x, n): return f"Avx512F.ShiftRightLogical({x}, {n})"
    def xor3(self, a, b, c): return f"Avx512F.TernaryLogic({a}, {b}, {c}, 0x96)"
    def ch(self, e, f, g): return f"Avx512F.TernaryLogic({e}, {f}, {g}, 0xCA)"
    def maj(self, a, b, c): return f"Avx512F.TernaryLogic({a}, {b}, {c}, 0xE8)"
    def k_literal(self, v): return f"Vector512.Create({self.spec.literal(v)})"
    def k_load(self, index): return f"Vector512.Create(Unsafe.Add(ref k, {index}))"


NAMES = "abcdefgh"


def one_round(be, i, k, w, p):
    """Round i of FIPS 180-4, 6.2.2 step 3, with the variables renamed instead of moved."""
    spec = be.spec
    a, b, c, d, e, f, g, h = (NAMES[(j - i) % 8] for j in range(8))
    out = [f"{p}t = {h} + {k} + {w} + {be.ch(e, f, g)} + {be.big(e, spec.big1)};", f"{p}{d} += t;"]
    if be.maj_trick:
        ab, bc = ("x0", "x1") if i % 2 == 0 else ("x1", "x0")
        out.append(f"{p}{ab} = {a} ^ {b};")
        out.append(f"{p}{h} = {be.big(a, spec.big0)} + (({ab} & {bc}) ^ {b}) + t;")
    else:
        out.append(f"{p}{h} = {be.big(a, spec.big0)} + {be.maj(a, b, c)} + t;")
    return out


def schedule(be, i, p):
    """Word i of the message schedule (FIPS 180-4, 6.2.2 step 1) in place of word i - 16."""
    spec, j = be.spec, i % 16
    return (f"{p}w{j} = w{j} + w{(i - 7) % 16} + {be.small(f'w{(i - 15) % 16}', spec.small0)}"
            f" + {be.small(f'w{(i - 2) % 16}', spec.small1)};")


# The AVX2 kernels run on machines without AVX-512, which have sixteen vector registers: the eight state words and
# the temporaries of a round fill them, so the message schedule lives on the stack (words 16 and up) and in the
# caller's words (0 to 15), and the rounds are written out one by one so that every place is a constant offset.
SCHEDULE_IN_MEMORY = {"Scalar": False, "Avx2": True, "Avx512": False}


def rounds(be, load_w, p):
    spec = be.spec
    out = [f"{p}{be.type_} t;"]
    if be.maj_trick:
        out.append(f"{p}{be.type_} x0, x1 = b ^ c;")
    if SCHEDULE_IN_MEMORY[be.name]:
        def w(i): return load_w(i) if i < 16 else f"Unsafe.Add(ref ws, {i - 16})"
        for i in range(spec.rounds):
            if i >= 16:
                out.append(f"{p}Unsafe.Add(ref ws, {i - 16}) = {w(i - 16)} + {w(i - 7)} + {be.small(w(i - 15), spec.small0)}"
                           f" + {be.small(w(i - 2), spec.small1)};")
            out += one_round(be, i, be.k_literal(spec.k[i]), w(i), p)
        return out
    for i in range(16):
        out.append(f"{p}{be.type_} w{i} = {load_w(i)};")
        out += one_round(be, i, be.k_literal(spec.k[i]), f"w{i}", p)
    if FULL_UNROLL[be.name]:
        for i in range(16, spec.rounds):
            out.append(schedule(be, i, p))
            out += one_round(be, i, be.k_literal(spec.k[i]), f"w{i % 16}", p)
    else:
        out.append(f"{p}ref {spec.t} k = ref MemoryMarshal.GetReference(K);")
        out.append(f"{p}for (nint j = 16; j < {spec.rounds}; j += 16)")
        out.append(f"{p}{{")
        q = p + "    "
        for r in range(16):
            out.append(schedule(be, 16 + r, q))
            out += one_round(be, 16 + r, be.k_load(f"j + {r}"), f"w{r}", q)
        out.append(f"{p}}}")
    return out


def scalar_bytes(spec):
    be, t, n = Scalar(spec), spec.t, spec.bits // 8
    out = [
        f"    /// <summary>Compresses consecutive blocks into one state, in general registers.</summary>",
        f"    [MethodImpl(MethodImplOptions.AggressiveOptimization)]",
        f"    private static void CompressScalar(ref {t} state, ref byte data, nint blocks)",
        f"    {{",
        f"        for (nint n = 0; n < blocks; n++)",
        f"        {{",
        f"            ref byte block = ref Unsafe.Add(ref data, n * BlockSize);",
    ]
    for i, v in enumerate(NAMES):
        out.append(f"            {t} {v} = Unsafe.Add(ref state, {i});")
    out += rounds(be, lambda i: f"BinaryPrimitives.ReverseEndianness(Unsafe.ReadUnaligned<{t}>(ref Unsafe.Add(ref block, {n * i})))", " " * 12)
    for i, v in enumerate(NAMES):
        out.append(f"            Unsafe.Add(ref state, {i}) += {v};")
    out += ["        }", "    }", ""]
    return out


def scalar_words(spec):
    be, t = Scalar(spec), spec.t
    out = [
        f"    /// <summary>Compresses one block given as words into one state; word i is element i times <paramref name=\"stride\"/>.</summary>",
        f"    [MethodImpl(MethodImplOptions.AggressiveOptimization)]",
        f"    private static void CompressWordsScalar(ref {t} state, ref {t} words, nint stride)",
        f"    {{",
    ]
    for i, v in enumerate(NAMES):
        out.append(f"        {t} {v} = Unsafe.Add(ref state, {i});")
    out += rounds(be, lambda i: f"Unsafe.Add(ref words, {i} * stride)", " " * 8)
    for i, v in enumerate(NAMES):
        out.append(f"        Unsafe.Add(ref state, {i}) += {v};")
    out += ["    }", ""]
    return out


def vector_words(be, name, summary, internal):
    spec, t, W = be.spec, be.spec.t, be.spec.width
    vec = "Vector512" if be.name == "Avx512" else "Vector256"
    out = [
        f"    /// <summary>{summary}</summary>",
        f"    [MethodImpl(MethodImplOptions.AggressiveOptimization), SkipLocalsInit]",
        f"    {'internal' if internal else 'private'} static void {name}(ref {t} states, ref {t} words)",
        f"    {{",
    ]
    if be.name == "Avx2" and spec.bits == 64:
        out.append("        Vector256<byte> rotate8 = Vector256.Create(0x0007060504030201UL, 0x080F0E0D0C0B0A09UL, 0x0007060504030201UL, 0x080F0E0D0C0B0A09UL).AsByte();")
    if SCHEDULE_IN_MEMORY[be.name]:
        out.append(f"        Span<{be.type_}> schedule = stackalloc {be.type_}[{spec.rounds - 16}];")
        out.append(f"        ref {be.type_} ws = ref MemoryMarshal.GetReference(schedule);")
    for i, v in enumerate(NAMES):
        out.append(f"        {be.type_} {v} = {vec}.LoadUnsafe(ref states, {W * i});")
    out += rounds(be, lambda i: f"{vec}.LoadUnsafe(ref words, {W * i})", " " * 8)
    for i, v in enumerate(NAMES):
        out.append(f"        ({v} + {vec}.LoadUnsafe(ref states, {W * i})).StoreUnsafe(ref states, {W * i});")
    out += ["    }", ""]
    return out


SWAP32 = "0x0405060700010203UL, 0x0C0D0E0F08090A0BUL"
SWAP64 = "0x0001020304050607UL, 0x08090A0B0C0D0E0FUL"


def lanes4x128(src, dst, store, p):
    """Moves 128-bit lane L of src[g] to lane g of dst[L] (four 512-bit registers)."""
    s0, s1, s2, s3 = src
    v = [f"{dst}0", f"{dst}1", f"{dst}2", f"{dst}3"]
    return [
        f"{p}var {v[0]} = Avx512F.Shuffle4x128({s0}, {s1}, 0x44);",
        f"{p}var {v[1]} = Avx512F.Shuffle4x128({s0}, {s1}, 0xEE);",
        f"{p}var {v[2]} = Avx512F.Shuffle4x128({s2}, {s3}, 0x44);",
        f"{p}var {v[3]} = Avx512F.Shuffle4x128({s2}, {s3}, 0xEE);",
        store(0, f"Avx512F.Shuffle4x128({v[0]}, {v[2]}, 0x88)"),
        store(1, f"Avx512F.Shuffle4x128({v[0]}, {v[2]}, 0xDD)"),
        store(2, f"Avx512F.Shuffle4x128({v[1]}, {v[3]}, 0x88)"),
        store(3, f"Avx512F.Shuffle4x128({v[1]}, {v[3]}, 0xDD)"),
    ]


def transpose16x16_avx512(summary, signature, load):
    """Sixteen 64-byte blocks to sixteen words of sixteen lanes."""
    p = "        "
    out = summary + [
        "    [MethodImpl(MethodImplOptions.AggressiveOptimization)]",
        signature,
        "    {",
        f"{p}Vector512<byte> swap = Vector512.Create({SWAP32}, {SWAP32}, {SWAP32}, {SWAP32}).AsByte();",
    ]
    for r in range(16):
        out.append(f"{p}Vector512<uint> r{r} = Avx512BW.Shuffle({load(r)}, swap).AsUInt32();")
    for q in range(8):
        out.append(f"{p}Vector512<ulong> t{2 * q} = Avx512F.UnpackLow(r{2 * q}, r{2 * q + 1}).AsUInt64();")
        out.append(f"{p}Vector512<ulong> t{2 * q + 1} = Avx512F.UnpackHigh(r{2 * q}, r{2 * q + 1}).AsUInt64();")
    # u{4g + m}, lane L: word 4L + m of rows 4g .. 4g + 3.
    for g in range(4):
        a, b, c, d = 4 * g, 4 * g + 2, 4 * g + 1, 4 * g + 3
        out.append(f"{p}Vector512<uint> u{4 * g} = Avx512F.UnpackLow(t{a}, t{b}).AsUInt32();")
        out.append(f"{p}Vector512<uint> u{4 * g + 1} = Avx512F.UnpackHigh(t{a}, t{b}).AsUInt32();")
        out.append(f"{p}Vector512<uint> u{4 * g + 2} = Avx512F.UnpackLow(t{c}, t{d}).AsUInt32();")
        out.append(f"{p}Vector512<uint> u{4 * g + 3} = Avx512F.UnpackHigh(t{c}, t{d}).AsUInt32();")
    for m in range(4):
        out += lanes4x128([f"u{m}", f"u{4 + m}", f"u{8 + m}", f"u{12 + m}"], f"v{m}_",
                          lambda lane, e, m=m: f"{p}{e}.StoreUnsafe(ref words, {16 * (4 * lane + m)});", p)
    out += ["    }", ""]
    return out


def transpose8x8_avx2():
    """Eight 32-byte rows of eight words to eight words of eight lanes, as half of the sixteen states."""
    p = "        "
    out = [
        "    /// <summary>",
        "    /// Loads eight rows of 32 bytes <paramref name=\"stride\"/> bytes apart, reads them as big-endian words and",
        "    /// stores word i of row k at element 16 * i + k.",
        "    /// </summary>",
        "    [MethodImpl(MethodImplOptions.AggressiveOptimization)]",
        "    private static void Transpose8x8Avx2(ref byte data, nint stride, ref uint words)",
        "    {",
        f"{p}Vector256<byte> swap = Vector256.Create({SWAP32}, {SWAP32}).AsByte();",
    ]
    for r in range(8):
        out.append(f"{p}Vector256<uint> r{r} = Avx2.Shuffle(Vector256.LoadUnsafe(ref Unsafe.Add(ref data, {r} * stride)), swap).AsUInt32();")
    for q in range(4):
        out.append(f"{p}Vector256<ulong> t{2 * q} = Avx2.UnpackLow(r{2 * q}, r{2 * q + 1}).AsUInt64();")
        out.append(f"{p}Vector256<ulong> t{2 * q + 1} = Avx2.UnpackHigh(r{2 * q}, r{2 * q + 1}).AsUInt64();")
    for g in range(2):
        a, b, c, d = 4 * g, 4 * g + 2, 4 * g + 1, 4 * g + 3
        out.append(f"{p}Vector256<uint> u{4 * g} = Avx2.UnpackLow(t{a}, t{b}).AsUInt32();")
        out.append(f"{p}Vector256<uint> u{4 * g + 1} = Avx2.UnpackHigh(t{a}, t{b}).AsUInt32();")
        out.append(f"{p}Vector256<uint> u{4 * g + 2} = Avx2.UnpackLow(t{c}, t{d}).AsUInt32();")
        out.append(f"{p}Vector256<uint> u{4 * g + 3} = Avx2.UnpackHigh(t{c}, t{d}).AsUInt32();")
    for m in range(4):
        out.append(f"{p}Avx2.Permute2x128(u{m}, u{4 + m}, 0x20).StoreUnsafe(ref words, {16 * m});")
        out.append(f"{p}Avx2.Permute2x128(u{m}, u{4 + m}, 0x31).StoreUnsafe(ref words, {16 * (4 + m)});")
    out += ["    }", ""]
    return out


def transpose8x8_avx512(name, summary, load, store):
    """Eight registers of eight 64-bit words: element j of register r goes to element r of register j."""
    p = "        "
    out = [f"    /// <summary>{summary}</summary>", "    [MethodImpl(MethodImplOptions.AggressiveOptimization)]", name, "    {",
           f"{p}Vector512<byte> swap = Vector512.Create({SWAP64}, {SWAP64}, {SWAP64}, {SWAP64}).AsByte();"]
    for r in range(8):
        out.append(f"{p}Vector512<ulong> r{r} = Avx512BW.Shuffle({load(r)}, swap).AsUInt64();")
    for q in range(4):
        out.append(f"{p}Vector512<ulong> t{2 * q} = Avx512F.UnpackLow(r{2 * q}, r{2 * q + 1});")
        out.append(f"{p}Vector512<ulong> t{2 * q + 1} = Avx512F.UnpackHigh(r{2 * q}, r{2 * q + 1});")
    # t{2q + m}, lane L: element 2L + m of rows 2q and 2q + 1.
    for m in range(2):
        out += lanes4x128([f"t{m}", f"t{2 + m}", f"t{4 + m}", f"t{6 + m}"], f"v{m}_",
                          lambda lane, e, m=m: f"{p}{store(2 * lane + m, e)};", p)
    out += ["    }", ""]
    return out


def transpose4x4_avx2():
    p = "        "
    out = [
        "    /// <summary>",
        "    /// Loads four rows of 32 bytes <paramref name=\"stride\"/> bytes apart, reads them as big-endian words and",
        "    /// stores word i of row k at element 8 * i + k.",
        "    /// </summary>",
        "    [MethodImpl(MethodImplOptions.AggressiveOptimization)]",
        "    private static void Transpose4x4Avx2(ref byte data, nint stride, ref ulong words)",
        "    {",
        f"{p}Vector256<byte> swap = Vector256.Create({SWAP64}, {SWAP64}).AsByte();",
    ]
    for r in range(4):
        out.append(f"{p}Vector256<ulong> r{r} = Avx2.Shuffle(Vector256.LoadUnsafe(ref Unsafe.Add(ref data, {r} * stride)), swap).AsUInt64();")
    out += [
        f"{p}Vector256<ulong> t0 = Avx2.UnpackLow(r0, r1);",
        f"{p}Vector256<ulong> t1 = Avx2.UnpackHigh(r0, r1);",
        f"{p}Vector256<ulong> t2 = Avx2.UnpackLow(r2, r3);",
        f"{p}Vector256<ulong> t3 = Avx2.UnpackHigh(r2, r3);",
    ]
    for m in range(2):
        out.append(f"{p}Avx2.Permute2x128(t{m}, t{2 + m}, 0x20).StoreUnsafe(ref words, {8 * m});")
        out.append(f"{p}Avx2.Permute2x128(t{m}, t{2 + m}, 0x31).StoreUnsafe(ref words, {8 * (2 + m)});")
    out += ["    }", ""]
    return out


def store_x16_avx512():
    """Sixteen states kept word by word to sixteen big-endian 32-byte digests one after another."""
    p = "        "
    out = [
        "    /// <summary>Writes the sixteen states, kept word by word, as sixteen 32-byte big-endian digests one after another.</summary>",
        "    [MethodImpl(MethodImplOptions.AggressiveOptimization)]",
        "    private static void StoreX16Avx512(ref uint states, ref byte output)",
        "    {",
        f"{p}Vector512<byte> swap = Vector512.Create({SWAP32}, {SWAP32}, {SWAP32}, {SWAP32}).AsByte();",
        f"{p}Vector512<ulong> low = Vector512.Create(0UL, 1, 8, 9, 2, 3, 10, 11);",
        f"{p}Vector512<ulong> high = Vector512.Create(4UL, 5, 12, 13, 6, 7, 14, 15);",
    ]
    for r in range(8):
        out.append(f"{p}Vector512<uint> s{r} = Avx512BW.Shuffle(Vector512.LoadUnsafe(ref states, {16 * r}).AsByte(), swap).AsUInt32();")
    for q in range(4):
        out.append(f"{p}Vector512<ulong> t{2 * q} = Avx512F.UnpackLow(s{2 * q}, s{2 * q + 1}).AsUInt64();")
        out.append(f"{p}Vector512<ulong> t{2 * q + 1} = Avx512F.UnpackHigh(s{2 * q}, s{2 * q + 1}).AsUInt64();")
    # u{4g + m}, lane L: words 4g .. 4g + 3 of state 4L + m.
    for g in range(2):
        a, b, c, d = 4 * g, 4 * g + 2, 4 * g + 1, 4 * g + 3
        out.append(f"{p}Vector512<ulong> u{4 * g} = Avx512F.UnpackLow(t{a}, t{b});")
        out.append(f"{p}Vector512<ulong> u{4 * g + 1} = Avx512F.UnpackHigh(t{a}, t{b});")
        out.append(f"{p}Vector512<ulong> u{4 * g + 2} = Avx512F.UnpackLow(t{c}, t{d});")
        out.append(f"{p}Vector512<ulong> u{4 * g + 3} = Avx512F.UnpackHigh(t{c}, t{d});")
    for m in range(4):
        out.append(f"{p}Vector512<byte> o{m} = Avx512F.PermuteVar8x64x2(u{m}, low, u{4 + m}).AsByte();")
        out.append(f"{p}Vector512<byte> o{4 + m} = Avx512F.PermuteVar8x64x2(u{m}, high, u{4 + m}).AsByte();")
        out.append(f"{p}o{m}.GetLower().StoreUnsafe(ref Unsafe.Add(ref output, {32 * m}));")
        out.append(f"{p}o{m}.GetUpper().StoreUnsafe(ref Unsafe.Add(ref output, {32 * (4 + m)}));")
        out.append(f"{p}o{4 + m}.GetLower().StoreUnsafe(ref Unsafe.Add(ref output, {32 * (8 + m)}));")
        out.append(f"{p}o{4 + m}.GetUpper().StoreUnsafe(ref Unsafe.Add(ref output, {32 * (12 + m)}));")
    out += ["    }", ""]
    return out


def constants(spec, name):
    out = [f"    private static ReadOnlySpan<{spec.t}> {name} =>", "    ["]
    per = 8 if spec.bits == 32 else 4
    for i in range(0, len(spec.k), per):
        out.append("        " + ", ".join(spec.literal(v) for v in spec.k[i:i + per]) + ",")
    out += ["    ];", ""]
    return out


def main():
    assert SHA256.k[0] == 0x428A2F98 and SHA256.k[63] == 0xC67178F2, "SHA-256 constants"
    assert SHA512.k[0] == 0x428A2F98D728AE22 and SHA512.k[79] == 0x6C44198C4A475817, "SHA-512 constants"
    assert SHA256.h[0] == 0x6A09E667 and SHA256.h[7] == 0x5BE0CD19, "SHA-256 initial state"
    assert SHA512.h[0] == 0x6A09E667F3BCC908 and SHA512.h[7] == 0x5BE0CD19137E2179, "SHA-512 initial state"
    head = [
        "// Generated by scripts/generate-sha2.py. Do not edit by hand.",
        "using System.Buffers.Binary;",
        "using System.Numerics;",
        "using System.Runtime.CompilerServices;",
        "using System.Runtime.InteropServices;",
        "using System.Runtime.Intrinsics;",
        "using System.Runtime.Intrinsics.X86;",
        "",
        "namespace Nethermind.PQ.Hashing;",
        "",
    ]
    s256 = ["public static partial class Sha256", "{"]
    s256 += constants(SHA256, "K")
    s256 += scalar_bytes(SHA256)
    s256 += scalar_words(SHA256)
    s256 += vector_words(Avx512(SHA256), "CompressX16Avx512", "Compresses one block into each of sixteen states; states and words kept word by word.", True)
    s256 += vector_words(Avx2(SHA256), "CompressX8Avx2", "Compresses one block into each of eight states: elements 16 * i + k for k below eight.", False)
    s256 += transpose16x16_avx512(
        ["    /// <summary>",
         "    /// Loads sixteen 64-byte blocks <paramref name=\"stride\"/> bytes apart, reads them as big-endian words and",
         "    /// stores them word by word: element 16 * i + k is word i of block k.",
         "    /// </summary>"],
        "    private static void TransposeX16Avx512(ref byte data, nint stride, ref uint words)",
        lambda r: f"Vector512.LoadUnsafe(ref Unsafe.Add(ref data, {r} * stride))")
    s256 += transpose16x16_avx512(
        ["    /// <summary>",
         "    /// As the other overload, but reads only the bytes that <paramref name=\"mask\"/> selects and",
         "    /// takes the others from <paramref name=\"pad\"/>: the last block of each message with its padding.",
         "    /// </summary>"],
        "    private static unsafe void TransposeX16Avx512(byte* data, nint stride, Vector512<byte> mask, Vector512<byte> pad, ref uint words)",
        lambda r: f"Avx512BW.MaskLoad(data + {r} * stride, mask, pad)")
    s256 += transpose8x8_avx2()
    s256 += store_x16_avx512()
    s256[-1:] = ["}", ""]

    s512 = ["public static partial class Sha512", "{"]
    s512 += constants(SHA512, "K")
    s512 += scalar_bytes(SHA512)
    s512 += scalar_words(SHA512)
    s512 += vector_words(Avx512(SHA512), "CompressX8Avx512", "Compresses one block into each of eight states; states and words kept word by word.", True)
    s512 += vector_words(Avx2(SHA512), "CompressX4Avx2", "Compresses one block into each of four states: elements 8 * i + k for k below four.", False)
    s512 += transpose8x8_avx512(
        "    private static void Transpose8x8Avx512(ref byte data, nint stride, ref ulong words)",
        "Loads eight rows of 64 bytes <paramref name=\"stride\"/> bytes apart as big-endian words; word i of row k goes to element 8 * i + k.",
        lambda r: f"Vector512.LoadUnsafe(ref Unsafe.Add(ref data, {r} * stride))",
        lambda j, e: f"{e}.StoreUnsafe(ref words, {8 * j})")
    s512 += transpose8x8_avx512(
        "    private static unsafe void Transpose8x8Avx512(byte* data, nint stride, Vector512<byte> mask, Vector512<byte> pad, ref ulong words)",
        "As the other overload, but reads only the bytes that <paramref name=\"mask\"/> selects and takes the others from <paramref name=\"pad\"/>.",
        lambda r: f"Avx512BW.MaskLoad(data + {r} * stride, mask, pad)",
        lambda j, e: f"{e}.StoreUnsafe(ref words, {8 * j})")
    s512 += transpose4x4_avx2()
    s512 += transpose8x8_avx512(
        "    private static void StoreX8Avx512(ref ulong states, ref byte output)",
        "Writes the eight states, kept word by word, as eight 64-byte big-endian digests one after another.",
        lambda r: f"Vector512.LoadUnsafe(ref states, {8 * r}).AsByte()",
        lambda j, e: f"{e}.AsByte().StoreUnsafe(ref Unsafe.Add(ref output, {64 * j}))")
    s512[-1:] = ["}", ""]

    target = Path(sys.argv[1]) if len(sys.argv) > 1 else TARGET
    text = "\n".join(head + s256 + [""] + s512)
    target.write_text(text, encoding="utf-8", newline="\n")
    print(f"wrote {target} ({text.count(chr(10))} lines)")


if __name__ == "__main__":
    main()
