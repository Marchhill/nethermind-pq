/-!
# `LeanSphincsN18Core`, as words

The scalar helpers of `Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN18Core`, written over the words they compute
with, in the wrapping arithmetic of `int`, `uint` and `ulong` and with the shift counts masked as the IL masks them.
Each gate proves that the compiled method computes the function of the same name here; `Refinement.lean` relates these
functions to the vendored specification.
-/

namespace LeanSphincsProof

/-- `Height(int)`: the height of a layer's trees, 18 at the top layer and 5 below it. -/
def height (layer : BitVec 32) : BitVec 32 := if layer = 2#32 then 18#32 else 5#32

/-- `LayerOffset(int)`: `N + ForsBytes + layer * (WotsBytes + LowHeight * N)`. -/
def layerOffset (layer : BitVec 32) : BitVec 32 := layer * 742#32 + 3186#32

/-- The index shifted to a layer's trees, `index >> (LowHeight * layer)`. -/
def layerIndex (index layer : BitVec 32) : BitVec 32 := index >>> ((5#32 * layer) &&& 31#32)

/-- `Position(uint, int, out ulong, out uint)`'s tree. -/
def positionTree (index layer : BitVec 32) : BitVec 64 :=
  (layerIndex index layer >>> (height layer &&& 31#32)).setWidth 64

/-- `Position(uint, int, out ulong, out uint)`'s leaf. -/
def positionLeaf (index layer : BitVec 32) : BitVec 32 :=
  layerIndex index layer &&& ((1#32 <<< (height layer &&& 31#32)) - 1#32)

/-- `WriteBigEndian(Span<byte>, ulong, int)`'s byte `i` of the `width`-byte encoding of `value`. -/
def bigEndianByte (value : BitVec 64) (width i : Nat) : BitVec 8 := (value >>> (8 * (width - 1 - i))).setWidth 8

/-- The first `count` bytes that `WriteBigEndian(Span<byte>, ulong, int)` writes. -/
def bigEndian (value : BitVec 64) (width count : Nat) : List (BitVec 8) :=
  (List.range count).map (bigEndianByte value width)

/-- `Digits(ReadOnlySpan<byte>, Span<int>)`'s digit `i`: four bits of the hash, most significant first. -/
def digit (hash : List (BitVec 8)) (i : Nat) : BitVec 32 :=
  BitVec.ofNat 32 ((hash.getD (i / 2) 0).toNat >>> (4 - 4 * (i % 2)) % 16)

/-- The first `count` digits that `Digits(ReadOnlySpan<byte>, Span<int>)` writes. -/
def digitList (hash : List (BitVec 8)) (count : Nat) : List (BitVec (8 * 4)) :=
  (List.range count).map (digit hash)

end LeanSphincsProof
