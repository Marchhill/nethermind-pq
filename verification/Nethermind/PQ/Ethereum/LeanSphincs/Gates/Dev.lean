import ExtractedImports
import Nethermind.PQ.Ethereum.LeanSphincs.Wots
import Nethermind.PQ.Ethereum.LeanSphincs.Fors
import Nethermind.PQ.Ethereum.LeanSphincs.Digest
import Nethermind.PQ.Ethereum.LeanSphincs.Positions
open CIL.Safety
open CIL (W32 W64)
namespace LeanSphincsProof.Verify

bind_method verify verifyBody :=
  "System.Boolean Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN18Core::Verify(System.ReadOnlySpan`1<System.Byte>,System.ReadOnlySpan`1<System.Byte>,System.ReadOnlySpan`1<System.Byte>)"
bind_callee writeDigestInput writeDigestInputBody :=
  "System.Void Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN18Core::WriteDigestInput(System.Span`1<System.Byte>,System.ReadOnlySpan`1<System.Byte>,System.ReadOnlySpan`1<System.Byte>,System.ReadOnlySpan`1<System.Byte>,System.ReadOnlySpan`1<System.Byte>)"
  from verifyBody
bind_callee context contextBody := call 0 from writeDigestInputBody [0]
bind_callee splitDigest splitDigestBody :=
  "System.Int32 Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN18Core::SplitDigest(System.ReadOnlySpan`1<System.Byte>,System.Span`1<System.Int32>)"
  from verifyBody
bind_callee positionTree positionTreeBody :=
  "System.UInt64 Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN18Core::PositionTree(System.UInt32,System.Int32)"
  from verifyBody [0]
bind_callee positionLeaf positionLeafBody :=
  "System.UInt32 Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN18Core::PositionLeaf(System.UInt32,System.Int32)"
  from verifyBody [0]
bind_callee heightMethod heightBody :=
  "System.Int32 Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN18Core::Height(System.Int32)"
  from verifyBody
bind_callee layerOffsetMethod layerOffsetBody :=
  "System.Int32 Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN18Core::LayerOffset(System.Int32)"
  from verifyBody
bind_callee fors forsBody :=
  "System.Void Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN18Core::ForsPublicKey(System.Span`1<System.Byte>,System.UInt64,System.UInt32,System.ReadOnlySpan`1<System.Int32>,System.ReadOnlySpan`1<System.Byte>,System.Span`1<System.Byte>)"
  from verifyBody
bind_callee wots wotsBody :=
  "System.Boolean Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN18Core::WotsPublicKey(System.Span`1<System.Byte>,System.Int32,System.UInt64,System.UInt32,System.ReadOnlySpan`1<System.Byte>,System.ReadOnlySpan`1<System.Byte>,System.Span`1<System.Byte>)"
  from verifyBody
bind_callee climb climbBody :=
  "System.Void Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN18Core::Climb(System.Span`1<System.Byte>,System.Int32,System.UInt64,System.Int32,System.UInt32,System.UInt32,System.ReadOnlySpan`1<System.Byte>,System.Int32,System.Span`1<System.Byte>)"
  from verifyBody
bind_callee th thBody :=
  "System.Void Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN18Core::Th(System.ReadOnlySpan`1<System.Byte>,System.Int32,System.Span`1<System.Byte>)"
  from forsBody [0]
bind_callee writeAddress writeAddressBody :=
  "System.Void Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN18Core::WriteAddress(System.Span`1<System.Byte>,System.Int32,System.UInt64,System.Int32,System.UInt32,System.UInt32,System.UInt32)"
  from forsBody [0]
bind_callee digitsMethod digitsBody :=
  "System.Int32 Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN18Core::Digits(System.ReadOnlySpan`1<System.Byte>,System.Span`1<System.Int32>)"
  from wotsBody
bind_callee writeBigEndian writeBigEndianBody :=
  "System.Void Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN18Core::WriteBigEndian(System.Span`1<System.Byte>,System.UInt64,System.Int32)"
  from writeAddressBody [0]

#eval (verify, writeDigestInput, context, splitDigest, positionTree, positionLeaf, heightMethod, layerOffsetMethod,
  fors, wots, climb, th, writeAddress, digitsMethod, writeBigEndian)

bind_entry verifyEntry (memory : Memory) (publicKey message signature : SpanView) (formed : memory.WellFormed)
    (pValid : publicKey.validate memory = .ok ()) (pWidth : publicKey.width = 1)
    (pReadOnly : publicKey.writable = false) (mValid : message.validate memory = .ok ())
    (mWidth : message.width = 1) (mReadOnly : message.writable = false)
    (sValid : signature.validate memory = .ok ()) (sWidth : signature.width = 1)
    (sReadOnly : signature.writable = false) :=
  verifyBody with [.bufferSpan publicKey, .bufferSpan message, .bufferSpan signature]
  from memory allocating formed simplifying [pValid, pWidth, pReadOnly, mValid, mWidth, mReadOnly, sValid, sWidth,
    sReadOnly]
bind_loop layerLoop := verifyBody
#check @verifyEntry.checked
#print verifyEntry.frame
#print layerLoop

prove_write_big_endian writeBigEndian_holds writeBigEndian writeBigEndianBody
prove_write_address writeAddress_holds writeAddress writeAddressBody writeBigEndian_holds Extracted.method7
prove_th th_holds th thBody Extracted.method6
prove_climb climb_holds climb climbBody th writeAddress th_holds writeAddress_holds
prove_fors fors_holds fors forsBody th writeAddress climb th_holds writeAddress_holds climb_holds
prove_digits digits_holds digitsMethod digitsBody
prove_wots wots_holds wots wotsBody th writeAddress digitsMethod th_holds writeAddress_holds digits_holds 15
prove_split_digest splitDigest_holds splitDigest splitDigestBody
prove_write_digest_input writeDigestInput_holds writeDigestInput writeDigestInputBody Extracted.method13 context_holds
  context Extracted.method14StaticFields
prove_positions height_holds layerOffset_holds positionTree_holds positionLeaf_holds heightMethod layerOffsetMethod
  positionTree positionLeaf

#print axioms wots_holds
#print axioms fors_holds
#print axioms splitDigest_holds
#print axioms writeDigestInput_holds
#print axioms positionTree_holds
#print axioms positionLeaf_holds
#print axioms height_holds
#print axioms layerOffset_holds

end LeanSphincsProof.Verify
