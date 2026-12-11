import ExtractedImports
import Nethermind.PQ.Ethereum.LeanSphincs.Hashing
open CIL.Safety
open CIL (W32 W64)
namespace LeanSphincsProof.Wots

bind_method wots wotsBody :=
  "System.Boolean Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN18Core::WotsPublicKey(System.Span`1<System.Byte>,System.Int32,System.UInt64,System.UInt32,System.ReadOnlySpan`1<System.Byte>,System.ReadOnlySpan`1<System.Byte>,System.Span`1<System.Byte>)"
bind_callee th thBody :=
  "System.Void Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN18Core::Th(System.ReadOnlySpan`1<System.Byte>,System.Int32,System.Span`1<System.Byte>)"
  from wotsBody [0]
bind_callee writeAddress writeAddressBody :=
  "System.Void Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN18Core::WriteAddress(System.Span`1<System.Byte>,System.Int32,System.UInt64,System.Int32,System.UInt32,System.UInt32,System.UInt32)"
  from wotsBody [0]
bind_callee digitsMethod digitsBody :=
  "System.Int32 Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN18Core::Digits(System.ReadOnlySpan`1<System.Byte>,System.Span`1<System.Int32>)"
  from wotsBody
bind_callee writeBigEndian writeBigEndianBody :=
  "System.Void Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN18Core::WriteBigEndian(System.Span`1<System.Byte>,System.UInt64,System.Int32)"
  from writeAddressBody [0]

#eval (wots, th, writeAddress, digitsMethod, writeBigEndian)

prove_write_big_endian writeBigEndian_holds writeBigEndian writeBigEndianBody
prove_write_address writeAddress_holds writeAddress writeAddressBody writeBigEndian_holds Extracted.method3
prove_th th_holds th thBody Extracted.method1
prove_digits digits_holds digitsMethod digitsBody

bind_call wotsAddressSite := writeAddress from wotsBody [0]
bind_call wotsDigitsSite := digitsMethod from wotsBody
bind_call wotsChainAddressSite := writeAddress from wotsBody [1]
bind_call wotsChainThSite := th from wotsBody [0]
bind_call wotsKeyAddressSite := writeAddress from wotsBody [2]
bind_call wotsKeyThSite := th from wotsBody [1]
bind_entry wotsEntry (memory : Memory) (buffer : SpanView) (layer : W32) (tree : W64) (leaf : W32)
    (message signature key : SpanView)
    (formed : memory.WellFormed) (valid : buffer.validate memory = .ok ()) (width : buffer.width = 1)
    (writable : buffer.writable = true) (mValid : message.validate memory = .ok ()) (mWidth : message.width = 1)
    (mReadOnly : message.writable = false) (sValid : signature.validate memory = .ok ())
    (sWidth : signature.width = 1) (sReadOnly : signature.writable = false)
    (kValid : key.validate memory = .ok ()) (kWidth : key.width = 1) (kWritable : key.writable = true) :=
  wotsBody with [.bufferSpan buffer, .scalar (.i32 layer), .scalar (.i64 tree), .scalar (.i32 leaf),
    .bufferSpan message, .bufferSpan signature, .bufferSpan key]
  from memory allocating formed simplifying [valid, width, writable, mValid, mWidth, mReadOnly, sValid, sWidth,
    sReadOnly, kValid, kWidth, kWritable]
bind_loop outerLoop := wotsBody [0]
bind_loop innerLoop := wotsBody [1]

#check @wotsEntry.checked
#print wotsEntry.frame
#eval (wotsAddressSite, wotsDigitsSite, wotsChainAddressSite, wotsChainThSite, wotsKeyAddressSite, wotsKeyThSite)
#eval (outerLoop, innerLoop)
#eval Extracted.program.length
#eval wotsBody.localKinds
#eval wotsBody.parameterHomes

end LeanSphincsProof.Wots
