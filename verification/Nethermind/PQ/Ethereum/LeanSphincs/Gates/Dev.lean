import ExtractedImports
import Nethermind.PQ.Ethereum.LeanSphincs.Hashing
open CIL.Safety
open CIL (W32 W64)
namespace LeanSphincsProof.Fors

bind_method fors forsBody :=
  "System.Void Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN18Core::ForsPublicKey(System.Span`1<System.Byte>,System.UInt64,System.UInt32,System.ReadOnlySpan`1<System.Int32>,System.ReadOnlySpan`1<System.Byte>,System.Span`1<System.Byte>)"
bind_callee th thBody :=
  "System.Void Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN18Core::Th(System.ReadOnlySpan`1<System.Byte>,System.Int32,System.Span`1<System.Byte>)"
  from forsBody
bind_callee writeAddress writeAddressBody :=
  "System.Void Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN18Core::WriteAddress(System.Span`1<System.Byte>,System.Int32,System.UInt64,System.Int32,System.UInt32,System.UInt32,System.UInt32)"
  from forsBody
bind_callee climb climbBody :=
  "System.Void Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN18Core::Climb(System.Span`1<System.Byte>,System.Int32,System.UInt64,System.Int32,System.UInt32,System.UInt32,System.ReadOnlySpan`1<System.Byte>,System.Int32,System.Span`1<System.Byte>)"
  from forsBody
bind_callee writeBigEndian writeBigEndianBody :=
  "System.Void Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN18Core::WriteBigEndian(System.Span`1<System.Byte>,System.UInt64,System.Int32)"
  from writeAddressBody [0]

#eval (fors, th, writeAddress, climb, writeBigEndian)
#eval Extracted.program.map (·.code.length)
#check @SpanContents.load
#check @CheckedSpan.within

end LeanSphincsProof.Fors
