import ExtractedImports
import Nethermind.PQ.Ethereum.LeanSphincs.Hashing
open CIL.Safety
open CIL (W32 W64)
namespace LeanSphincsProof.Fors

bind_method fors forsBody :=
  "System.Void Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN18Core::ForsPublicKey(System.Span`1<System.Byte>,System.UInt64,System.UInt32,System.ReadOnlySpan`1<System.Int32>,System.ReadOnlySpan`1<System.Byte>,System.Span`1<System.Byte>)"

bind_entry forsEntry (memory : Memory) (buffer : SpanView) (tree : W64) (leaf : W32) (indices opening key : SpanView)
    (formed : memory.WellFormed) (valid : buffer.validate memory = .ok ()) (width : buffer.width = 1)
    (writable : buffer.writable = true) (iValid : indices.validate memory = .ok ()) (iWidth : indices.width = 4)
    (iReadOnly : indices.writable = false) (oValid : opening.validate memory = .ok ()) (oWidth : opening.width = 1)
    (oReadOnly : opening.writable = false) (kValid : key.validate memory = .ok ()) (kWidth : key.width = 1)
    (kWritable : key.writable = true) :=
  forsBody with [.bufferSpan buffer, .scalar (.i64 tree), .scalar (.i32 leaf), .bufferSpan indices,
    .bufferSpan opening, .bufferSpan key]
  from memory allocating formed simplifying [valid, width, writable, iValid, iWidth, iReadOnly, oValid, oWidth,
    oReadOnly, kValid, kWidth, kWritable]
bind_loop forsLoop := forsBody

#print forsEntry.frame
#check @forsEntry.checked
#eval forsBody.locals
#eval (forsBody.code.zipIdx.filter (fun (_, n) => n ≥ 49)).map (fun (i, n) => s!"{n}: {(repr i).pretty.take 60}")
#check @forsLoop.latch

end LeanSphincsProof.Fors
