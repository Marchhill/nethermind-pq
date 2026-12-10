import ExtractedImports
import Nethermind.PQ.Ethereum.LeanSphincs.Hashing
import CIL.Safety.StackLimitPreservation
open CIL.Safety
open CIL (W32 W64)
namespace LeanSphincsProof.Fors

#eval Extracted.program.length
#eval Extracted.program.map (fun m => (m.locals, m.declared.initLocals))
#eval (Extracted.program.map (fun m => m.code.zipIdx.map (fun (i, n) => s!"{n}: {repr i}")))

end LeanSphincsProof.Fors
