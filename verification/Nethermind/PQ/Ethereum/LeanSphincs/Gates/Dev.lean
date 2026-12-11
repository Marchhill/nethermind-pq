import ExtractedImports
import Nethermind.PQ.Ethereum.LeanSphincs.Wots
open CIL.Safety
open CIL (W32 W64)
namespace LeanSphincsProof.Verify

#eval show IO Unit from do
  for (m, k) in Extracted.program.zipIdx do
    IO.println s!"method {k} locals {repr m.locals}"
    for (i, n) in m.code.zipIdx do
      let text := (toString (repr i)).replace "\n" " "
      let words := (text.splitOn " ").filter (· ≠ "")
      let short := " ".intercalate words
      let names := (short.splitOn "name := ").drop 1 |>.map (fun s => (s.splitOn ",").headD "")
      IO.println s!"{k}.{n}: {short.take 90} {names}"

end LeanSphincsProof.Verify
