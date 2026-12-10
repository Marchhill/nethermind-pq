import Extracted
import CIL.Verification
import CIL.Safety.SymbolicExecution
import Nethermind.PQ.Ethereum.LeanSphincs.Model
open CIL.Safety

namespace LeanSphincsProof.PositionTree

private theorem masked_mod (x : Nat) : (x &&& 31) % 32 = x &&& 31 :=
  Nat.mod_eq_of_lt (Nat.and_lt_two_pow x (by decide : 31 < 2 ^ 5))

/-- `PositionTree` returns `positionTree` and leaves memory unchanged. -/
theorem correctness (memory : Memory) (index layer : BitVec 32) :
    invoke Extracted.program 32 0 [.scalar (.i32 index), .scalar (.i32 layer)] memory =
      .ok (memory, [.scalar (.i64 (positionTree index layer))]) := by
  by_cases top : layer = 2#32
  · cil_checked_steps [top, masked_mod]
    all_goals simp [positionTree, layerIndex, height, top, masked_mod]
  · cil_checked_steps [top, masked_mod]
    all_goals simp [positionTree, layerIndex, height, top, masked_mod]

#print axioms correctness

end LeanSphincsProof.PositionTree
