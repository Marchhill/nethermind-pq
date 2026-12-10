import Specs.LeanSphincs.Spec
import Nethermind.PQ.Ethereum.LeanSphincs.Model

/-!
# The words of `LeanSphincsN18Core` are the specification's numbers

For each of the three layers, the functions of `Model.lean` agree with `formal/Scheme/Spec.lean` of
ethereum/lean-sphincs: the heights are `LAYERS`, the layer offsets are where `verify` takes each layer's part of the
signature, and `Position` is `position`.
-/

namespace LeanSphincsProof

open leanSphincs.Spec

/-- `Height` is the height `LAYERS` gives each layer. -/
theorem height_eq (layer : Fin 3) : (height layer.val).toNat = LAYERS.getD layer 0 := by
  revert layer; decide

/-- `LayerOffset` is the offset of a layer's part in a signature: the randomizer, the FORS signature, then the parts
of the layers below, each `4 + V * N` bytes of WOTS+C signature and a path of `5 * N`. -/
theorem layerOffset_eq (layer : Fin 3) :
    (layerOffset layer.val).toNat = N + K * (A + 1) * N + layer * (4 + V * N + 5 * N) := by
  revert layer; decide

/-- `Position` is `position`: the tree and the leaf of a 32-bit index at each layer. -/
theorem position_eq (index : BitVec 32) (layer : Fin 3) :
    ((positionTree index layer.val).toNat, (positionLeaf index layer.val).toNat) =
      position index.toNat layer := by
  have small := index.isLt
  have low (x n : Nat) : x &&& (2 ^ n - 1) = x % 2 ^ n := Nat.and_two_pow_sub_one_eq_mod x n
  rcases layer with ⟨_ | _ | _ | _, bound⟩
  all_goals first
    | omega
    | simp only [positionTree, positionLeaf, layerIndex, height, position, LAYERS]
      simp
      simp only [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
      refine ⟨?_, ?_⟩
      · rw [Nat.mod_eq_of_lt (show index.toNat < 18446744073709551616 by omega)]
      · first | exact low _ 5 | exact low _ 18 | simp

#print axioms height_eq
#print axioms layerOffset_eq
#print axioms position_eq

end LeanSphincsProof
