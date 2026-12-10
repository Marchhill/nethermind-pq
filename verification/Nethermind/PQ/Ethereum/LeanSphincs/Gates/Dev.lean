import Nethermind.PQ.Ethereum.LeanSphincs.Refinement

namespace LeanSphincsProof

open leanSphincs.Spec

/-- The blocks of `n + 1` elements of a list, the last possibly shorter. -/
private def blocks {α : Type} (n : Nat) : List α → List (List α)
  | [] => []
  | x :: xs => (x :: xs).take (n + 1) :: blocks n (xs.drop n)
termination_by xs => xs.length
decreasing_by simp only [List.length_drop, List.length_cons]; omega

private theorem go_eq {α : Type} (n : Nat) : ∀ (xs : List α) (acc₁ : Array α) (acc₂ : Array (List α)),
    0 < acc₁.size → acc₁.size ≤ n + 1 →
    List.toChunks.go (n + 1) xs acc₁ acc₂ =
      acc₂.toList ++ (acc₁.toList ++ xs.take (n + 1 - acc₁.size)) :: blocks n (xs.drop (n + 1 - acc₁.size))
  | [], acc₁, acc₂, _, _ => by
    simp [List.toChunks.go, blocks]
  | x :: xs, acc₁, acc₂, pos, le => by
    rw [List.toChunks.go]
    by_cases full : acc₁.size = n + 1
    · simp only [full, beq_self_eq_true, ite_true]
      rw [go_eq n xs _ _ (by simp) (by simp)]
      all_goals simp [full, blocks]
    · have notFull : (acc₁.size == n + 1) = false := by simpa using full
      simp only [notFull, Bool.false_eq_true, ite_false]
      rw [go_eq n xs _ _ (by simp) (by simp; omega)]
      have more : n + 1 - acc₁.size = (n - acc₁.size) + 1 := by omega
      simp [more, Array.size_push]

private theorem toChunks_eq_blocks {α : Type} (n : Nat) (xs : List α) : xs.toChunks (n + 1) = blocks n xs := by
  cases xs with
  | nil => simp [List.toChunks, blocks]
  | cons x xs =>
    simp only [List.toChunks]
    rw [go_eq n xs _ _ (by simp) (by simp)]
    simp [blocks]

private theorem blocks_range {α : Type} (n : Nat) :
    ∀ (h : Nat) (xs : List α), xs.length = (n + 1) * h →
      blocks n xs = (List.range h).map fun i => (xs.drop ((n + 1) * i)).take (n + 1)
  | 0, xs, long => by
    have : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using long)
    subst this; simp [blocks]
  | h + 1, [], long => by simp at long
  | h + 1, x :: xs, long => by
    rw [blocks, blocks_range n h (xs.drop n) (by simp at long ⊢; rw [Nat.mul_succ] at long; omega),
      List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, Nat.mul_zero, List.drop_zero, List.cons.injEq, true_and]
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply, List.drop_drop, Nat.succ_eq_add_one]
    have e : (n + 1) * (i + 1) = (n + (n + 1) * i) + 1 := by rw [Nat.mul_succ]; ac_rfl
    have e' : (n + 1) * (i + 1) = ((n + 1) * i + n) + 1 := by rw [Nat.mul_succ]; ac_rfl
    first
      | rw [e, List.drop_succ_cons]
      | rw [e', List.drop_succ_cons]

private theorem bit_iff (position : BitVec 32) (z : Nat) :
    ((position >>> z) &&& 1#32 = 0#32) ↔ position.toNat / 2 ^ z % 2 = 0 := by
  rw [← BitVec.toNat_inj, BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  simp [Nat.and_one_is_mod]

/-- `climbNode` is the specification's `climb` through the tree whose nodes are `th` at
    `(layer, tree, type, keyPair)`, from the node `start`, the leaf at `position` and the siblings of `pathBytes`. -/
theorem climbNode_eq (P : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (type keyPair position : BitVec 32)
    (pathBytes start : List (BitVec 8)) (height : Nat) (short : height ≤ 18) (long : pathBytes.length = 18 * height) :
    (climbNode P layer tree type keyPair position pathBytes height start).map (·.toNat.toUInt8) =
      climb (fun z i x => th (P.map (·.toNat.toUInt8)) (adrs layer.toNat tree.toNat type.toNat keyPair.toNat z i) x)
        (start.map (·.toNat.toUInt8)) position.toNat (chunks (pathBytes.map (·.toNat.toUInt8)) N) := by
  have pieces : chunks (pathBytes.map (·.toNat.toUInt8)) N =
      (List.range height).map fun i => ((pathBytes.map (·.toNat.toUInt8)).drop (18 * i)).take 18 := by
    rw [chunks, N, show (18 : Nat) = 17 + 1 from rfl, toChunks_eq_blocks]
    exact blocks_range 17 height _ (by simp [long])
  rw [pieces, climb]
  suffices step : ∀ h, h ≤ height →
      (climbNode P layer tree type keyPair position pathBytes h start).map (·.toNat.toUInt8) =
        (((List.range h).map fun i => ((pathBytes.map (·.toNat.toUInt8)).drop (18 * i)).take 18).zipIdx.foldlM
          (m := Id) (fun value (sibling, z) =>
            th (P.map (·.toNat.toUInt8))
              (adrs layer.toNat tree.toNat type.toNat keyPair.toNat (z + 1) (position.toNat / 2 ^ (z + 1)))
              (if position.toNat / 2 ^ z % 2 = 0 then value ++ sibling else sibling ++ value))
          (start.map (·.toNat.toUInt8))) from step height (Nat.le_refl _)
  intro h
  induction h with
  | zero => intro _; rfl
  | succ h ih =>
    intro le
    rw [List.range_succ, List.map_append, List.zipIdx_append, List.foldlM_append, ← ih (by omega)]
    simp only [List.map_cons, List.map_nil, List.length_map, List.length_range, List.zipIdx_cons, List.zipIdx_nil,
      Nat.zero_add, List.foldlM_cons, List.foldlM_nil]
    show _ = th _ _ _
    rw [climbNode, climbStep]
    apply thBytes_eq
    have word2 : (BitVec.ofNat 32 (h + 1)).toNat = h + 1 := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have word3 : (position >>> (h + 1)).toNat = position.toNat / 2 ^ (h + 1) := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rw [List.map_append, List.map_append, addressBytes_eq, word2, word3]
    by_cases bit : (position >>> h) &&& 1#32 = 0#32
    · rw [ite_eq_left bit, ite_eq_left ((bit_iff position h).mp bit)]
      simp [List.map_take, List.map_drop]
    · rw [ite_eq_right bit, ite_eq_right (fun e => bit ((bit_iff position h).mpr e))]
      simp [List.map_take, List.map_drop]

#print axioms climbNode_eq

end LeanSphincsProof
