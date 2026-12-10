import Specs.LeanSphincs.Spec
import Nethermind.PQ.Ethereum.LeanSphincs.Model

/-!
# The words of `LeanSphincsN18Core` are the specification's numbers

For each of the three layers, the functions of `Model.lean` agree with `formal/Scheme/Spec.lean` of
ethereum/lean-sphincs: the heights are `LAYERS`, the layer offsets are where `verify` takes each layer's part of the
signature, `Position` is `position`, `WriteBigEndian` writes `be`, and
`Digits` writes the digits `digits` takes from the hash.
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

/-- The bytes `WriteBigEndian` writes are `be`. -/
theorem bigEndian_eq (value : BitVec 64) (width : Nat) :
    (bigEndian value width width).map (·.toNat.toUInt8) = be width value.toNat := by
  unfold bigEndian be
  rw [List.range_eq_range', List.reverse_range', List.map_map, List.map_map, ← List.range_eq_range']
  refine List.map_congr_left fun i mem => ?_
  simp only [List.mem_range] at mem
  simp only [Function.comp, bigEndianByte, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]
  rw [show 0 + width - 1 - i = width - 1 - i by omega, Nat.pow_mul]
  apply UInt8.toNat_inj.mp
  simp

#print axioms bigEndian_eq

private theorem foldl_digits (bs : Bytes) (a : Nat) :
    bs.foldl (fun n byte ↦ 256 * n + byte.toNat) a = a * 256 ^ bs.length + toNat bs := by
  induction bs generalizing a with
  | nil => simp [toNat]
  | cons b bs ih =>
    simp only [List.foldl_cons, toNat, List.length_cons] at ih ⊢
    rw [ih, ih (0 * 256 + b.toNat), Nat.pow_succ]
    simp only [Nat.zero_mul, Nat.zero_add]
    rw [Nat.add_mul, Nat.mul_comm 256 a, Nat.mul_assoc, Nat.mul_comm 256 (256 ^ bs.length), Nat.add_assoc]

private theorem toNat_cons (b : UInt8) (bs : Bytes) : toNat (b :: bs) = b.toNat * 256 ^ bs.length + toNat bs := by
  have := foldl_digits bs b.toNat
  simp only [toNat, List.foldl_cons, Nat.mul_zero, Nat.zero_add] at this ⊢
  exact this

private theorem toNat_lt (bs : Bytes) : toNat bs < 256 ^ bs.length := by
  induction bs with
  | nil => simp [toNat]
  | cons b bs ih =>
    rw [toNat_cons, List.length_cons, Nat.pow_succ]
    have small : b.toNat < 256 := b.toNat_lt
    have := Nat.mul_le_mul_right (256 ^ bs.length) (show b.toNat + 1 ≤ 256 by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    rw [Nat.mul_comm (256 ^ bs.length) 256]
    omega

/-- Byte `j` of a big-endian string is its number's base-256 digit at `length - 1 - j`. -/
private theorem toNat_byte (bs : Bytes) (j : Nat) (inside : j < bs.length) :
    toNat bs / 256 ^ (bs.length - 1 - j) % 256 = (bs[j]'inside).toNat := by
  induction bs generalizing j with
  | nil => simp at inside
  | cons b bs ih =>
    rw [toNat_cons]
    have small : b.toNat < 256 := b.toNat_lt
    have rest := toNat_lt bs
    cases j with
    | zero =>
      simp only [List.length_cons, Nat.add_sub_cancel, Nat.sub_zero, List.getElem_cons_zero]
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)),
        Nat.div_eq_of_lt rest, Nat.zero_add, Nat.mod_eq_of_lt small]
    | succ j =>
      simp only [List.length_cons, List.getElem_cons_succ] at inside ⊢
      have lower : j < bs.length := by omega
      rw [show bs.length + 1 - 1 - (j + 1) = bs.length - 1 - j by omega]
      have split : 256 ^ bs.length = 256 ^ (bs.length - 1 - j) * 256 ^ (j + 1) := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [split, ← Nat.mul_assoc, Nat.mul_right_comm, Nat.add_comm,
        Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide) : 0 < 256 ^ (bs.length - 1 - j)),
        Nat.pow_succ, ← Nat.mul_assoc, Nat.add_mul_mod_self_right]
      exact ih j lower

/-- The digits `Digits` writes from a 32-byte hash are those `digits` takes from its number. -/
theorem digit_eq (bytes : List (BitVec 8)) (long : bytes.length = 32) (i : Nat) (inside : i < 64) :
    (digit bytes i).toNat = toNat (bytes.map (·.toNat.toUInt8)) / 2 ^ (256 - 4 * (i + 1)) % 16 := by
  have lower : i / 2 < (bytes.map (·.toNat.toUInt8)).length := by simp; omega
  have byte := toNat_byte _ (i / 2) lower
  simp only [List.length_map, long, List.getElem_map] at byte
  have exact : ((bytes[i / 2]'(by omega)).toNat.toUInt8).toNat = (bytes[i / 2]'(by omega)).toNat := by
    have := (bytes[i / 2]'(by omega)).isLt
    simp
  rw [exact] at byte
  have fetched : bytes.getD (i / 2) 0 = bytes[i / 2]'(by omega) := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i / 2 < bytes.length by omega)]
  have small := (bytes[i / 2]'(by omega)).isLt
  simp only [digit, fetched, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))]
  have shift : 256 - 4 * (i + 1) = 8 * (32 - 1 - i / 2) + 4 * (1 - i % 2) := by omega
  rw [shift, Nat.pow_add, Nat.pow_mul, show (2 : Nat) ^ 8 = 256 by rfl, ← Nat.div_div_eq_div_mul, ← byte]
  rcases Nat.mod_two_eq_zero_or_one i with even | odd
  · rw [even]
    simp only [Nat.mul_zero, Nat.sub_zero, Nat.mul_one, show (2 : Nat) ^ 4 = 16 by rfl]
    rw [← Nat.mod_mul_right_div_self]
    simp
    exact Nat.mod_mul_right_div_self _ 16 16
  · rw [odd]
    simp only [Nat.sub_self, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
    exact Nat.mod_mod_of_dvd _ (by decide)

#print axioms digit_eq

end LeanSphincsProof
