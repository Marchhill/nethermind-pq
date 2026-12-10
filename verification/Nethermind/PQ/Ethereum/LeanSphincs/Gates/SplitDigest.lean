import Extracted
import CIL.Verification
import CIL.StructuralLabels
import CIL.Safety.LoopScaffold
import CIL.Safety.LoopFrames
import CIL.Safety.SpanWrites
import CIL.Safety.SpanContents
import CIL.Safety.LoopCallerFacts
import CIL.Safety.SpanViewLemmas
import Nethermind.PQ.Ethereum.LeanSphincs.Model
open CIL.Safety
namespace LeanSphincsProof.SplitDigest
bind_entry entry (initial : Memory) (hash indices : SpanView)
    (formed : initial.WellFormed) (valid : hash.validate initial = .ok ())
    (width : hash.width = 1) (readOnly : hash.writable = false)
    (valid' : indices.validate initial = .ok ())
    (width' : indices.width = 4) (writable : indices.writable = true) := Extracted.method0
  with [.bufferSpan hash, .bufferSpan indices] from initial
  allocating formed simplifying [valid, width, readOnly, valid', width', writable]
bind_loop loop := Extracted.method0

/-- The leaf index the IL assembles from bytes 20 to 23. -/
private theorem leaf_bits (a b c d : BitVec 8) :
    ((a.setWidth 32 <<< 16 ||| b.setWidth 32 <<< 8 ||| c.setWidth 32) &&& 0x7FFFFF#32) <<< 5 |||
        d.setWidth 32 &&& 31#32 =
      BitVec.ofNat 32 ((a.toNat * 65536 + b.toNat * 256 + c.toNat) % 2 ^ 23 * 32 + d.toNat % 32) := by
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt; have hd := d.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_or, BitVec.toNat_and, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show a.toNat < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show b.toNat < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt (show c.toNat < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show d.toNat < 2 ^ 32 by omega),
    show (8388607 : Nat) % 2 ^ 32 = 2 ^ 23 - 1 from rfl, show (31 : Nat) % 2 ^ 32 = 2 ^ 5 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
  rw [show a.toNat <<< 16 = a.toNat <<< 8 <<< 8 from Nat.shiftLeft_add _ 8 8,
    Nat.mod_eq_of_lt (show a.toNat <<< 8 <<< 8 < 2 ^ 32 by simp only [Nat.shiftLeft_eq]; omega),
    Nat.mod_eq_of_lt (show b.toNat <<< 8 < 2 ^ 32 by simp only [Nat.shiftLeft_eq]; omega),
    ← Nat.shiftLeft_or_distrib, ← Nat.shiftLeft_add_eq_or_of_lt hb,
    ← Nat.shiftLeft_add_eq_or_of_lt hc]
  have low : (a.toNat <<< 8 + b.toNat) <<< 8 + c.toNat = a.toNat * 65536 + b.toNat * 256 + c.toNat := by
    simp only [Nat.shiftLeft_eq]; omega
  rw [low]
  have small := Nat.mod_lt (a.toNat * 65536 + b.toNat * 256 + c.toNat) (show 0 < 2 ^ 23 by decide)
  rw [Nat.mod_eq_of_lt (show ((a.toNat * 65536 + b.toNat * 256 + c.toNat) % 2 ^ 23) <<< 5 < 2 ^ 32 by
      simp only [Nat.shiftLeft_eq]; omega),
    ← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt _ (by decide : 0 < 2 ^ 5)), Nat.shiftLeft_eq]
  have := Nat.mod_lt d.toNat (show 0 < 2 ^ 5 by decide)
  rw [Nat.mod_eq_of_lt (show (a.toNat * 65536 + b.toNat * 256 + c.toNat) % 2 ^ 23 * 32 + d.toNat % 32 < 2 ^ 32
    by omega)]

/-- A FORS index the IL takes from two bytes. -/
private theorem fors_bits (a b : BitVec 8) (s : Nat) :
    (a.setWidth 32 <<< 8 ||| b.setWidth 32).sshiftRight s &&& 1023#32 =
      BitVec.ofNat 32 ((a.toNat * 256 + b.toNat) >>> s % 1024) := by
  have ha := a.isLt; have hb := b.isLt
  have pair : a.setWidth 32 <<< 8 ||| b.setWidth 32 = BitVec.ofNat 32 (a.toNat * 256 + b.toNat) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show a.toNat < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show b.toNat < 2 ^ 32 by omega),
      Nat.mod_eq_of_lt (show a.toNat <<< 8 < 2 ^ 32 by simp only [Nat.shiftLeft_eq]; omega),
      ← Nat.shiftLeft_add_eq_or_of_lt hb, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (show a.toNat * 256 + b.toNat < 2 ^ 32 by omega)]
  have positive : (BitVec.ofNat 32 (a.toNat * 256 + b.toNat)).msb = false := by
    rw [BitVec.msb_eq_decide]; simp; omega
  rw [pair, BitVec.sshiftRight_eq_of_msb_false positive]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show a.toNat * 256 + b.toNat < 2 ^ 32 by omega),
    show (1023 : Nat) % 2 ^ 32 = 2 ^ 10 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt (show (a.toNat * 256 + b.toNat) >>> s % 2 ^ 10 < 2 ^ 32 from
      Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))]

/-- The shift of FORS index `k` within its two bytes. -/
private theorem fors_shift (k : BitVec 32) (lower : k.toNat < 16) :
    (6 - (10 * k &&& 7) &&& 31 : BitVec 32).toNat % 32 = 6 - 10 * k.toNat % 8 := by
  have ten : (10 * k).toNat = 10 * k.toNat := by bv_omega
  have low : (10 * k &&& 7).toNat = 10 * k.toNat % 8 := by
    rw [BitVec.toNat_and, ten, show BitVec.toNat (7 : BitVec 32) = 2 ^ 3 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have even : 10 * k.toNat % 8 ≤ 6 := by omega
  have diff : (6 - (10 * k &&& 7) : BitVec 32).toNat = 6 - 10 * k.toNat % 8 := by
    rw [BitVec.toNat_sub, low]; simp; omega
  rw [BitVec.toNat_and, diff, show BitVec.toNat (31 : BitVec 32) = 2 ^ 5 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- The first byte of FORS index `k`. -/
private theorem at0 (k : BitVec 32) (lower : k.toNat < 16) : ((10 * k).sshiftRight 3).toNat = 10 * k.toNat / 8 := by
  have ten : (10 * k).toNat = 10 * k.toNat := by bv_omega
  have positive : (10 * k).msb = false := by
    rw [BitVec.msb_eq_decide, ten]; simp; omega
  rw [BitVec.sshiftRight_eq_of_msb_false positive, BitVec.toNat_ushiftRight, ten, Nat.shiftRight_eq_div_pow]

/-- The second byte of FORS index `k`. -/
private theorem at1 (k : BitVec 32) (lower : k.toNat < 16) :
    ((10 * k).sshiftRight 3 + 1).toNat = 10 * k.toNat / 8 + 1 := by
  rw [BitVec.toNat_add, at0 k lower]; simp; omega

private abbrev State (initial : Memory) (hash indices : SpanView) (base home : Reference) :=
  FrameState [(base, 4 * 16)] initial [.word32, .span 1 false, .span 4 true] CIL.W32
    (fun _ => [.bytes .word32 home, .span 1 false (some hash), .span 4 true (some indices)])
    fun k => [some (.i32 k), none, none]

bind_cutpoint header (initial : Memory) (hash indices : SpanView) (base home : Reference)
    (state : State initial hash indices base home) :=
  Extracted.method0 at loop.latch matching (· matches .blt _)
  with entry.frame initial hash indices home, [.scalar (.i32 16#32), .scalar (.i32 state.values)], state.memory

private def invariant (initial : Memory) (hash indices : SpanView) (base home : Reference)
    (bytes : List (BitVec 8)) (state : State initial hash indices base home) : Prop :=
  Filled state.memory base 4 (forsIndices bytes state.values.toNat) (16 - state.values.toNat) ∧
    state.values.toNat ≤ 16

/-- For a hash of at least 24 bytes and a 16-int span apart from it with write authority, `SplitDigest` writes
    `forsIndices bytes 16` to the span, returns `leafIndex bytes` and changes no other caller byte. -/
theorem correctness (initial : Memory) (hash indices : SpanView) (bytes : List (BitVec 8)) (base : Reference)
    (formed : initial.WellFormed) (valid : hash.validate initial = .ok ())
    (readOnly : hash.writable = false) (contents : SpanContents initial hash 1 bytes)
    (long : 24 ≤ bytes.length)
    (valid' : indices.validate initial = .ok ())
    (width' : indices.width = 4) (writable : indices.writable = true)
    (address : indices.reference = .address base) (fits : 16 ≤ indices.length)
    (room : Writable initial base 4 0 16) (apart : SpanApart hash (base, 4 * 16)) :
    ∃ fuel final, invoke Extracted.program fuel 0 [.bufferSpan hash, .bufferSpan indices] initial =
        .ok (final, [.scalar (.i32 (leafIndex bytes))]) ∧
      Contents final base 4 (forsIndices bytes 16) ∧ Confined [(base, 4 * 16)] initial final := by
  obtain ⟨home, entered, enter⟩ :=
    entry.checked initial hash indices formed valid contents.elementWidth readOnly valid' width' writable
  have old : base.allocation < initial.nextIdentity := by
    obtain ⟨reference, length, w, mode⟩ := indices
    simp only at address
    subst address
    exact formed.form_bound (SpanView.validate_reference_valid valid' (by simp at fits; omega))
  have span : CheckedSpan initial hash 1 false bytes := ⟨valid, readOnly, contents⟩
  refine invoke_loop_induction (by rfl) ?_ enter.setup (header initial hash indices base home)
    (invariant initial hash indices base home bytes) (fun s => 16 - s.values.toNat)
    (fun start => ?_) ?_
  · cil_checked_side [valid, valid']
  · cil_loop_recurse start 0
    case invariant => exact ⟨by simpa [forsIndices] using Filled.start room, by simp⟩
  rintro ⟨k, m, frame⟩ ⟨filled, bounded⟩ recurse
  dsimp only at filled bounded
  have checked := span.within formed frame
  by_cases exit : k.toNat = 16
  · obtain rfl : k = 16#32 := BitVec.eq_of_toNat_eq exit
    have stays : ¬ (16#32 : CIL.W32).toInt < (16#32 : CIL.W32).toInt := Int.lt_irrefl _
    have length := contents.length
    obtain ⟨r20, item20, load20⟩ := checked.contents.load checked.valid (width := 1) (by decide)
      (List.getElem?_eq_getElem (show 20 < bytes.length by omega))
    obtain ⟨r21, item21, load21⟩ := checked.contents.load checked.valid (width := 1) (by decide)
      (List.getElem?_eq_getElem (show 21 < bytes.length by omega))
    obtain ⟨r22, item22, load22⟩ := checked.contents.load checked.valid (width := 1) (by decide)
      (List.getElem?_eq_getElem (show 22 < bytes.length by omega))
    obtain ⟨r23, item23, load23⟩ := checked.contents.load checked.valid (width := 1) (by decide)
      (List.getElem?_eq_getElem (show 23 < bytes.length by omega))
    cil_loop_finish [stays, item20, load20, item21, load21, item22, load22, item23, load23,
      show 20 < hash.length by omega, show 21 < hash.length by omega, show 22 < hash.length by omega,
      show 23 < hash.length by omega, contents.elementWidth]
    have get (j : Nat) (inside : j < bytes.length) : bytes.getD j 0 = bytes[j] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside]
    rw [leafIndex, get 20 (by omega), get 21 (by omega), get 22 (by omega), get 23 (by omega), ← leaf_bits]
    rfl
  · have lower : k.toNat < 16 := by omega
    have length := contents.length
    have at0 := at0 k lower
    have at1 := at1 k lower
    obtain ⟨r0, item0, load0⟩ := checked.contents.load checked.valid (width := 1) (by decide)
      (List.getElem?_eq_getElem (show ((10 * k).sshiftRight 3).toNat < bytes.length by omega))
    obtain ⟨r1, item1, load1⟩ := checked.contents.load checked.valid (width := 1) (by decide)
      (List.getElem?_eq_getElem (show ((10 * k).sshiftRight 3 + 1).toNat < bytes.length by omega))
    obtain ⟨m1, target, stored, pushed⟩ := filled.write_next (by omega) (forsIndex bytes k.toNat)
    simp only [forsIndices, List.length_map, List.length_range] at target stored
    have frame1 := frame.write_element stored (List.mem_singleton_self _) lower old
    have get (j : Nat) (inside : j < bytes.length) : bytes.getD j 0 = bytes[j] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside]
    have value : (BitVec.setWidth 32 (bytes[((10 * k).sshiftRight 3).toNat]'(by omega)) <<< 8 |||
          BitVec.setWidth 32 (bytes[((10 * k).sshiftRight 3 + 1).toNat]'(by omega))).sshiftRight
          ((6 - (10 * k &&& 7) &&& 31 : CIL.W32).toNat % 32) &&& 1023#32 = forsIndex bytes k.toNat := by
      rw [fors_bits, fors_shift k lower, forsIndex]
      simp only [at0, at1, get _ (show 10 * k.toNat / 8 < bytes.length by omega),
        get _ (show 10 * k.toNat / 8 + 1 < bytes.length by omega)]
    rw [← value] at stored
    have current := frame.caller_valid formed valid'
    have item : indices.element m k.toNat = .ok (base.element 4 k.toNat) := by
      have made := access_reference_valid _ _ _ _ _ target
      simp only [Reference.element] at made
      simp [SpanView.element, current, address, width', show k.toNat < indices.length by omega,
        Reference.element, made, Nat.mul_comm, Bind.bind, Except.bind]
    have succ : (k + 1).toNat = k.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
    cil_loop_recurse recurse (k + 1) [int_lt (count := 16#32) (by decide) (by simpa using lower), item,
      width', writable, show k.toNat < indices.length by omega, item0, load0, item1, load1,
      show ((10 * k).sshiftRight 3).toNat < hash.length by omega,
      show ((10 * k).sshiftRight 3 + 1).toNat < hash.length by omega, contents.elementWidth,
      step_stind_narrow_of_write .i4 stored]
    all_goals simp only [invariant, succ]
    case invariant =>
      rw [show 16 - (k.toNat + 1) = 16 - k.toNat - 1 by omega]
      refine ⟨?_, by omega⟩
      simpa [forsIndices, List.range_succ] using pushed
    case measure => omega
#print axioms correctness

end LeanSphincsProof.SplitDigest
