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
namespace LeanSphincsProof.Digits

bind_entry entry (initial : Memory) (hash digits : SpanView)
    (formed : initial.WellFormed) (valid : hash.validate initial = .ok ())
    (width : hash.width = 1) (readOnly : hash.writable = false)
    (valid' : digits.validate initial = .ok ())
    (width' : digits.width = 4) (writable : digits.writable = true) := Extracted.method0
  with [.bufferSpan hash, .bufferSpan digits] from initial
  allocating formed simplifying [valid, width, readOnly, valid', width', writable]
bind_loop loop := Extracted.method0

/-- The digit the loop body computes is `digit`. -/
private theorem digit_eq (bytes : List (BitVec 8)) (k : BitVec 32)
    (half : (k.sshiftRight 1).toNat < bytes.length) (halved : (k.sshiftRight 1).toNat = k.toNat / 2) :
    ((BitVec.setWidth 32 (bytes[(BitVec.sshiftRight k 1).toNat]'half)).sshiftRight
        (BitVec.toNat (4 - 4 * (k &&& 1) &&& 31 : BitVec 32) % 32) &&& 15) = digit bytes k.toNat := by
  have amount : BitVec.toNat (4 - 4 * (k &&& 1) &&& 31 : BitVec 32) % 32 = 4 - 4 * (k.toNat % 2) := by
    have one : (k &&& 1).toNat = k.toNat % 2 := by
      rw [BitVec.toNat_and, show BitVec.toNat (1 : BitVec 32) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    have scaled : (4 - 4 * (k &&& 1) : BitVec 32).toNat = 4 - 4 * (k.toNat % 2) := by
      have := Nat.mod_lt k.toNat (show 0 < 2 by decide)
      bv_omega
    rw [BitVec.toNat_and, scaled, show BitVec.toNat (31 : BitVec 32) = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    have := Nat.mod_lt k.toNat (show 0 < 2 by decide)
    omega
  have positive : (BitVec.setWidth 32 (bytes[(BitVec.sshiftRight k 1).toNat]'half)).msb = false := by
    rw [BitVec.msb_eq_decide]; simp; omega
  rw [amount, BitVec.sshiftRight_eq_of_msb_false positive]
  apply BitVec.eq_of_toNat_eq
  have fetched : bytes[(BitVec.sshiftRight k 1).toNat]'half = bytes.getD (k.toNat / 2) 0 := by
    simp [List.getD_eq_getElem?_getD, ← halved, List.getElem?_eq_getElem half]
  rw [fetched]
  rw [BitVec.toNat_and, show BitVec.toNat (15 : BitVec 32) = 2 ^ 4 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  simp only [digit, BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have small := (bytes.getD (k.toNat / 2) 0).isLt
  rw [Nat.mod_eq_of_lt (show (bytes.getD (k.toNat / 2) 0).toNat < 2 ^ 32 by omega)]
  have bounded : (bytes.getD (k.toNat / 2) 0).toNat >>> (4 - 4 * (k.toNat % 2)) % 2 ^ 4 < 2 ^ 32 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)
  rw [Nat.mod_eq_of_lt bounded]

private abbrev State (initial : Memory) (hash digits : SpanView) (base home0 home1 home2 : Reference) :=
  FrameState [(base, 4 * 36)] initial
    [.word32, .word32, .word32, .span 1 false, .span 4 true] (CIL.W32 × CIL.W32 × CIL.W32)
    (fun _ => [.bytes .word32 home0, .bytes .word32 home1, .bytes .word32 home2,
      .span 1 false (some hash), .span 4 true (some digits)])
    fun s => [some (.i32 s.1), some (.i32 s.2.1), some (.i32 s.2.2), none, none]

bind_cutpoint header (initial : Memory) (hash digits : SpanView) (base home0 home1 home2 : Reference)
    (state : State initial hash digits base home0 home1 home2) :=
  Extracted.method0 at loop.latch matching (· matches .blt _)
  with entry.frame initial hash digits home0 home1 home2,
    [.scalar (.i32 36#32), .scalar (.i32 state.values.2.1)], state.memory

private def invariant (initial : Memory) (hash digits : SpanView) (base home0 home1 home2 : Reference)
    (bytes : List (BitVec 8)) (state : State initial hash digits base home0 home1 home2) : Prop :=
  Filled state.memory base 4 (digitList bytes state.values.2.1.toNat) (36 - state.values.2.1.toNat) ∧
    state.values.1 = (digitList bytes state.values.2.1.toNat).sum ∧ state.values.2.1.toNat ≤ 36

/-- For an 18-byte or longer hash and a 36-int span apart from it with write authority, `Digits` writes
    `digitList bytes 36` to the span, returns their sum and changes no other caller byte. -/
theorem correctness (initial : Memory) (hash digits : SpanView) (bytes : List (BitVec 8)) (base : Reference)
    (formed : initial.WellFormed) (valid : hash.validate initial = .ok ())
    (readOnly : hash.writable = false) (contents : SpanContents initial hash 1 bytes)
    (long : 18 ≤ bytes.length)
    (valid' : digits.validate initial = .ok ()) (width' : digits.width = 4) (writable : digits.writable = true)
    (address : digits.reference = .address base) (fits : 36 ≤ digits.length)
    (room : Writable initial base 4 0 36) (apart : SpanApart hash (base, 4 * 36)) :
    ∃ fuel final, invoke Extracted.program fuel 0 [.bufferSpan hash, .bufferSpan digits] initial =
        .ok (final, [.scalar (.i32 (digitList bytes 36).sum)]) ∧
      Contents final base 4 (digitList bytes 36) ∧ Confined [(base, 4 * 36)] initial final := by
  obtain ⟨home0, home1, home2, entered, enter⟩ :=
    entry.checked initial hash digits formed valid contents.elementWidth readOnly valid' width' writable
  have old : base.allocation < initial.nextIdentity := by
    obtain ⟨reference, length, w, mode⟩ := digits
    simp only at address
    subst address
    exact formed.form_bound (SpanView.validate_reference_valid valid' (by simp at fits; omega))
  have span : CheckedSpan initial hash 1 false bytes := ⟨valid, readOnly, contents⟩
  refine invoke_loop_induction (by rfl) ?_ enter.setup (header initial hash digits base home0 home1 home2)
    (invariant initial hash digits base home0 home1 home2 bytes) (fun s => 36 - s.values.2.1.toNat)
    (fun start => ?_) ?_
  · cil_checked_side [valid, valid']
  · cil_loop_recurse start (0, 0, 0)
    case invariant => exact ⟨by simpa [digitList] using Filled.start room, by simp [digitList], by simp⟩
  rintro ⟨⟨s, k, d⟩, m, frame⟩ ⟨filled, summed, bounded⟩ recurse
  dsimp only at filled summed bounded
  by_cases exit : k.toNat = 36
  · obtain rfl : k = 36#32 := BitVec.eq_of_toNat_eq exit
    have stays : ¬ (36#32 : CIL.W32).toInt < (36#32 : CIL.W32).toInt := Int.lt_irrefl _
    cil_loop_finish [stays, summed]
  · have lower : k.toNat < 36 := by omega
    have checked := span.within formed frame
    have halved : (k.sshiftRight 1).toNat = k.toNat / 2 := by
      have positive : k.msb = false := by
        rw [BitVec.msb_eq_decide]; simp; omega
      simp [BitVec.sshiftRight_eq_of_msb_false positive, BitVec.toNat_ushiftRight,
        Nat.shiftRight_eq_div_pow]
    have half : (k.sshiftRight 1).toNat < bytes.length := by omega
    have inHash : (k.sshiftRight 1).toNat < hash.length := contents.length ▸ half
    obtain ⟨read, readItem, loaded⟩ := checked.contents.load checked.valid (width := 1) (by decide)
      (List.getElem?_eq_getElem half)
    have stores := fun v : CIL.W32 => frame.store 2 (.i32 v) rfl
    obtain ⟨upd, hstore, hframe, hbelow⟩ : ∃ upd : CIL.W32 → Memory,
        (∀ v, storeLocal m (.bytes .word32 home2) (.scalar (.i32 v)) = .ok (.bytes .word32 home2, upd v)) ∧
        (∀ v, LoopFrame [(base, 4 * 36)] initial (upd v)
          [.word32, .word32, .word32, .span 1 false, .span 4 true]
          [.bytes .word32 home0, .bytes .word32 home1, .bytes .word32 home2,
            .span 1 false (some hash), .span 4 true (some digits)]
          (knownLocals [some (.i32 s), some (.i32 k), some (.i32 v), none, none])) ∧
        ∀ v, MemoryBelow initial.nextIdentity m (upd v) :=
      ⟨fun v => (stores v).choose, fun v => (stores v).choose_spec.1,
        fun v => (stores v).choose_spec.2.1, fun v => (stores v).choose_spec.2.2⟩
    have frame2 := hframe ((BitVec.setWidth 32 (bytes[(BitVec.sshiftRight k 1).toNat]'half)).sshiftRight
        (BitVec.toNat (4 - 4 * (k &&& 1) &&& 31 : CIL.W32) % 32) &&& 15)
    have filled2 := filled.after_below (hbelow ((BitVec.setWidth 32 (bytes[(BitVec.sshiftRight k 1).toNat]'half)).sshiftRight
        (BitVec.toNat (4 - 4 * (k &&& 1) &&& 31 : CIL.W32) % 32) &&& 15)) old
    obtain ⟨m1, target, stored, pushed⟩ := filled2.write_next (by omega) ((BitVec.setWidth 32 (bytes[(BitVec.sshiftRight k 1).toNat]'half)).sshiftRight
        (BitVec.toNat (4 - 4 * (k &&& 1) &&& 31 : CIL.W32) % 32) &&& 15)
    simp only [digitList, List.length_map, List.length_range] at target stored
    have frame1 := frame2.write_element stored (List.mem_singleton_self _) lower old
    have itemGen : ∀ M : Memory, digits.validate M = .ok () →
        form M (base.element 4 k.toNat) = .ok (base.element 4 k.toNat) →
        digits.element M k.toNat = .ok (base.element 4 k.toNat) := fun M ok made => by
      simp only [Reference.element] at made
      simp [SpanView.element, ok, address, width', show k.toNat < digits.length by omega,
        Reference.element, made, Nat.mul_comm, Bind.bind, Except.bind]
    have itemAt := itemGen _ (frame2.caller_valid formed valid') (access_reference_valid _ _ _ _ _ target)
    have succ : (k + 1).toNat = k.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
    cil_loop_recurse recurse (s + ((BitVec.setWidth 32 (bytes[(BitVec.sshiftRight k 1).toNat]'half)).sshiftRight
        (BitVec.toNat (4 - 4 * (k &&& 1) &&& 31 : CIL.W32) % 32) &&& 15), k + 1, ((BitVec.setWidth 32 (bytes[(BitVec.sshiftRight k 1).toNat]'half)).sshiftRight
        (BitVec.toNat (4 - 4 * (k &&& 1) &&& 31 : CIL.W32) % 32) &&& 15))
      [hstore, frame2, itemAt, int_lt (count := 36#32) (by decide) (by simpa using lower), readItem,
        inHash, contents.elementWidth, loaded, width', writable, checked.valid,
        show k.toNat < digits.length by omega, step_stind_narrow_of_write .i4 stored]
    all_goals simp only [invariant, digit_eq bytes k half halved, succ]
    case invariant =>
      rw [show 36 - (k.toNat + 1) = 36 - k.toNat - 1 by omega]
      refine ⟨?_, ?_, by omega⟩
      · rw [digit_eq bytes k half halved] at pushed
        simpa [digitList, List.range_succ] using pushed
      · simp [digitList, List.range_succ, summed]
    case measure => omega
#print axioms correctness

end LeanSphincsProof.Digits
