import Extracted
import CIL.Verification
import CIL.StructuralLabels
import CIL.Safety.LoopScaffold
import CIL.Safety.LoopFrames
import CIL.Safety.SpanWrites
import CIL.Safety.LoopCallerFacts
import CIL.Safety.SpanViewLemmas
import Nethermind.PQ.Ethereum.LeanSphincs.Model
open CIL.Safety
open CIL (W32 W64)
namespace LeanSphincsProof.WriteBigEndian

bind_entry entry (initial : Memory) (view : SpanView) (v : W64) (n : W32)
    (formed : initial.WellFormed) (valid : view.validate initial = .ok ())
    (width : view.width = 1) (writable : view.writable = true) := Extracted.method0
  with [.bufferSpan view, .scalar (.i64 v), .scalar (.i32 n)] from initial
  allocating formed simplifying [valid, width, writable]
bind_loop loop := Extracted.method0


private abbrev State (initial : Memory) (view : SpanView) (base home : Reference) (n : W32) :=
  FrameState [(base, 1 * n.toNat)] initial [.word32, .span 1 true] W32
    (fun _ => [.bytes .word32 home, .span 1 true (some view)]) fun k => [some (.i32 k), none]

bind_cutpoint header (initial : Memory) (view : SpanView) (base home : Reference) (n : W32)
    (state : State initial view base home n) :=
  Extracted.method0 at loop.latch matching (· matches .blt _)
  with entry.frame initial view home, [.scalar (.i32 n), .scalar (.i32 state.values)], state.memory

private theorem shift_eq (n k : W32) (small : n.toNat ≤ 8) (lower : k.toNat < n.toNat) :
    (8 * (n - 1 - k) &&& 63#32).toNat % 64 = 8 * (n.toNat - 1 - k.toNat) := by
  have scaled : (8 * (n - 1 - k)).toNat = 8 * (n.toNat - 1 - k.toNat) := by bv_omega
  rw [BitVec.toNat_and, scaled, show (63#32).toNat = 2 ^ 6 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

private def invariant (initial : Memory) (view : SpanView) (base home : Reference) (v : W64) (n : W32)
    (state : State initial view base home n) : Prop :=
  Filled state.memory base 1 (bigEndian v n.toNat state.values.toNat) (n.toNat - state.values.toNat) ∧
    state.values.toNat ≤ n.toNat

/-- For a writable byte span with write authority over its first `width ≤ 8` bytes, `WriteBigEndian` writes
    `bigEndian value width width` there and changes no other caller byte. -/
theorem correctness (initial : Memory) (view : SpanView) (base : Reference) (v : W64) (n : W32)
    (formed : initial.WellFormed) (valid : view.validate initial = .ok ())
    (width : view.width = 1) (writable : view.writable = true) (address : view.reference = .address base)
    (small : n.toNat ≤ 8) (fits : n.toNat ≤ view.length)
    (room : Writable initial base 1 0 n.toNat) :
    ∃ fuel final, invoke Extracted.program fuel 0
        [.bufferSpan view, .scalar (.i64 v), .scalar (.i32 n)] initial = .ok (final, []) ∧
      Contents final base 1 (bigEndian v n.toNat n.toNat) ∧
      Confined [(base, 1 * n.toNat)] initial final := by
  obtain ⟨home, entered, enter⟩ := entry.checked initial view v n formed valid width writable
  have old : 0 < n.toNat → base.allocation < initial.nextIdentity := fun positive => by
    obtain ⟨reference, length, w, mode⟩ := view
    simp only at address
    subst address
    exact formed.form_bound (SpanView.validate_reference_valid valid (by simp at fits; omega))
  refine invoke_loop_induction (by rfl) ?_ enter.setup (header initial view base home n)
    (invariant initial view base home v n) (fun s => n.toNat - s.values.toNat) (fun start => ?_) ?_
  · cil_checked_side [valid]
  · cil_loop_recurse start 0
    case invariant => exact ⟨by simpa [bigEndian] using Filled.start room, by simp⟩
  rintro ⟨k, m, frame⟩ ⟨filled, bounded⟩ recurse
  dsimp only at filled bounded
  by_cases exit : k.toNat = n.toNat
  · obtain rfl : k = n := BitVec.eq_of_toNat_eq exit
    have stays : ¬ k.toInt < k.toInt := Int.lt_irrefl _
    cil_loop_finish [stays]
    by_cases empty : k.toNat = 0
    · simp only [bigEndian, empty, List.range_zero, List.map_nil]; exact Contents.nil
    · exact filled.1.after_below exitBelow (old (by omega))
  · have lower : k.toNat < n.toNat := by omega
    obtain ⟨m1, target, stored, pushed⟩ := filled.write_next (by omega) (bigEndianByte v n.toNat k.toNat)
    simp only [bigEndian, List.length_map, List.length_range] at target stored
    have frame1 := frame.write_element stored (List.mem_singleton_self _) lower (old (by omega))
    have current := frame.caller_valid formed valid
    have item : view.element m k.toNat = .ok (base.element 1 k.toNat) := by
      have made := access_reference_valid _ _ _ _ _ target
      simp only [Reference.element, Nat.one_mul] at made
      simp [SpanView.element, current, address, width, show k.toNat < view.length by omega,
        Reference.element, made, Bind.bind, Except.bind]
    have stored' : write m (base.element 1 k.toNat) (numberBytes (BitVec.setWidth 32
        (BitVec.setWidth 8 (v >>> ((8 * (n - 1 - k) &&& 63#32).toNat % 64)))).toNat 1) 1 = .ok m1 := by
      rw [shift_eq n k small lower]
      have narrow : ∀ x : Nat, x % 256 % 4294967296 = x % 256 := fun x => Nat.mod_eq_of_lt (by omega)
      simpa [bigEndianByte, BitVec.toNat_setWidth, narrow] using stored
    cil_loop_recurse recurse (k + 1) [int_lt (by omega) lower, item, width, writable,
      show k.toNat < view.length by omega, step_stind_narrow_of_write .i1 stored']
    all_goals simp only [invariant, toNat_succ lower]
    case invariant =>
      rw [show n.toNat - (k.toNat + 1) = n.toNat - k.toNat - 1 by omega]
      refine ⟨?_, by omega⟩
      simpa [bigEndian, List.range_succ] using pushed.after_below storedBelow (old (by omega))
    case measure => omega

#print axioms correctness

end LeanSphincsProof.WriteBigEndian
