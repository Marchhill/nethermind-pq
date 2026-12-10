import CIL.Verification
import CIL.MethodIdentity
import CIL.StructuralLabels
import CIL.Safety.LoopScaffold
import CIL.Safety.LoopFrames
import CIL.Safety.SpanWrites
import CIL.Safety.LoopCallerFacts
import CIL.Safety.SpanViewLemmas
import Nethermind.PQ.Ethereum.LeanSphincs.Model

/-!
# Contracts of the helpers other methods call

A gate extracts its method together with the methods it calls, so a callee's proof is checked again in each gate that
calls it. The callee's contract is stated once here, and a command proves it against the gate's own extraction.
-/

open CIL.Safety
open CIL (W32 W64)
namespace LeanSphincsProof

/-- `WriteBigEndian(target, value, width)`: for a writable byte span at `base` with write authority over its first
    `width ≤ 8` bytes, writes `bigEndian value width width` there and changes no other caller byte. -/
def writeBigEndianContract : MethodContract (SpanView × Reference × W64 × W32) Unit where
  args := fun (view, _, v, n) => [.bufferSpan view, .scalar (.i64 v), .scalar (.i32 n)]
  results _ := []
  pre := fun (view, base, _, n) memory => memory.WellFormed ∧ view.validate memory = .ok () ∧
    view.width = 1 ∧ view.writable = true ∧ view.reference = .address base ∧ n.toNat ≤ 8 ∧
    n.toNat ≤ view.length ∧ Writable memory base 1 0 n.toNat
  footprint := fun (_, base, _, n) => [(base, 1 * n.toNat)]
  post := fun (_, base, v, n) _ final _ => Contents final base 1 (bigEndian v n.toNat n.toNat)

/-- The shift that selects byte `k` of a `width`-byte big-endian word, as the IL masks it. -/
theorem writeBigEndian_shift (n k : W32) (small : n.toNat ≤ 8) (lower : k.toNat < n.toNat) :
    (8 * (n - 1 - k) &&& 63#32).toNat % 64 = 8 * (n.toNat - 1 - k.toNat) := by
  have scaled : (8 * (n - 1 - k)).toNat = 8 * (n.toNat - 1 - k.toNat) := by bv_omega
  rw [BitVec.toNat_and, scaled, show (63#32).toNat = 2 ^ 6 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- `prove_write_big_endian holds callee body` proves `holds : writeBigEndianContract.Holds Extracted.program callee`
    for the gate's extraction, where `bind_method` or `bind_callee` bound `callee` and `body` to `WriteBigEndian`. -/
syntax "prove_write_big_endian " ident ident ident : command

open Lean Elab Command in
set_option hygiene false in
elab_rules : command
  | `(prove_write_big_endian $holds $callee $body) => do
    elabCommand (← `(
      bind_entry wbeEntry (initial : Memory) (view : SpanView) (v : CIL.W64) (n : CIL.W32)
          (formed : initial.WellFormed) (valid : view.validate initial = .ok ())
          (width : view.width = 1) (writable : view.writable = true) := $body
        with [.bufferSpan view, .scalar (.i64 v), .scalar (.i32 n)] from initial
        allocating formed simplifying [valid, width, writable]))
    elabCommand (← `(bind_loop wbeLoop := $body))
    elabCommand (← `(
      private abbrev WbeState (initial : Memory) (view : SpanView) (base home : Reference) (n : CIL.W32) :=
        FrameState [(base, 1 * n.toNat)] initial [.word32, .span 1 true] CIL.W32
          (fun _ => [.bytes .word32 home, .span 1 true (some view)]) fun k => [some (.i32 k), none]))
    elabCommand (← `(
      bind_cutpoint wbeHeader (initial : Memory) (view : SpanView) (base home : Reference) (n : CIL.W32)
          (state : WbeState initial view base home n) :=
        $body at wbeLoop.latch matching (· matches .blt _)
        with wbeEntry.frame initial view home, [.scalar (.i32 n), .scalar (.i32 state.values)], state.memory))
    elabCommand (← `(
      private def wbeInvariant (initial : Memory) (view : SpanView) (base home : Reference) (v : CIL.W64) (n : CIL.W32)
          (state : WbeState initial view base home n) : Prop :=
        Filled state.memory base 1 (bigEndian v n.toNat state.values.toNat) (n.toNat - state.values.toNat) ∧
          state.values.toNat ≤ n.toNat))
    elabCommand (← `(
      private theorem wbeCorrect (initial : Memory) (view : SpanView) (base : Reference) (v : CIL.W64) (n : CIL.W32)
          (formed : initial.WellFormed) (valid : view.validate initial = .ok ())
          (width : view.width = 1) (writable : view.writable = true) (address : view.reference = .address base)
          (small : n.toNat ≤ 8) (fits : n.toNat ≤ view.length) (room : Writable initial base 1 0 n.toNat) :
          ∃ fuel final, invoke Extracted.program fuel $callee
              [.bufferSpan view, .scalar (.i64 v), .scalar (.i32 n)] initial = .ok (final, []) ∧
            Contents final base 1 (bigEndian v n.toNat n.toNat) ∧
            Confined [(base, 1 * n.toNat)] initial final := by
        obtain ⟨home, entered, enter⟩ := wbeEntry.checked initial view v n formed valid width writable
        have old : 0 < n.toNat → base.allocation < initial.nextIdentity := fun positive => by
          obtain ⟨reference, length, w, mode⟩ := view
          simp only at address
          subst address
          exact formed.form_bound (SpanView.validate_reference_valid valid (by simp at fits; omega))
        refine invoke_loop_induction $(mkIdent (callee.getId ++ `found)) ?_ enter.setup
          (wbeHeader initial view base home n) (wbeInvariant initial view base home v n)
          (fun s => n.toNat - s.values.toNat) (fun start => ?_) ?_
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
            rw [writeBigEndian_shift n k small lower]
            have narrow : ∀ x : Nat, x % 256 % 4294967296 = x % 256 := fun x => Nat.mod_eq_of_lt (by omega)
            simpa [bigEndianByte, BitVec.toNat_setWidth, narrow] using stored
          cil_loop_recurse recurse (k + 1) [int_lt (by omega) lower, item, width, writable,
            show k.toNat < view.length by omega, step_stind_narrow_of_write .i1 stored']
          all_goals simp only [wbeInvariant, toNat_succ lower]
          case invariant =>
            rw [show n.toNat - (k.toNat + 1) = n.toNat - k.toNat - 1 by omega]
            refine ⟨?_, by omega⟩
            simpa [bigEndian, List.range_succ] using pushed.after_below storedBelow (old (by omega))
          case measure => omega))
    elabCommand (← `(
      theorem $holds : writeBigEndianContract.Holds Extracted.program $callee := by
        rintro ⟨view, base, v, n⟩ initial ⟨formed, valid, width, writable, address, small, fits, room⟩
        obtain ⟨fuel, final, ran, contents, framed⟩ :=
          wbeCorrect initial view base v n formed valid width writable address small fits room
        exact MethodContract.Holds.intro final () ⟨fuel, ran⟩ framed contents))

/-- A callee that fills the next `ys.length` elements, confined to them, extends the prefix. -/
theorem Filled.call_bytes {m after : Memory} {base : Reference} {xs ys : List (BitVec 8)} {room : Nat}
    (filled : Filled m base 1 xs (ys.length + room)) (formed : m.WellFormed)
    (framed : Confined [(base.element 1 xs.length, 1 * ys.length)] m after)
    (written : Contents after (base.element 1 xs.length) 1 ys) :
    Filled after base 1 (xs ++ ys) room := by
  have apart : ∀ entry ∈ [(base.element 1 xs.length, 1 * ys.length)], Apart base (1 * xs.length) entry := by
    intro entry found
    simp only [List.mem_singleton] at found
    subst found
    simpa using base.element_run_apart 1 (first := 0) (left := xs.length) (second := xs.length)
      (right := ys.length) (Or.inl (by omega))
  refine ⟨Contents.append.mpr ⟨filled.1.after_confined framed formed apart, written⟩, ?_⟩
  have := (Writable.append.mp (filled.2.after_confined framed formed)).2
  simpa using this

/-- The next `count` elements of a buffer with that much room are writable from their own base. -/
theorem Filled.writable_next {m : Memory} {base : Reference} {xs : List (BitVec 8)} {count room : Nat}
    (filled : Filled m base 1 xs (count + room)) : Writable m (base.element 1 xs.length) 1 0 count := by
  intro i bound
  have := (Writable.append.mp filled.2).1 i bound
  simpa [Reference.element_element] using this

/-- Slicing a writable byte span at an address from `s` to its end. -/
theorem SpanView.slice_bytes_from {m : Memory} {view : SpanView} {base : Reference} (valid : view.validate m = .ok ())
    (address : view.reference = .address base) (width : view.width = 1) (writable : view.writable = true)
    (s : Nat) (inside : s ≤ view.length) :
    ∃ result, view.slice m s (view.length - s) = .ok result ∧ result.validate m = .ok () ∧ result.width = 1 ∧
      result.writable = true ∧ result.reference = .address (base.element 1 s) ∧ result.length = view.length - s := by
  obtain ⟨result, cut, length, w, wr⟩ := SpanView.slice_succeeds view m s (view.length - s) valid (by omega)
  refine ⟨result, cut, SpanView.slice_valid _ _ _ _ _ cut, by rw [w, width], by rw [wr, writable], ?_, length⟩
  rw [SpanView.slice_reference _ _ _ _ _ _ address cut, width]
  simp [Reference.element]

/-- A byte store of `(byte)x` writes the low byte of `x`. -/
theorem write_narrowed {m after : Memory} {target : Reference} (x : CIL.W32)
    (stored : write m target (numberBytes (x.setWidth 8 : BitVec (8 * 1)).toNat 1) 1 = .ok after) :
    write m target (numberBytes ((x.setWidth 8).setWidth 32 : CIL.W32).toNat 1) 1 = .ok after := by
  have narrow : ∀ y : Nat, y % 256 % 4294967296 = y % 256 := fun y => Nat.mod_eq_of_lt (by omega)
  simpa [BitVec.toNat_setWidth, narrow] using stored

/-- Where `WriteAddress` stands after writing `xs`: the address span is still valid and its first
    `xs.length` bytes hold `xs`, the rest writable, with only the 22 bytes changed. -/
structure AddressAt (entered m : Memory) (view : SpanView) (base : Reference) (xs : List (BitVec 8)) : Prop where
  formed : m.WellFormed
  valid : view.validate m = .ok ()
  old : base.allocation < m.nextIdentity
  filled : Filled m base 1 xs (22 - xs.length)
  framed : Confined [(base, 1 * 22)] entered m
  short : xs.length ≤ 22

theorem within_address {base : Reference} {s k : Nat} (fits : s + k ≤ 22) :
    ∀ entry ∈ [(base.element 1 s, 1 * k)], ∃ outer ∈ [(base, 1 * 22)], Within entry outer := by
  intro entry found
  simp only [List.mem_singleton] at found
  subst found
  exact ⟨_, List.mem_singleton_self _, by simp [Within, Reference.element]; omega⟩

theorem AddressAt.start {m : Memory} {view : SpanView} {base : Reference} (formed : m.WellFormed)
    (valid : view.validate m = .ok ()) (old : base.allocation < m.nextIdentity) (room : Writable m base 1 0 22) :
    AddressAt m m view base [] :=
  ⟨formed, valid, old, Filled.start room, Confined.refl _ _, by simp⟩

/-- Storing the next byte through the span's element reference. -/
theorem AddressAt.write {entered m : Memory} {view : SpanView} {base : Reference} {xs : List (BitVec 8)}
    (at_ : AddressAt entered m view base xs) (address : view.reference = .address base) (width : view.width = 1)
    (fits : 22 ≤ view.length) (more : xs.length < 22) (x : BitVec 8) :
    ∃ after, view.element m xs.length = .ok (base.element 1 xs.length) ∧
      write m (base.element 1 xs.length) (numberBytes x.toNat 1) 1 = .ok after ∧
      AddressAt entered after view base (xs ++ [x]) := by
  obtain ⟨after, target, stored, pushed⟩ := at_.filled.write_next (by omega) x
  refine ⟨after, ?_, stored, ⟨write_preserves_wellFormed _ _ _ _ _ at_.formed stored, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have made := access_reference_valid _ _ _ _ _ target
    simp [Reference.element] at made
    simp [SpanView.element, at_.valid, address, width, show xs.length < view.length by omega,
      Reference.element, made, Bind.bind, Except.bind]
  · rw [SpanView.validate_congr view after m (write_allocations _ _ _ _ _ stored)]; exact at_.valid
  · rw [(write_views_nextIdentity stored).2]; exact at_.old
  · simpa [Nat.sub_sub] using pushed
  · exact at_.framed.trans ((Confined.write stored (List.mem_singleton_self _)).widen_within
      (by simpa using within_address (base := base) (s := xs.length) (k := 1) (by omega)))
  · simp; omega

/-- A call that fills the next `ys.length` bytes, confined to them. -/
theorem AddressAt.call {entered m after : Memory} {view : SpanView} {base : Reference} {xs ys : List (BitVec 8)}
    (at_ : AddressAt entered m view base xs) (address : view.reference = .address base)
    (fits : xs.length + ys.length ≤ 22) (formed : after.WellFormed)
    (framed : Confined [(base.element 1 xs.length, 1 * ys.length)] m after)
    (written : Contents after (base.element 1 xs.length) 1 ys) :
    AddressAt entered after view base (xs ++ ys) := by
  refine ⟨formed, ?_, Nat.lt_of_lt_of_le at_.old framed.grows, ?_,
    at_.framed.trans (framed.widen_within (within_address fits)), by simp; omega⟩
  · simpa only [SpanView.validate, liveAllocation, address, framed.allocations _ at_.old] using at_.valid
  · have filled : Filled m base 1 xs (ys.length + (22 - xs.length - ys.length)) := by
      have := at_.filled; rwa [show 22 - xs.length = ys.length + (22 - xs.length - ys.length) by omega] at this
    simpa [Nat.sub_sub] using Filled.call_bytes filled at_.formed framed written

/-- `WriteBigEndian`'s precondition on the suffix slice from the next byte. -/
theorem AddressAt.pre {entered m : Memory} {view sliced : SpanView} {base : Reference} {xs : List (BitVec 8)}
    (at_ : AddressAt entered m view base xs) (v : CIL.W64) (n : CIL.W32) (small : n.toNat ≤ 8) (fits : xs.length + n.toNat ≤ 22)
    (valid : sliced.validate m = .ok ()) (width : sliced.width = 1) (writable : sliced.writable = true)
    (address : sliced.reference = .address (base.element 1 xs.length)) (long : n.toNat ≤ sliced.length) :
    writeBigEndianContract.pre (sliced, base.element 1 xs.length, v, n) m := by
  refine ⟨at_.formed, valid, width, writable, address, small, long, Filled.writable_next (room := 22 - xs.length - n.toNat) ?_⟩
  have := at_.filled; rwa [show 22 - xs.length = n.toNat + (22 - xs.length - n.toNat) by omega] at this

/-- `WriteAddress(address, layer, tree, type, keyPair, word2, word3)`: for a writable byte span at `base` with write
    authority over its first 22 bytes, writes `addressBytes` there and changes no other caller byte. -/
def writeAddressContract : MethodContract (SpanView × Reference × CIL.W32 × CIL.W64 × CIL.W32 × CIL.W32 × CIL.W32 × CIL.W32) Unit where
  args := fun (view, _, layer, tree, type, keyPair, word2, word3) =>
    [.bufferSpan view, .scalar (.i32 layer), .scalar (.i64 tree), .scalar (.i32 type), .scalar (.i32 keyPair),
      .scalar (.i32 word2), .scalar (.i32 word3)]
  results _ := []
  pre := fun (view, base, _) memory => memory.WellFormed ∧ view.validate memory = .ok () ∧
    view.width = 1 ∧ view.writable = true ∧ view.reference = .address base ∧ 22 ≤ view.length ∧
    Writable memory base 1 0 22
  footprint := fun (_, base, _) => [(base, 1 * 22)]
  post := fun (_, base, layer, tree, type, keyPair, word2, word3) _ final _ =>
    Contents final base 1 (addressBytes layer tree type keyPair word2 word3)

/-- `prove_write_address holds callee body wbeHolds` proves `holds : writeAddressContract.Holds Extracted.program callee`
    for the gate's extraction, where `callee` and `body` are bound to `WriteAddress` and `wbeHolds` proves
    `writeBigEndianContract` for the `WriteBigEndian` it calls. -/
syntax "prove_write_address " ident ident ident ident : command

open Lean Elab Command in
set_option hygiene false in
elab_rules : command
  | `(prove_write_address $holds $callee $body $wbeHolds) => do
    elabCommand (← `(
      bind_entry waEntry (memory : Memory) (view : SpanView) (layer : CIL.W32) (tree : CIL.W64) (type keyPair word2 word3 : CIL.W32)
          (formed : memory.WellFormed) (valid : view.validate memory = .ok ())
          (width : view.width = 1) (writable : view.writable = true) :=
        $body with [.bufferSpan view, .scalar (.i32 layer), .scalar (.i64 tree), .scalar (.i32 type),
          .scalar (.i32 keyPair), .scalar (.i32 word2), .scalar (.i32 word3)] from memory
        allocating formed simplifying [valid, width, writable]))
    elabCommand (← `(
      theorem $holds : writeAddressContract.Holds Extracted.program $callee := by
        rintro ⟨view, base, layer, tree, type, keyPair, word2, word3⟩ memory
          ⟨formed, valid, width, writable, address, fits, room⟩
        obtain ⟨entered, enter⟩ := waEntry.checked memory view layer tree type keyPair word2 word3 formed valid width writable
        have old : base.allocation < memory.nextIdentity := by
          obtain ⟨reference, length, w, mode⟩ := view
          simp only at address
          subst address
          exact formed.form_bound (SpanView.validate_reference_valid valid (by simp at fits; omega))
        have setup := enter.setup
        obtain rfl : entered = memory := by
          simp [enterFrame, writeAddressBody, Extracted.method0, makeLocals, makeParameterHomes, makeLocal, storeLocal,
            valid, width, writable, Value.hasUnspecified, checkedAt, Except.mapError, Bind.bind, Except.bind, Pure.pure,
            Except.pure, waEntry.frame] at setup
          first | exact setup.2.symm | exact setup.symm | (trace_state; sorry)
        refine WP.enter (by rfl) (by
          simp [writeAddressContract, checkedValue, numericValue, valid, checkedAt, Except.mapError,
            Bind.bind, Except.bind, Pure.pure, Except.pure]) setup ?_
        have found := $(mkIdent (callee.getId ++ `found))
        have a0 := AddressAt.start formed valid old room
        obtain ⟨m1, item1, stored1, a1⟩ := a0.write address width fits (by simp) (layer.setWidth 8)
        simp only [List.nil_append, List.length_nil] at item1 stored1 a1
        cil_contract_steps [found, waEntry.frame, show 0 < view.length by omega, valid, width, writable, item1,
          step_stind_narrow_of_write .i1 (write_narrowed _ stored1)]
        obtain ⟨s1, cut1, sv1, sw1, swr1, sa1, sl1⟩ := SpanView.slice_bytes_from a1.valid address width writable 1 (by omega)
        cil_contract_steps [found, show 1 ≤ view.length by omega, a1.valid, width, writable, cut1]
        have pre1 : writeBigEndianContract.pre (s1, base.element 1 1, tree, 8#32) m1 := by
          simpa using a1.pre tree 8#32 (by decide) (by simp) sv1 sw1 swr1 (by simpa using sa1) (by simp [sl1]; omega)
        cil_contract_call $wbeHolds (s1, base.element 1 1, tree, 8#32) [pre1, sv1] with m2 out2 call2
        have a2 := a1.call address (ys := bigEndian tree 8 8) (by simp [bigEndian]) (call2.wellFormed a1.formed)
          (by simpa [writeBigEndianContract, bigEndian] using call2.framed) (by simpa [writeBigEndianContract] using call2.post)
        have len2 : ([layer.setWidth 8] ++ bigEndian tree 8 8).length = 9 := by simp [bigEndian]
        obtain ⟨m3, item3, stored3, a3⟩ := a2.write address width fits (by omega) (type.setWidth 8)
        rw [len2] at item3 stored3
        cil_contract_steps [found, writeBigEndianContract, show 9 < view.length by omega, a2.valid, width, writable, item3,
          step_stind_narrow_of_write .i1 (write_narrowed _ stored3)]
        obtain ⟨s4, cut4, sv4, sw4, swr4, sa4, sl4⟩ := SpanView.slice_bytes_from a3.valid address width writable 10 (by omega)
        cil_contract_steps [found, show 10 ≤ view.length by omega, a3.valid, width, writable, cut4]
        have pre4 : writeBigEndianContract.pre (s4, base.element 1 10, BitVec.setWidth 64 keyPair, 4#32) m3 := by
          have := a3.pre (BitVec.setWidth 64 keyPair) 4#32 (by decide) (by simp [bigEndian]) sv4 sw4 swr4
            (by simpa [bigEndian] using sa4) (by simp [sl4]; omega)
          simpa [bigEndian] using this
        cil_contract_call $wbeHolds (s4, base.element 1 10, BitVec.setWidth 64 keyPair, 4#32) [pre4, sv4]
          with m5 out5 call5
        have a5 := a3.call address (ys := bigEndian (BitVec.setWidth 64 keyPair) 4 4) (by simp [bigEndian])
          (call5.wellFormed a3.formed) (by simpa [writeBigEndianContract, bigEndian] using call5.framed)
          (by simpa [writeBigEndianContract, bigEndian] using call5.post)
        obtain ⟨s6, cut6, sv6, sw6, swr6, sa6, sl6⟩ :=
          SpanView.slice_bytes_from a5.valid address width writable 14 (by omega)
        cil_contract_steps [found, writeBigEndianContract, show 14 ≤ view.length by omega, a5.valid, width, writable, cut6]
        have pre6 : writeBigEndianContract.pre (s6, base.element 1 14, BitVec.setWidth 64 word2, 4#32) m5 := by
          have := a5.pre (BitVec.setWidth 64 word2) 4#32 (by decide) (by simp [bigEndian]) sv6 sw6 swr6
            (by simpa [bigEndian] using sa6) (by simp [sl6]; omega)
          simpa [bigEndian] using this
        cil_contract_call $wbeHolds (s6, base.element 1 14, BitVec.setWidth 64 word2, 4#32) [pre6, sv6]
          with m7 out7 call7
        have a7 := a5.call address (ys := bigEndian (BitVec.setWidth 64 word2) 4 4) (by simp [bigEndian])
          (call7.wellFormed a5.formed) (by simpa [writeBigEndianContract, bigEndian] using call7.framed)
          (by simpa [writeBigEndianContract, bigEndian] using call7.post)
        obtain ⟨s8, cut8, sv8, sw8, swr8, sa8, sl8⟩ :=
          SpanView.slice_bytes_from a7.valid address width writable 18 (by omega)
        cil_contract_steps [found, writeBigEndianContract, show 18 ≤ view.length by omega, a7.valid, width, writable, cut8]
        have pre8 : writeBigEndianContract.pre (s8, base.element 1 18, BitVec.setWidth 64 word3, 4#32) m7 := by
          have := a7.pre (BitVec.setWidth 64 word3) 4#32 (by decide) (by simp [bigEndian]) sv8 sw8 swr8
            (by simpa [bigEndian] using sa8) (by simp [sl8]; omega)
          simpa [bigEndian] using this
        cil_contract_call $wbeHolds (s8, base.element 1 18, BitVec.setWidth 64 word3, 4#32) [pre8, sv8]
          with m9 out9 call9
        have a9 := a7.call address (ys := bigEndian (BitVec.setWidth 64 word3) 4 4) (by simp [bigEndian])
          (call9.wellFormed a7.formed) (by simpa [writeBigEndianContract, bigEndian] using call9.framed)
          (by simpa [writeBigEndianContract, bigEndian] using call9.post)
        cil_contract_steps [found, writeBigEndianContract]
        refine ⟨a9.framed, (), rfl, ?_⟩
        simpa [writeAddressContract, addressBytes, List.append_assoc] using a9.filled.1))

end LeanSphincsProof
