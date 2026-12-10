import Extracted
import CIL.Verification
import CIL.StructuralLabels
import CIL.Safety.SpanWrites
import CIL.Safety.SpanViewLemmas
import CIL.Safety.IndexedWriteLemmas
import CIL.Safety.StaticMemoryBelow
import Nethermind.PQ.Ethereum.LeanSphincs.Contracts
open CIL.Safety
open CIL (W32 W64)
namespace LeanSphincsProof.WriteDigestInput
bind_entry entry (memory : Memory) (input r p root message : SpanView)
    (formed : memory.WellFormed) (valid : input.validate memory = .ok ()) (width : input.width = 1)
    (writable : input.writable = true)
    (rValid : r.validate memory = .ok ()) (rWidth : r.width = 1) (rReadOnly : r.writable = false)
    (pValid : p.validate memory = .ok ()) (pWidth : p.width = 1) (pReadOnly : p.writable = false)
    (oValid : root.validate memory = .ok ()) (oWidth : root.width = 1) (oReadOnly : root.writable = false)
    (mValid : message.validate memory = .ok ()) (mWidth : message.width = 1) (mReadOnly : message.writable = false) :=
  Extracted.method0 with [.bufferSpan input, .bufferSpan r, .bufferSpan p, .bufferSpan root, .bufferSpan message]
  from memory allocating formed simplifying [valid, width, writable, rValid, rWidth, rReadOnly, pValid, pWidth,
    pReadOnly, oValid, oWidth, oReadOnly, mValid, mWidth, mReadOnly]


/-- The static data `get_Context` reads: the RVA field holding `Context`. -/
abbrev contextDescriptors : List CIL.StaticDescriptor := Extracted.method1StaticFields.map (·.2.descriptor)

/-- `get_Context`: a read-only span of the 40 bytes of `contextBytes`, without writing caller memory. -/
def contextContract : MethodContract Unit Reference where
  args _ := []
  results r := [.bufferSpan ⟨.address r, 40, 1, false⟩]
  pre _ m := m.WellFormed ∧ StaticWorldValid contextDescriptors m
  footprint _ := []
  post _ _ after r :=
    SpanView.validate ⟨.address r, 40, 1, false⟩ after = .ok () ∧
    CIL.Safety.read after r 40 1 = .ok contextBytes ∧
    StaticWorldValid contextDescriptors after

/-- `get_Context` meets `contextContract`. -/
theorem context_holds : contextContract.Holds Extracted.program 1 := by
  intro _ memory ⟨formed, world⟩
  cil_contract_steps []
  have valid40 := prefix_valid staticSpanValid (k := 40) (by decide)
  cil_contract_steps [valid40]
  refine ⟨Confined.of_memoryBelow (staticReference_preserves_memory_below _ _ _ _ staticResolved)
    (staticReference_nextIdentity_le _ _ _ _ staticResolved), staticRef, rfl, valid40, ?_, staticWorld⟩
  rw [read_slice_bytes_zero staticFormed staticRead 40 (by decide) (by decide)]
  congr 1
  decide +kernel

/-- For a writable span of at least 132 bytes and read-only spans of `r`, `P`, `root` (18 bytes each) and the message
    (36 bytes) apart from it, `WriteDigestInput` writes `digestInputBytes` to its first 132 bytes and nothing else. -/
theorem correctness (memory : Memory) (input r p root message : SpanView) (base rb pb ob mb : Reference)
    (rs ps os ms : List (BitVec 8)) (formed : memory.WellFormed)
    (world : StaticWorldValid (Extracted.method1StaticFields.map (·.2.descriptor)) memory)
    (valid : input.validate memory = .ok ()) (width : input.width = 1) (writable : input.writable = true)
    (address : input.reference = .address base) (fits : 132 ≤ input.length)
    (room : access memory base 132 1 true = .ok ())
    (rSource : Source memory r rb 18 rs base 132) (pSource : Source memory p pb 18 ps base 132)
    (oSource : Source memory root ob 18 os base 132) (mSource : Source memory message mb 36 ms base 132) :
    ∃ fuel final values, invoke Extracted.program fuel 0
        [.bufferSpan input, .bufferSpan r, .bufferSpan p, .bufferSpan root, .bufferSpan message] memory =
        .ok (final, values) ∧ values = [] ∧
      Contents final base 1 (digestInputBytes rs ps os ms) ∧ Confined [(base, 1 * 132)] memory final := by
  obtain ⟨entered, enter⟩ := entry.checked memory input r p root message formed valid width writable
    rSource.valid rSource.width rSource.readOnly pSource.valid pSource.width pSource.readOnly
    oSource.valid oSource.width oSource.readOnly mSource.valid mSource.width mSource.readOnly
  have setup := enter.setup
  obtain rfl : entered = memory := by
    simp [enterFrame, Extracted.method0, makeLocals, makeParameterHomes, makeLocal, storeLocal,
      valid, width, writable, Value.hasUnspecified, checkedAt, Except.mapError, Bind.bind, Except.bind, Pure.pure,
      Except.pure, entry.frame, rSource.valid, rSource.width, rSource.readOnly, pSource.valid, pSource.width,
      pSource.readOnly, oSource.valid, oSource.width, oSource.readOnly, mSource.valid, mSource.width,
      mSource.readOnly] at setup
    first | exact setup.2.symm | exact setup.symm
  have old : base.allocation < entered.nextIdentity := by
    obtain ⟨reference, length, w, mode⟩ := input
    simp only at address
    subst address
    exact formed.form_bound (SpanView.validate_reference_valid valid (by simp at fits; omega))
  have b0 : BufferAt 132 entered entered input base [] :=
    ⟨formed, valid, old, Contents.nil, fun _ => by simpa [Reference.element] using room, Confined.refl _ _, by simp⟩
  apply WP.exists_execution
  refine WP.enter (by rfl) (by
    simp [checkedValue, numericValue, valid, rSource.valid, pSource.valid, oSource.valid, mSource.valid, checkedAt,
      Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]) setup ?_
  have rLength : rs.length = 18 := read_length rSource.read
  obtain ⟨m1, w1, b1⟩ := b0.write rs (by omega) (by simp; omega)
  have w1' : write entered base rs 1 = .ok m1 := by simpa [Reference.element] using w1
  have copy1 := step_copy_home (body := Extracted.method0) (pc := 2) (memory := entered)
    (frame := entry.frame entered input r p root message)
    1 false input r 2 false [] rfl (by simp [loadLocal, rSource.valid, rSource.width, rSource.readOnly, checkedAt, Except.mapError, Bind.bind,
      Except.bind, Pure.pure, Except.pure])
  have copy1' : modelStep (some (.memory (.spanCopy 1 false))) Extracted.method0 2
      (entry.frame entered input r p root message) [.bufferSpan input, .spanHome 2] entered =
      .ok (.next 3 [] (entry.frame entered input r p root message) m1) := by
    rw [copy1]
    simp [spanCopyInstruction, valid, width, writable, rSource.valid, rSource.width, rSource.readOnly,
      rSource.address, rSource.long, rSource.read, address, writeIndexed_eq, w1', show ¬ input.length < 18 by omega,
      checkedAt, Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]
  cil_contract_steps [copy1', entry.frame, valid, width, writable, rSource.valid, rSource.width, rSource.readOnly]
  -- p at 18
  obtain ⟨pv1, pr1⟩ := pSource.at (by decide) formed b1.framed
  have pLength : ps.length = 18 := read_length pSource.read
  obtain ⟨m2, w2, b2⟩ := b1.write ps (by omega) (by simp; omega)
  obtain ⟨s2, cut2, sv2, sw2, swr2, sa2, sl2⟩ := SpanView.slice_bytes_from b1.valid address width writable 18 (by omega)
  have copy2 := copy_step (body := Extracted.method0) (pc := 7) (frame := entry.frame entered input r p root message)
    (slot := 3) rfl pv1 pSource.width pSource.readOnly pSource.address pSource.long (by decide) sv2 sw2 swr2 sa2
    (by omega) pr1 (by simpa [rLength] using w2)
  cil_contract_steps [copy2, cut2, b1.valid, entry.frame, width, writable, show 18 ≤ input.length by omega]
  -- root at 36
  obtain ⟨ov2, or2⟩ := oSource.at (by decide) formed b2.framed
  have oLength : os.length = 18 := read_length oSource.read
  obtain ⟨m3, w3, b3⟩ := b2.write os (by omega) (by simp; omega)
  obtain ⟨s3, cut3, sv3, sw3, swr3, sa3, sl3⟩ := SpanView.slice_bytes_from b2.valid address width writable 36 (by omega)
  have copy3 := copy_step (body := Extracted.method0) (pc := 12) (frame := entry.frame entered input r p root message)
    (slot := 4) rfl ov2 oSource.width oSource.readOnly oSource.address oSource.long (by decide) sv3 sw3 swr3 sa3
    (by omega) or2 (by simpa [rLength, pLength] using w3)
  cil_contract_steps [copy3, cut3, b2.valid, entry.frame, width, writable, show 36 ≤ input.length by omega]
  -- the frame bytes 0x00 and 40 at 54 and 55
  have item (m : Memory) (k : Nat) (inside : k < 132) (valid : input.validate m = .ok ())
      (target : access m (base.element 1 k) 1 1 true = .ok ()) : input.element m k = .ok (base.element 1 k) := by
    have made := access_reference_valid _ _ _ _ _ target
    simp [Reference.element] at made
    simp [SpanView.element, valid, address, width, show k < input.length by omega, Reference.element, made,
      Bind.bind, Except.bind]
  have at54 := b3.room (by simp; omega)
  obtain ⟨m4, w4, b4⟩ := b3.write [0#8] (by decide) (by simp; omega)
  simp only [List.length_append, rLength, pLength, oLength] at at54 w4
  have stored4 : write m3 (base.element 1 54) (numberBytes (0#32 : W32).toNat 1) 1 = .ok m4 := by
    simpa [numberBytes] using w4
  have acc54 : access m3 (base.element 1 54) 1 1 true = .ok () :=
    access_slice_zero b3.formed at54 1 (by decide) (by decide)
  cil_contract_steps [item m3 54 (by omega) b3.valid acc54, b3.valid, width, writable,
    show 54 < input.length by omega, step_stind_narrow_of_write .i1 stored4]
  have at55 := b4.room (by simp; omega)
  simp only [List.length_append, rLength, pLength, oLength] at at55
  have acc55 : access m4 (base.element 1 55) 1 1 true = .ok () :=
    access_slice_zero b4.formed at55 1 (by decide) (by decide)
  cil_contract_steps [item m4 55 (by omega) b4.valid acc55, b4.valid, width, writable,
    show 55 < input.length by omega]
  have world4 : StaticWorldValid contextDescriptors m4 :=
    world_after_write w4 (world_after_write w3 (world_after_write w2 (world_after_write w1 world)))
  cil_contract_call context_holds () [b4.formed, world4] with mc outc callc
  obtain ⟨cValid, cRead, cWorld⟩ := callc.post
  have bc := b4.across address (callc.wellFormed b4.formed) callc.framed
  obtain ⟨m5, w5, b5⟩ := bc.write [40#8] (by decide) (by simp; omega)
  simp only [List.length_append, rLength, pLength, oLength, List.length_singleton] at w5
  have stored5 : write mc (base.element 1 55) (numberBytes ((40#32 : W32).setWidth 8 |>.setWidth 32 : W32).toNat 1) 1
      = .ok m5 := by simpa [numberBytes] using w5
  cil_contract_steps [contextContract, cValid, step_stind_narrow_of_write .i1 stored5]
  have world5 : StaticWorldValid contextDescriptors m5 := world_after_write w5 cWorld
  cil_contract_call context_holds () [b5.formed, world5] with mc2 outc2 callc2
  obtain ⟨cValid2, cRead2, cWorld2⟩ := callc2.post
  have bc2 := b5.across address (callc2.wellFormed b5.formed) callc2.framed
  have contextLength : contextBytes.length = 40 := read_length cRead2
  obtain ⟨m6, w6, b6⟩ := bc2.write contextBytes (by omega) (by simp; omega)
  obtain ⟨s6, cut6, sv6, sw6, swr6, sa6, sl6⟩ := SpanView.slice_bytes_from bc2.valid address width writable 56 (by omega)
  let frame6 : Frame := { entry.frame entered input r p root message with
    locals := [.span 1 false (some ⟨.address outc2, 40, 1, false⟩), .span 1 true (some input), .span 1 false (some r),
      .span 1 false (some p), .span 1 false (some root), .span 1 false (some message)] }
  have copy6 := copy_step (body := Extracted.method0) (pc := 33) (frame := frame6) (slot := 0) rfl cValid2 rfl rfl rfl
    rfl (by simp) sv6 sw6 swr6 sa6 (by simp [sl6]; omega) cRead2 (by simpa [rLength, pLength, oLength] using w6)
  dsimp only [frame6, entry.frame] at copy6
  cil_contract_steps [contextContract, cValid2, cut6, bc2.valid, width, writable, show 56 ≤ input.length by omega,
    copy6]
  -- message at 96
  obtain ⟨mv6, mr6⟩ := mSource.at (by decide) formed b6.framed
  have mLength : ms.length = 36 := read_length mSource.read
  obtain ⟨m7, w7, b7⟩ := b6.write ms (by omega) (by simp; omega)
  obtain ⟨s7, cut7, sv7, sw7, swr7, sa7, sl7⟩ := SpanView.slice_bytes_from b6.valid address width writable 96 (by omega)
  have copy7 := copy_step (body := Extracted.method0) (pc := 38) (frame := frame6) (slot := 5) rfl mv6 mSource.width
    mSource.readOnly mSource.address mSource.long (by decide) sv7 sw7 swr7 sa7 (by simp [sl7]; omega) mr6
    (by simpa [rLength, pLength, oLength, contextLength] using w7)
  dsimp only [frame6, entry.frame] at copy7
  cil_contract_steps [cut7, b6.valid, width, writable, show 96 ≤ input.length by omega, copy7]
  refine ⟨rfl, ?_, b7.framed⟩
  simpa [digestInputBytes, List.append_assoc] using b7.contents

#print axioms correctness
#print axioms context_holds

end LeanSphincsProof.WriteDigestInput
