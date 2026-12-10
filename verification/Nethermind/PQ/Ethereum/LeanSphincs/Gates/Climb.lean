import ExtractedImports
import Nethermind.PQ.Ethereum.LeanSphincs.Hashing
import CIL.Safety.StackLimitPreservation
open CIL.Safety
open CIL (W32 W64)
namespace LeanSphincsProof.Climb

bind_method climb climbBody :=
  "System.Void Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN18Core::Climb(System.Span`1<System.Byte>,System.Int32,System.UInt64,System.Int32,System.UInt32,System.UInt32,System.ReadOnlySpan`1<System.Byte>,System.Int32,System.Span`1<System.Byte>)"
bind_callee th thBody :=
  "System.Void Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN18Core::Th(System.ReadOnlySpan`1<System.Byte>,System.Int32,System.Span`1<System.Byte>)"
  from climbBody
bind_callee writeAddress writeAddressBody :=
  "System.Void Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN18Core::WriteAddress(System.Span`1<System.Byte>,System.Int32,System.UInt64,System.Int32,System.UInt32,System.UInt32,System.UInt32)"
  from climbBody
bind_callee writeBigEndian writeBigEndianBody :=
  "System.Void Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN18Core::WriteBigEndian(System.Span`1<System.Byte>,System.UInt64,System.Int32)"
  from writeAddressBody [0]
bind_call addressSite := writeAddress from climbBody
bind_call thSite := th from climbBody

prove_write_big_endian writeBigEndian_holds writeBigEndian writeBigEndianBody
prove_write_address writeAddress_holds writeAddress writeAddressBody writeBigEndian_holds Extracted.method2
prove_th th_holds th thBody Extracted.method1

bind_entry entry (memory : Memory) (buffer : SpanView) (layer : W32) (tree : W64) (type keyPair position : W32)
    (path : SpanView) (height : W32) (node : SpanView)
    (formed : memory.WellFormed) (valid : buffer.validate memory = .ok ()) (width : buffer.width = 1)
    (writable : buffer.writable = true) (pValid : path.validate memory = .ok ()) (pWidth : path.width = 1)
    (readOnly : path.writable = false) (nValid : node.validate memory = .ok ()) (nWidth : node.width = 1)
    (nWritable : node.writable = true) :=
  climbBody with [.bufferSpan buffer, .scalar (.i32 layer), .scalar (.i64 tree), .scalar (.i32 type),
    .scalar (.i32 keyPair), .scalar (.i32 position), .bufferSpan path, .scalar (.i32 height), .bufferSpan node]
  from memory allocating formed simplifying [valid, width, writable, pValid, pWidth, readOnly, nValid, nWidth,
    nWritable]
bind_loop loop := climbBody


/-- The frame at the loop test: the count's home, the last sibling and the homes of the three span arguments. -/
def climbFrame (memory : Memory) (buffer path node : SpanView) (home : Reference) (sibling : SpanView) : Frame :=
  { activation := memory.nextIdentity,
    locals := [.bytes .word32 home, .span 1 false (some sibling), .span 1 true (some buffer), .span 1 false (some path),
      .span 1 true (some node)],
    owned := [home.allocation] }

private abbrev State (memory : Memory) (buffer path node : SpanView) (base nodeAt home : Reference) :=
  FrameState [(base.element 1 18, 1 * 58), (nodeAt, 1 * 18)] memory
    [.word32, .span 1 false, .span 1 true, .span 1 false, .span 1 true] (W32 × SpanView)
    (fun s => [.bytes .word32 home, .span 1 false (some s.2), .span 1 true (some buffer), .span 1 false (some path),
      .span 1 true (some node)])
    fun s => [some (.i32 s.1), none, none, none, none]

bind_cutpoint header (memory : Memory) (buffer path node : SpanView) (base nodeAt home : Reference) (height : W32)
    (state : State memory buffer path node base nodeAt home) :=
  climbBody at loop.latch matching (· matches .blt _)
  with climbFrame memory buffer path node home state.values.2,
    [.scalar (.i32 height), .scalar (.i32 state.values.1)], state.memory

private theorem addressBytes_length (layer : W32) (tree : W64) (type keyPair word2 word3 : W32) :
    (addressBytes layer tree type keyPair word2 word3).length = 22 := by
  simp [addressBytes, bigEndian]

private theorem apart_inside {r b : Reference} {w s n total : Nat} (apart : Apart r w (b, total))
    (fits : s + n ≤ total) : Apart r w (b.element 1 s, n) := by
  rcases apart with h | h | h
  · exact Or.inl (by simpa [Reference.element] using h)
  · exact Or.inr (Or.inl (by dsimp only at h ⊢; simp only [Reference.element]; omega))
  · exact Or.inr (Or.inr (by dsimp only at h ⊢; simp only [Reference.element]; omega))

private theorem apart_at {r b : Reference} {w total : Nat} (apart : Apart r w (b, total)) :
    Apart r w (b.element 1 0, total) := by
  simpa [Reference.element] using apart

private theorem and31 (x : W32) (small : x.toNat < 32) : (x &&& 31#32).toNat % 32 = x.toNat := by
  rw [BitVec.toNat_and, show (31#32).toNat = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp only [Nat.reducePow]
  omega

private theorem succ_toNat (z : W32) (small : z.toNat < 18) : (z + 1).toNat = z.toNat + 1 := by
  bv_omega

private theorem succ_ofNat (z : W32) (small : z.toNat < 18) : z + 1 = BitVec.ofNat 32 (z.toNat + 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [succ_toNat z small, BitVec.toNat_ofNat]
  omega

theorem loop_runs (memory : Memory) (buffer : SpanView) (layer : W32) (tree : W64) (type keyPair position : W32)
    (path : SpanView) (height : W32) (node : SpanView) (base nodeAt : Reference)
    (formed : memory.WellFormed) (valid : buffer.validate memory = .ok ()) (width : buffer.width = 1)
    (writable : buffer.writable = true) (pValid : path.validate memory = .ok ()) (pWidth : path.width = 1)
    (readOnly : path.writable = false) (nValid : node.validate memory = .ok ()) (nWidth : node.width = 1)
    (nWritable : node.writable = true) (rest : CIL.Program)
    (found : (Extracted.program ++ rest)[climb]? = some climbBody) (P pathBytes start : List (BitVec 8))
    (pathAt : Reference) (prefixRead : read memory base 18 1 = .ok P)
    (room : access memory (base.element 1 18) 58 1 true = .ok ())
    (pRead : read memory pathAt (18 * height.toNat) 1 = .ok pathBytes)
    (nRead : read memory nodeAt 18 1 = .ok start) (nAccess : access memory nodeAt 18 1 true = .ok ())
    (nodeApart : Apart nodeAt 18 (base, 76))
    (stack : stackReservation 32 ≤ memory.stackLimit) (stackMax : memory.stackLimit ≤ maxDynamicStack)
    (thHolds : thContract.Holds (Extracted.program ++ rest) th)
    (waHolds : writeAddressContract.Holds (Extracted.program ++ rest) writeAddress)
    (address : buffer.reference = .address base) (long : 76 ≤ buffer.length)
    (pAddress : path.reference = .address pathAt) (pLong : 18 * height.toNat ≤ path.length)
    (nAddress : node.reference = .address nodeAt) (nLong : node.length = 18) (short : height.toNat ≤ 18)
    (pathApart : Apart pathAt (18 * height.toNat) (base, 76))
    (pathNodeApart : Apart pathAt (18 * height.toNat) (nodeAt, 18)) :
    ∃ fuel final, invoke (Extracted.program ++ rest) fuel climb
      [.bufferSpan buffer, .scalar (.i32 layer), .scalar (.i64 tree), .scalar (.i32 type), .scalar (.i32 keyPair),
        .scalar (.i32 position), .bufferSpan path, .scalar (.i32 height), .bufferSpan node] memory = .ok (final, []) ∧
      (Confined [(base.element 1 18, 1 * 58), (nodeAt, 1 * 18)] memory final ∧
        read final nodeAt 18 1 = .ok (climbNode P layer tree type keyPair position pathBytes height.toNat start)) := by
  obtain ⟨home, entered, enter⟩ := entry.checked memory buffer layer tree type keyPair position path height node
    formed valid width writable pValid pWidth readOnly nValid nWidth nWritable
  refine invoke_loop_induction found ?_ enter.setup (header memory buffer path node base nodeAt home height)
      (fun s => s.values.1.toNat ≤ height.toNat ∧ s.memory.stackLimit = memory.stackLimit ∧
        read s.memory nodeAt 18 1 =
          .ok (climbNode P layer tree type keyPair position pathBytes s.values.1.toNat start))
      (fun s => height.toNat - s.values.1.toNat) (fun first => ?_) ?_
  · cil_checked_side [valid, pValid, nValid]
  · cil_loop_recurse first ((0 : W32), (⟨.null, 0, 1, false⟩ : SpanView))
    case invariant =>
      have old : nodeAt.allocation < memory.nextIdentity := formed.access_bound nAccess
      have frameSetup := enterFrame_setup _ _ _ _ _ enter.setup
      dsimp only
      refine ⟨Nat.zero_le _, (storeLocal_stackLimit storing).trans frameSetup.stackLimit, ?_⟩
      rw [storedBelow.read nodeAt old 18 1, frameSetup.below.read nodeAt old 18 1, nRead]
      rfl
  rintro ⟨⟨z, sibling⟩, m, frame⟩ ⟨bounded, limit, nodeRead⟩ recurse
  dsimp only at bounded limit nodeRead
  have small : height.toNat < 2 ^ 31 := by omega
  by_cases exit : z.toNat = height.toNat
  · have stays : ¬ z.toInt < height.toInt := by rw [BitVec.eq_of_toNat_eq exit]; exact Int.lt_irrefl _
    cil_loop_finish [stays]
    have frameSetup := enterFrame_setup _ _ _ _ _ enter.setup
    have old : nodeAt.allocation < memory.nextIdentity := formed.access_bound nAccess
    have owned : ∀ id ∈ (climbFrame memory buffer path node home sibling).owned, memory.nextIdentity ≤ id := by
      intro id member
      exact (frameSetup.fresh.2 id (by simpa [climbFrame, entry.frame] using member)).1
    rw [(leaveFrame_preserves_memory_below _ m _ owned).read nodeAt old 18 1, nodeRead, exit]
  · have lower : z.toNat < height.toNat := by omega
    obtain ⟨s, cut, sv, sw, swr, sa, sl⟩ := SpanView.slice_bytes_from valid address width writable 18 (by omega)
    have bv := frame.caller_valid formed valid
    have pv := frame.caller_valid formed pValid
    have nv := frame.caller_valid formed nValid
    have cutm := frame.caller_slice formed cut
    cil_loop_advance [climbFrame, int_lt small lower, cutm, bv, pv, nv, width, writable, pWidth, readOnly, nWidth,
      nWritable, show 18 ≤ buffer.length by omega]
    have baseOld : (base.element 1 18).allocation < memory.nextIdentity := by
      obtain ⟨reference, length, w, mode⟩ := buffer
      simp only at address
      subst address
      simpa [Reference.element] using
        formed.form_bound (SpanView.validate_reference_valid valid (by simp at long; omega))
    have roomM : access m (base.element 1 18) 58 1 true = .ok () :=
      (frame.confined.access_write _ baseOld 58 1).trans room
    cil_loop_call waHolds (s, base.element 1 18, layer, tree, type, keyPair, z + 1,
      position >>> (BitVec.toNat (z + 1 &&& 31) % 32)) at addressSite [climbFrame, sw, swr, sa, baseOld]
    case precondition.writeAddress =>
      refine ⟨frame.wellFormed, frame.caller_valid formed sv, sw, swr, sa, by omega, fun i bound => ?_⟩
      simpa [Reference.element, Nat.add_assoc] using access_slice frame.wellFormed roomM i 1 (by omega) (by omega)
    have zz : (z * 18).toNat = 18 * z.toNat := by
      rw [BitVec.toNat_mul]; simp; omega
    obtain ⟨sib, sibCut, sibLength, sibWidth, sibWritable⟩ :=
      SpanView.slice_succeeds path memory (z * 18).toNat 18 pValid (by omega)
    have sibCutM := calledFrame.caller_slice formed sibCut
    have sibValid := calledFrame.caller_valid formed (SpanView.slice_valid _ _ _ _ _ sibCut)
    have sibStore := storeLocal_span called (some sibling) sib 1 false sibValid (by rw [sibWidth, pWidth])
      (by rw [sibWritable, readOnly])
    have bvc := calledFrame.caller_valid formed valid
    have pvc := calledFrame.caller_valid formed pValid
    have nvc := calledFrame.caller_valid formed nValid
    obtain ⟨s40, cut40, sv40, sw40, swr40, sa40, sl40⟩ :=
      SpanView.slice_bytes_from valid address width writable 40 (by omega)
    obtain ⟨s58, cut58, sv58, sw58, swr58, sa58, sl58⟩ :=
      SpanView.slice_bytes_from valid address width writable 58 (by omega)
    have cut40c := calledFrame.caller_slice formed cut40
    have cut58c := calledFrame.caller_slice formed cut58
    have nodeC : read called nodeAt 18 1 =
        .ok (climbNode P layer tree type keyPair position pathBytes z.toNat start) :=
      confined.read_apart frame.wellFormed nodeRead (fun entry member => by
        simp only [List.mem_singleton] at member; subst member
        exact apart_inside nodeApart (by omega))
    have nodeLength := read_length nodeC
    have roomC : access called (base.element 1 18) 58 1 true = .ok () :=
      (confined.access_write _ (Nat.lt_of_lt_of_le baseOld frame.confined.grows) 58 1).trans roomM
    have sibAddress := SpanView.slice_reference path sib memory _ 18 pathAt pAddress sibCut
    rw [pWidth, Nat.mul_one] at sibAddress
    have sibRead : read memory { pathAt with offset := pathAt.offset + (z * 18).toNat } 18 1 =
        .ok ((pathBytes.drop (18 * z.toNat)).take 18) := by
      rw [← zz]; exact read_slice_bytes formed pRead _ 18 (by decide) (by omega)
    have sibApart : ∀ entry ∈ [(base.element 1 18, 1 * 58), (nodeAt, 1 * 18)],
        Apart { pathAt with offset := pathAt.offset + (z * 18).toNat } 18 entry := by
      intro entry member
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
      rcases member with rfl | rfl
      · exact (apart_inside pathApart (s := 18) (n := 1 * 58) (by omega)).sub (start := (z * 18).toNat) (count := 18)
          (by omega)
      · exact pathNodeApart.sub (start := (z * 18).toNat) (count := 18) (by omega)
    have sibLength' : ((pathBytes.drop (18 * z.toNat)).take 18).length = 18 := read_length sibRead
    by_cases bit : position >>> (BitVec.toNat (z &&& 31#32) % 32) &&& 1#32 = 0#32
    · have acc40 : access called (base.element 1 40)
          (climbNode P layer tree type keyPair position pathBytes z.toNat start).length 1
          true = .ok () := by
        rw [nodeLength]
        simpa [Reference.element, Nat.add_assoc] using access_slice calledFormed roomC 22 18 (by omega) (by omega)
      obtain ⟨m1, w1⟩ := write_succeeds acc40
      have copy1 := copy_step (body := climbBody) (pc := 40) (frame := climbFrame memory buffer path node home sib)
        (slot := 4) rfl nvc nWidth nWritable nAddress nLong (by decide) (calledFrame.caller_valid formed sv40) sw40
        swr40 sa40 (by omega) nodeC w1
      have frame1 := calledFrame.write w1 ⟨(base.element 1 18, 1 * 58), by simp, by
        simp [Within, Reference.element, nodeLength] <;> omega⟩ (by simpa [Reference.element] using baseOld)
      have room1 : access m1 (base.element 1 18) 58 1 true = .ok () :=
        (frame1.confined.access_write _ baseOld 58 1).trans room
      have acc58 : access m1 (base.element 1 58) ((pathBytes.drop (18 * z.toNat)).take 18).length 1 true =
          .ok () := by
        rw [sibLength']
        simpa [Reference.element, Nat.add_assoc] using access_slice frame1.wellFormed room1 40 18 (by omega)
          (by omega)
      obtain ⟨m2, w2⟩ := write_succeeds acc58
      have copy2 := copy_step (body := climbBody) (pc := 45) (frame := climbFrame memory buffer path node home sib)
        (slot := 1) rfl (frame1.caller_valid formed (SpanView.slice_valid _ _ _ _ _ sibCut))
        (by rw [sibWidth, pWidth]) (by rw [sibWritable, readOnly]) sibAddress sibLength (by decide)
        (frame1.caller_valid formed sv58) sw58 swr58 sa58 (by omega)
        (frame1.confined.read_apart formed sibRead sibApart) w2
      have frame2 := frame1.write w2 ⟨(base.element 1 18, 1 * 58), by simp, by
        simp [Within, Reference.element, sibLength'] <;> omega⟩ (by simpa [Reference.element] using baseOld)
      have bv2 := frame2.caller_valid formed valid
      have readOnlyStep : modelStep (some (.memory .spanReadOnly)) climbBody 58
          (climbFrame memory buffer path node home sib) [.bufferSpan buffer] m2 =
          .ok (.next 59 [.bufferSpan buffer.asReadOnly] (climbFrame memory buffer path node home sib) m2) := by
        rw [modelStep_memory]
        simp [unspecifiedOperands, viewOperandCount, viewOperands, spanView, CIL.MemoryOp.argumentCount,
          Value.hasUnspecified, staticInstruction, memoryInstruction, otherMemoryInstruction, bv2, checkedAt,
          Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]
      cil_loop_advance [climbFrame, sibCutM, sibStore, bvc, pvc, nvc, width, writable, pWidth, readOnly, nWidth,
        nWritable, show (z * 18).toNat ≤ path.length by omega, show 18 ≤ path.length - (z * 18).toNat by omega, bit,
        cut40c, cut58c, show 40 ≤ buffer.length by omega, show 58 ≤ buffer.length by omega, copy1, copy2,
        readOnlyStep]
      have bitN : (position >>> z.toNat) &&& 1#32 = 0#32 := by rwa [and31 z (by omega)] at bit
      clear bit
      have nv2 := frame2.caller_valid formed nValid
      have room2 : access m2 (base.element 1 18) 58 1 true = .ok () :=
        (frame2.confined.access_write _ baseOld 58 1).trans room
      have nodeOld : nodeAt.allocation < memory.nextIdentity := formed.access_bound nAccess
      have nodeAcc2 : access m2 nodeAt 18 1 true = .ok () :=
        (frame2.confined.access_write nodeAt nodeOld 18 1).trans nAccess
      have stack2 : m2.stackLimit = memory.stackLimit :=
        (write_stackLimit w2).trans ((write_stackLimit w1).trans
          ((invoke_preserves_stackLimit _ _ _ _ _ _ _ invoked).trans limit))
      have rP : read m2 base 18 1 = .ok P :=
        frame2.confined.read_apart formed prefixRead (fun entry member => by
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
          rcases member with rfl | rfl
          · exact Or.inr (Or.inl (by simp [Reference.element]))
          · rcases nodeApart with h | h | h
            · exact Or.inl (Ne.symm h)
            · exact Or.inr (Or.inr (by dsimp only at h ⊢; omega))
            · exact Or.inr (Or.inl (by dsimp only at h ⊢; omega)))
      have addrC := (returned.after_write_apart w1 (Or.inr (Or.inl (by
          dsimp only; simp only [Reference.element, addressBytes_length]; omega)))).after_write_apart w2
        (Or.inr (Or.inl (by dsimp only; simp only [Reference.element, addressBytes_length]; omega)))
      have rAddr : read m2 { base with offset := base.offset + 18 } 22 1 = .ok (addressBytes layer tree type keyPair
          (z + 1) (position >>> ((z + 1 &&& 31).toNat % 32))) := by
        have r := addrC.read frame2.wellFormed (by decide)
          (access_slice_zero frame2.wellFormed room2 _ (by rw [addressBytes_length]; decide)
            (by rw [addressBytes_length]; decide))
        rw [addressBytes_length] at r
        simpa [elementBytes_one, Reference.element] using r
      have rCur : read m2 { base with offset := base.offset + (18 + 22) } 18 1 =
          .ok (climbNode P layer tree type keyPair position pathBytes z.toNat start) := by
        have r1 := write_readback _ _ _ _ _ w1
        rw [nodeLength] at r1
        simpa [Reference.element] using
          write_preserves_disjoint_read w2 r1 (Or.inr (Or.inl (by simp only [Reference.element]; omega)))
      have rSib : read m2 { base with offset := base.offset + (18 + 22 + 18) } 18 1 =
          .ok ((pathBytes.drop (18 * z.toNat)).take 18) := by
        have r2 := write_readback _ _ _ _ _ w2
        rw [sibLength'] at r2
        simpa [Reference.element] using r2
      have whole := read_append_of_wellFormed frame2.wellFormed
        (read_append_of_wellFormed frame2.wellFormed (read_append_of_wellFormed frame2.wellFormed rP rAddr) rCur) rSib
      simp only [List.append_assoc] at whole
      rw [show buffer.asReadOnly = (⟨buffer.reference, buffer.length, buffer.width, false⟩ : SpanView) from rfl]
      have roValid : (⟨buffer.reference, buffer.length, buffer.width, false⟩ : SpanView).validate m2 = .ok () := by
        first | exact bv2 | simpa [SpanView.validate] using bv2
      have roValid' : (⟨.address base, buffer.length, 1, false⟩ : SpanView).validate m2 = .ok () := by
        rw [← address, ← width]; exact roValid
      cil_loop_call thHolds ((⟨.address base, buffer.length, 1, false⟩ : SpanView),
        base, (36 : W32), P ++ (addressBytes layer tree type keyPair (z + 1)
        (position >>> ((z + 1 &&& 31).toNat % 32)) ++ (climbNode P layer tree type keyPair position pathBytes z.toNat
          start ++ (pathBytes.drop (18 * z.toNat)).take 18)), node, nodeAt) at thSite
        [climbFrame, roValid', nv2, width, writable, nWidth, nWritable, address, nAddress]
      case precondition.th =>
        have bytesLength := read_length whole
        refine ⟨frame2.wellFormed, roValid', rfl, rfl, rfl, ?_, ?_, ?_, nv2, nWidth, nWritable, nAddress,
          by omega, nodeAcc2, by rw [stack2]; exact stack, by rw [stack2]; exact stackMax⟩
        · rw [bytesLength]; decide
        · rw [bytesLength]; omega
        · rw [bytesLength]; exact whole
      have zs := succ_toNat z (by omega)
      have sibFrame := calledFrame_1.set_local 1 (.span 1 false (some sib))
      simp only [List.set] at sibFrame
      clear calledFrame_1
      cil_loop_recurse recurse (z + 1, sib)
      case invariant =>
        dsimp only
        refine ⟨by rw [zs]; omega,
          (storeLocal_stackLimit storing).trans
            ((invoke_preserves_stackLimit _ _ _ _ _ _ _ invoked_1).trans stack2), ?_⟩
        rw [storedBelow.read nodeAt nodeOld 18 1, returned_1, zs]
        simp only [climbNode, climbStep]
        rw [ite_eq_left_of_eq_true _ _ (eq_true bitN),
          show (z + 1 &&& 31).toNat % 32 = (z + 1).toNat from and31 (z + 1) (by rw [zs]; omega), zs,
          succ_ofNat z (by omega)]
        all_goals simp only [List.append_assoc]
      case measure =>
        dsimp only
        rw [zs]
        omega
    · have acc40 : access called (base.element 1 40) ((pathBytes.drop (18 * z.toNat)).take 18).length 1 true =
          .ok () := by
        rw [sibLength']
        simpa [Reference.element, Nat.add_assoc] using access_slice calledFormed roomC 22 18 (by omega) (by omega)
      obtain ⟨m1, w1⟩ := write_succeeds acc40
      have copy1 := copy_step (body := climbBody) (pc := 51) (frame := climbFrame memory buffer path node home sib)
        (slot := 1) rfl (calledFrame.caller_valid formed (SpanView.slice_valid _ _ _ _ _ sibCut))
        (by rw [sibWidth, pWidth]) (by rw [sibWritable, readOnly]) sibAddress sibLength (by decide)
        (calledFrame.caller_valid formed sv40) sw40 swr40 sa40 (by omega)
        (calledFrame.confined.read_apart formed sibRead sibApart) w1
      have frame1 := calledFrame.write w1 ⟨(base.element 1 18, 1 * 58), by simp, by
        simp [Within, Reference.element, sibLength'] <;> omega⟩ (by simpa [Reference.element] using baseOld)
      have room1 : access m1 (base.element 1 18) 58 1 true = .ok () :=
        (frame1.confined.access_write _ baseOld 58 1).trans room
      have acc58 : access m1 (base.element 1 58)
          (climbNode P layer tree type keyPair position pathBytes z.toNat start).length 1 true = .ok () := by
        rw [nodeLength]
        simpa [Reference.element, Nat.add_assoc] using access_slice frame1.wellFormed room1 40 18 (by omega)
          (by omega)
      obtain ⟨m2, w2⟩ := write_succeeds acc58
      have nodeM1 : read m1 nodeAt 18 1 =
          .ok (climbNode P layer tree type keyPair position pathBytes z.toNat start) := by
        refine write_preserves_disjoint_read w1 nodeC ?_
        rw [sibLength']
        exact apart_inside nodeApart (s := 40) (n := 18) (by omega)
      have copy2 := copy_step (body := climbBody) (pc := 56) (frame := climbFrame memory buffer path node home sib)
        (slot := 4) rfl (frame1.caller_valid formed nValid) nWidth nWritable nAddress nLong (by decide)
        (frame1.caller_valid formed sv58) sw58 swr58 sa58 (by omega) nodeM1 w2
      have frame2 := frame1.write w2 ⟨(base.element 1 18, 1 * 58), by simp, by
        simp [Within, Reference.element, nodeLength] <;> omega⟩ (by simpa [Reference.element] using baseOld)
      have bv2 := frame2.caller_valid formed valid
      have readOnlyStep : modelStep (some (.memory .spanReadOnly)) climbBody 58
          (climbFrame memory buffer path node home sib) [.bufferSpan buffer] m2 =
          .ok (.next 59 [.bufferSpan buffer.asReadOnly] (climbFrame memory buffer path node home sib) m2) := by
        rw [modelStep_memory]
        simp [unspecifiedOperands, viewOperandCount, viewOperands, spanView, CIL.MemoryOp.argumentCount,
          Value.hasUnspecified, staticInstruction, memoryInstruction, otherMemoryInstruction, bv2, checkedAt,
          Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]
      cil_loop_advance [climbFrame, sibCutM, sibStore, bvc, pvc, nvc, width, writable, pWidth, readOnly, nWidth,
        nWritable, show (z * 18).toNat ≤ path.length by omega, show 18 ≤ path.length - (z * 18).toNat by omega, bit,
        cut40c, cut58c, show 40 ≤ buffer.length by omega, show 58 ≤ buffer.length by omega, copy1, copy2,
        readOnlyStep]
      have bitN : PLift (¬(position >>> z.toNat) &&& 1#32 = 0#32) := ⟨by rwa [and31 z (by omega)] at bit⟩
      clear bit copy1 copy2 readOnlyStep nodeM1
      have nv2 := frame2.caller_valid formed nValid
      have room2 : access m2 (base.element 1 18) 58 1 true = .ok () :=
        (frame2.confined.access_write _ baseOld 58 1).trans room
      have nodeOld : nodeAt.allocation < memory.nextIdentity := formed.access_bound nAccess
      have nodeAcc2 : access m2 nodeAt 18 1 true = .ok () :=
        (frame2.confined.access_write nodeAt nodeOld 18 1).trans nAccess
      have stack2 : m2.stackLimit = memory.stackLimit :=
        (write_stackLimit w2).trans ((write_stackLimit w1).trans
          ((invoke_preserves_stackLimit _ _ _ _ _ _ _ invoked).trans limit))
      have rP : read m2 base 18 1 = .ok P :=
        frame2.confined.read_apart formed prefixRead (fun entry member => by
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
          rcases member with rfl | rfl
          · exact Or.inr (Or.inl (by simp [Reference.element]))
          · rcases nodeApart with h | h | h
            · exact Or.inl (Ne.symm h)
            · exact Or.inr (Or.inr (by dsimp only at h ⊢; omega))
            · exact Or.inr (Or.inl (by dsimp only at h ⊢; omega)))
      have addrC := (returned.after_write_apart w1 (Or.inr (Or.inl (by
          dsimp only; simp only [Reference.element, addressBytes_length]; omega)))).after_write_apart w2
        (Or.inr (Or.inl (by dsimp only; simp only [Reference.element, addressBytes_length]; omega)))
      have rAddr : read m2 { base with offset := base.offset + 18 } 22 1 = .ok (addressBytes layer tree type keyPair
          (z + 1) (position >>> ((z + 1 &&& 31).toNat % 32))) := by
        have r := addrC.read frame2.wellFormed (by decide)
          (access_slice_zero frame2.wellFormed room2 _ (by rw [addressBytes_length]; decide)
            (by rw [addressBytes_length]; decide))
        rw [addressBytes_length] at r
        simpa [elementBytes_one, Reference.element] using r
      have rSib : read m2 { base with offset := base.offset + (18 + 22) } 18 1 =
          .ok ((pathBytes.drop (18 * z.toNat)).take 18) := by
        have r1 := write_readback _ _ _ _ _ w1
        rw [sibLength'] at r1
        simpa [Reference.element] using
          write_preserves_disjoint_read w2 r1 (Or.inr (Or.inl (by simp only [Reference.element]; omega)))
      have rCur : read m2 { base with offset := base.offset + (18 + 22 + 18) } 18 1 =
          .ok (climbNode P layer tree type keyPair position pathBytes z.toNat start) := by
        have r2 := write_readback _ _ _ _ _ w2
        rw [nodeLength] at r2
        simpa [Reference.element] using r2
      have whole := read_append_of_wellFormed frame2.wellFormed
        (read_append_of_wellFormed frame2.wellFormed (read_append_of_wellFormed frame2.wellFormed rP rAddr) rSib) rCur
      simp only [List.append_assoc] at whole
      rw [show buffer.asReadOnly = (⟨buffer.reference, buffer.length, buffer.width, false⟩ : SpanView) from rfl]
      have roValid : (⟨buffer.reference, buffer.length, buffer.width, false⟩ : SpanView).validate m2 = .ok () := by
        first | exact bv2 | simpa [SpanView.validate] using bv2
      have roValid' : (⟨.address base, buffer.length, 1, false⟩ : SpanView).validate m2 = .ok () := by
        rw [← address, ← width]; exact roValid
      refine CIL.Safety.loop_terminates_call thHolds ((⟨.address base, buffer.length, 1, false⟩ : SpanView),
        base, (36 : W32), P ++ (addressBytes layer tree type keyPair (z + 1)
        (position >>> ((z + 1 &&& 31).toNat % 32)) ++ ((pathBytes.drop (18 * z.toNat)).take 18 ++
          climbNode P layer tree type keyPair position pathBytes z.toNat start)), node, nodeAt)
        (by cil_lookup [climbFrame]) thSite.call
        (by cil_checked_step_normalized [CIL.truth, climbFrame, roValid', nv2, width, writable, nWidth, nWritable,
          address, nAddress])
        (by rfl) ?_ ?_
      · have bytesLength := read_length whole
        refine ⟨frame2.wellFormed, roValid', rfl, rfl, rfl, ?_, ?_, ?_, nv2, nWidth, nWritable, nAddress,
          by omega, nodeAcc2, by rw [stack2]; exact stack, by rw [stack2]; exact stackMax⟩
        · rw [bytesLength]; decide
        · rw [bytesLength]; omega
        · rw [bytesLength]; exact whole
      intro called_1 output_1 call
      obtain ⟨_, invoked_1⟩ := call.invoked
      have confined_1 := call.framed
      have returned_1 := call.post
      clear call
      dsimp only [thContract] at returned_1 confined_1 ⊢
      have calledFormed_1 := invoke_preserves_wellFormed _ _ _ _ _ _ _ frame2.wellFormed invoked_1
      have calledFrame_1 := frame2.after_confined confined_1 calledFormed_1
        (fun entry member => by
          simp only [List.mem_singleton] at member; subst member
          exact ⟨(nodeAt, 1 * 18), by simp, by simp [Within]⟩)
        (fun entry member => by
          simp only [List.mem_singleton] at member; subst member
          exact nodeOld)
      have zs := succ_toNat z (by omega)
      have sibFrame := calledFrame_1.set_local 1 (.span 1 false (some sib))
      simp only [List.set] at sibFrame
      clear calledFrame_1
      cil_loop_recurse recurse (z + 1, sib)
      case invariant =>
        dsimp only
        refine ⟨by rw [zs]; omega,
          (storeLocal_stackLimit storing).trans
            ((invoke_preserves_stackLimit _ _ _ _ _ _ _ invoked_1).trans stack2), ?_⟩
        rw [storedBelow.read nodeAt nodeOld 18 1, returned_1, zs]
        simp only [climbNode, climbStep]
        rw [ite_eq_right_of_eq_false _ _ (eq_false bitN.down),
          show (z + 1 &&& 31).toNat % 32 = (z + 1).toNat from and31 (z + 1) (by rw [zs]; omega), zs,
          succ_ofNat z (by omega)]
        all_goals simp only [List.append_assoc]
      case measure =>
        dsimp only
        rw [zs]
        omega

theorem correctness : HoldsGiven Extracted.program Extracted.ImportsHold
    (fun linked => climbContract.Holds linked climb) := by
  rintro linked ⟨rest, rfl⟩ keccak
  have thHolds := th_holds _ ⟨rest, rfl⟩ keccak
  have waHolds := writeAddress_holds.extend (linked := Extracted.program ++ rest) ⟨rest, rfl⟩
  have found : (Extracted.program ++ rest)[climb]? = some climbBody := by
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp climb.found).1]; exact climb.found
  rintro ⟨buffer, base, layer, tree, type, keyPair, position, path, pathAt, height, node, nodeAt, P, pathBytes, start⟩
    memory ⟨formed, valid, width, writable, address, long, prefixRead, room, pValid, pWidth, readOnly, pAddress, pLong,
      pRead, nValid, nWidth, nWritable, nAddress, nLong, nRead, nAccess, short, nodeApart, pathApart, pathNodeApart,
      stack, stackMax⟩
  have loop := loop_runs memory buffer layer tree type keyPair position path height node base nodeAt formed valid width
    writable pValid pWidth readOnly nValid nWidth nWritable rest found P pathBytes start pathAt prefixRead room pRead
    nRead nAccess nodeApart stack stackMax thHolds waHolds address long pAddress pLong nAddress nLong short pathApart
    pathNodeApart
  obtain ⟨fuel, final, ran, framed, post⟩ := loop
  exact MethodContract.Holds.intro final () ⟨fuel, ran⟩ framed post

#print axioms correctness

end LeanSphincsProof.Climb
