import ExtractedImports
import Nethermind.PQ.Ethereum.LeanSphincs.Hashing
open CIL.Safety
open CIL (W32 W64)
namespace LeanSphincsProof.Fors

bind_method fors forsBody :=
  "System.Void Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN18Core::ForsPublicKey(System.Span`1<System.Byte>,System.UInt64,System.UInt32,System.ReadOnlySpan`1<System.Int32>,System.ReadOnlySpan`1<System.Byte>,System.Span`1<System.Byte>)"
bind_callee th thBody :=
  "System.Void Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN18Core::Th(System.ReadOnlySpan`1<System.Byte>,System.Int32,System.Span`1<System.Byte>)"
  from forsBody [0]
bind_callee writeAddress writeAddressBody :=
  "System.Void Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN18Core::WriteAddress(System.Span`1<System.Byte>,System.Int32,System.UInt64,System.Int32,System.UInt32,System.UInt32,System.UInt32)"
  from forsBody [0]
bind_callee climb climbBody :=
  "System.Void Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN18Core::Climb(System.Span`1<System.Byte>,System.Int32,System.UInt64,System.Int32,System.UInt32,System.UInt32,System.ReadOnlySpan`1<System.Byte>,System.Int32,System.Span`1<System.Byte>)"
  from forsBody
bind_callee writeBigEndian writeBigEndianBody :=
  "System.Void Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN18Core::WriteBigEndian(System.Span`1<System.Byte>,System.UInt64,System.Int32)"
  from writeAddressBody

#eval (fors, th, writeAddress, climb, writeBigEndian)
#eval (forsBody.code.zipIdx.filter (fun (_, n) => n < 18)).map (fun (i, n) => s!"{n}: {(repr i).pretty.take 70}")

prove_write_big_endian writeBigEndian_holds writeBigEndian writeBigEndianBody
prove_write_address writeAddress_holds writeAddress writeAddressBody writeBigEndian_holds Extracted.method3
prove_th th_holds th thBody Extracted.method2
prove_climb climb_holds climb climbBody th writeAddress th_holds writeAddress_holds

bind_call forsAddressSite := writeAddress from forsBody [0]
bind_call forsThSite := th from forsBody [0]
bind_call forsClimbSite := climb from forsBody
bind_entry forsEntry (memory : Memory) (buffer : SpanView) (tree : W64) (leaf : W32) (indices opening key : SpanView)
    (formed : memory.WellFormed) (valid : buffer.validate memory = .ok ()) (width : buffer.width = 1)
    (writable : buffer.writable = true) (iValid : indices.validate memory = .ok ()) (iWidth : indices.width = 4)
    (iReadOnly : indices.writable = false) (oValid : opening.validate memory = .ok ()) (oWidth : opening.width = 1)
    (oReadOnly : opening.writable = false) (kValid : key.validate memory = .ok ()) (kWidth : key.width = 1)
    (kWritable : key.writable = true) :=
  forsBody with [.bufferSpan buffer, .scalar (.i64 tree), .scalar (.i32 leaf), .bufferSpan indices,
    .bufferSpan opening, .bufferSpan key]
  from memory allocating formed simplifying [valid, width, writable, iValid, iWidth, iReadOnly, oValid, oWidth,
    oReadOnly, kValid, kWidth, kWritable]
bind_loop forsLoop := forsBody

/-- The frame at the loop test: the roots buffer, the count's and position's homes, the last part, root and secret,
    and the three span arguments. -/
def forsFrame (memory : Memory) (buffer indices opening : SpanView) (roots home1 home2 : Reference)
    (part root tmp : SpanView) : Frame :=
  { activation := memory.nextIdentity,
    locals := [.span 1 true (some ⟨.address roots, 288, 1, true⟩), .bytes .word32 home1, .bytes .word32 home2,
      .span 1 false (some part), .span 1 true (some root), .span 1 false (some tmp), .span 1 true (some buffer),
      .span 4 false (some indices), .span 1 false (some opening)],
    owned := [roots.allocation, home1.allocation, home2.allocation],
    stackBytes := 0 + stackReservation 288 }

/-- A state of `ForsPublicKey`'s loop: the count, the position and the last part, root and secret. -/
abbrev ForsState (memory : Memory) (buffer indices opening : SpanView) (base keyAt roots home1 home2 : Reference) :=
  FrameState [(base.element 1 18, 1 * 310), (keyAt, 1 * 18)] memory
    [.span 1 true, .word32, .word32, .span 1 false, .span 1 true, .span 1 false, .span 1 true, .span 4 false,
      .span 1 false] (W32 × W32 × SpanView × SpanView × SpanView)
    (fun s => [.span 1 true (some ⟨.address roots, 288, 1, true⟩), .bytes .word32 home1, .bytes .word32 home2,
      .span 1 false (some s.2.2.1), .span 1 true (some s.2.2.2.1), .span 1 false (some s.2.2.2.2),
      .span 1 true (some buffer), .span 4 false (some indices), .span 1 false (some opening)])
    fun s => [none, some (.i32 s.1), some (.i32 s.2.1), none, none, none, none, none, none]

bind_cutpoint forsHeader (memory : Memory) (buffer indices opening : SpanView) (base keyAt roots home1 home2 : Reference)
    (state : ForsState memory buffer indices opening base keyAt roots home1 home2) :=
  forsBody at forsLoop.latch matching (· matches .blt _)
  with forsFrame memory buffer indices opening roots home1 home2 state.values.2.2.1 state.values.2.2.2.1
      state.values.2.2.2.2,
    [.scalar (.i32 16), .scalar (.i32 state.values.1)], state.memory

theorem fors_loop_runs (memory : Memory) (buffer : SpanView) (tree : W64) (leaf : W32) (indices opening key : SpanView)
    (base openingAt keyAt : Reference) (P openingBytes : List (BitVec 8)) (idx : List (BitVec 32))
    (formed : memory.WellFormed) (valid : buffer.validate memory = .ok ()) (width : buffer.width = 1)
    (writable : buffer.writable = true) (address : buffer.reference = .address base) (long : 328 ≤ buffer.length)
    (prefixRead : read memory base 18 1 = .ok P) (room : access memory (base.element 1 18) 310 1 true = .ok ())
    (iValid : indices.validate memory = .ok ()) (iReadOnly : indices.writable = false)
    (iContents : SpanContents memory indices 4 idx) (iLength : idx.length = 16)
    (oValid : opening.validate memory = .ok ()) (oWidth : opening.width = 1) (oReadOnly : opening.writable = false)
    (oAddress : opening.reference = .address openingAt) (oLong : 3168 ≤ opening.length)
    (oRead : read memory openingAt 3168 1 = .ok openingBytes)
    (kValid : key.validate memory = .ok ()) (kWidth : key.width = 1) (kWritable : key.writable = true)
    (kAddress : key.reference = .address keyAt) (kLength : key.length = 18)
    (kAccess : access memory keyAt 18 1 true = .ok ())
    (keyApart : Apart keyAt 18 (base, 328)) (openingApart : Apart openingAt 3168 (base, 328))
    (openingKeyApart : Apart openingAt 3168 (keyAt, 18))
    (indicesApart : ∀ entry ∈ [(base.element 1 18, 1 * 310), (keyAt, 1 * 18)], SpanApart indices entry)
    (stack : stackReservation 288 ≤ memory.stackLimit) (stackMax : memory.stackLimit ≤ maxDynamicStack)
    (rest : CIL.Program) (found : (Extracted.program ++ rest)[fors]? = some forsBody)
    (thHolds : thContract.Holds (Extracted.program ++ rest) th)
    (waHolds : writeAddressContract.Holds (Extracted.program ++ rest) writeAddress)
    (climbHolds : climbContract.Holds (Extracted.program ++ rest) climb) :
    ∃ fuel final, invoke (Extracted.program ++ rest) fuel fors
      [.bufferSpan buffer, .scalar (.i64 tree), .scalar (.i32 leaf), .bufferSpan indices, .bufferSpan opening,
        .bufferSpan key] memory = .ok (final, []) ∧
      (Confined [(base.element 1 18, 1 * 310), (keyAt, 1 * 18)] memory final ∧
        read final keyAt 18 1 = .ok (forsKey P tree leaf idx openingBytes)) := by
  have iWidth : indices.width = 4 := iContents.elementWidth
  obtain ⟨home1, home2, entered, enter⟩ := forsEntry.checked memory buffer tree leaf indices opening key formed valid
    width writable iValid iWidth iReadOnly oValid oWidth oReadOnly kValid kWidth kWritable
  have frameSetup := enterFrame_setup _ _ _ _ _ enter.setup
  have enteredFormed := enter.wellFormed
  obtain ⟨roots, m1, allocated, formed1, fresh, offset, below1, live1, rootsRoom⟩ :=
    allocate_stack (frame := forsEntry.frame memory buffer indices opening home1 home2) (size := 288) enteredFormed
      (by decide) (by decide) (by simpa [forsEntry.frame, frameSetup.stackLimit] using stack)
      (by rw [frameSetup.stackLimit]; exact stackMax)
  refine invoke_loop_induction found ?_ enter.setup
      (forsHeader memory buffer indices opening base keyAt roots home1 home2)
      (fun s => s.values.1.toNat ≤ 16 ∧ s.memory.stackLimit = memory.stackLimit ∧
        read s.memory roots (18 * s.values.1.toNat) 1 = .ok (forsRoots P tree leaf idx openingBytes s.values.1.toNat) ∧
        access s.memory roots 288 1 true = .ok ())
      (fun s => 16 - s.values.1.toNat) (fun first => ?_) ?_
  · cil_checked_side [valid, iValid, oValid, kValid]
  · have allocStep : step forsBody .localloc 2
        [.bufferSpan buffer, .scalar (.i64 tree), .scalar (.i32 leaf), .bufferSpan indices, .bufferSpan opening,
          .bufferSpan key] (forsEntry.frame memory buffer indices opening home1 home2)
        [.scalar (.i64 288#64)] entered = .ok (.next 3 [.reference (.address roots)]
          ({ forsEntry.frame memory buffer indices opening home1 home2 with
            owned := roots.allocation :: (forsEntry.frame memory buffer indices opening home1 home2).owned,
            stackBytes := (forsEntry.frame memory buffer indices opening home1 home2).stackBytes +
              stackReservation 288 } : Frame) m1) := by
      rw [step_localloc_eq]
      simp [unspecifiedOperands, Value.hasUnspecified, CIL.Value.hasUnspecified, localAllocation, allocated,
        Extracted.method0, Bind.bind, Except.bind, Pure.pure, Except.pure]
    have rootsValid : SpanView.validate ⟨.address roots, 288, 1, true⟩ m1 = .ok () :=
      SpanView.validate_of_access formed1 (by simpa using rootsRoom) (by decide) (by decide)
    have rootsStore := storeLocal_span m1 (some ⟨.null, 0, 1, true⟩) ⟨.address roots, 288, 1, true⟩ 1 true rootsValid
      rfl rfl
    have frame1 := (enter.frame [(base.element 1 18, 1 * 310), (keyAt, 1 * 18)]).after_confined
      (called := []) (Confined.ofMemoryBelow below1 (Nat.le_refl _) (by rw [← fresh]; exact Nat.le_of_lt live1))
      formed1 (by simp) (by simp)
    cil_loop_recurse first ((0 : W32), (0 : W32), (⟨.null, 0, 1, false⟩ : SpanView),
        (⟨.null, 0, 1, true⟩ : SpanView), (⟨.null, 0, 1, false⟩ : SpanView))
      [allocStep, rootsValid, rootsStore, forsFrame]
    case invariant =>
      sorry
  rintro ⟨⟨c, position, part, root, tmp⟩, m, frame⟩ ⟨bounded, limit, rootsRead, rootsAccess⟩ recurse
  sorry

end LeanSphincsProof.Fors
