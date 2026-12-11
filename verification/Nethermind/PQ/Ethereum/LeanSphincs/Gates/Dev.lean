import ExtractedImports
import Nethermind.PQ.Ethereum.LeanSphincs.Wots
import Nethermind.PQ.Ethereum.LeanSphincs.Fors
import Nethermind.PQ.Ethereum.LeanSphincs.Digest
import Nethermind.PQ.Ethereum.LeanSphincs.Positions
open CIL.Safety
open CIL (W32 W64)
namespace LeanSphincsProof.Verify

bind_method verify verifyBody :=
  "System.Boolean Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN18Core::Verify(System.ReadOnlySpan`1<System.Byte>,System.ReadOnlySpan`1<System.Byte>,System.ReadOnlySpan`1<System.Byte>)"
bind_callee writeDigestInput writeDigestInputBody :=
  "System.Void Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN18Core::WriteDigestInput(System.Span`1<System.Byte>,System.ReadOnlySpan`1<System.Byte>,System.ReadOnlySpan`1<System.Byte>,System.ReadOnlySpan`1<System.Byte>,System.ReadOnlySpan`1<System.Byte>)"
  from verifyBody
bind_callee context contextBody := call 0 from writeDigestInputBody [0]
bind_callee splitDigest splitDigestBody :=
  "System.UInt32 Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN18Core::SplitDigest(System.ReadOnlySpan`1<System.Byte>,System.Span`1<System.Int32>)"
  from verifyBody
bind_callee treeMethod treeBody :=
  "System.UInt64 Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN18Core::PositionTree(System.UInt32,System.Int32)"
  from verifyBody [0]
bind_callee leafMethod leafBody :=
  "System.UInt32 Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN18Core::PositionLeaf(System.UInt32,System.Int32)"
  from verifyBody [0]
bind_callee heightMethod heightBody :=
  "System.Int32 Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN18Core::Height(System.Int32)"
  from verifyBody
bind_callee layerOffsetMethod layerOffsetBody :=
  "System.Int32 Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN18Core::LayerOffset(System.Int32)"
  from verifyBody
bind_callee fors forsBody :=
  "System.Void Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN18Core::ForsPublicKey(System.Span`1<System.Byte>,System.UInt64,System.UInt32,System.ReadOnlySpan`1<System.Int32>,System.ReadOnlySpan`1<System.Byte>,System.Span`1<System.Byte>)"
  from verifyBody
bind_callee wots wotsBody :=
  "System.Boolean Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN18Core::WotsPublicKey(System.Span`1<System.Byte>,System.Int32,System.UInt64,System.UInt32,System.ReadOnlySpan`1<System.Byte>,System.ReadOnlySpan`1<System.Byte>,System.Span`1<System.Byte>)"
  from verifyBody
bind_callee climb climbBody :=
  "System.Void Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN18Core::Climb(System.Span`1<System.Byte>,System.Int32,System.UInt64,System.Int32,System.UInt32,System.UInt32,System.ReadOnlySpan`1<System.Byte>,System.Int32,System.Span`1<System.Byte>)"
  from verifyBody
bind_callee th thBody :=
  "System.Void Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN18Core::Th(System.ReadOnlySpan`1<System.Byte>,System.Int32,System.Span`1<System.Byte>)"
  from forsBody [0]
bind_callee writeAddress writeAddressBody :=
  "System.Void Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN18Core::WriteAddress(System.Span`1<System.Byte>,System.Int32,System.UInt64,System.Int32,System.UInt32,System.UInt32,System.UInt32)"
  from forsBody [0]
bind_callee digitsMethod digitsBody :=
  "System.Int32 Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN18Core::Digits(System.ReadOnlySpan`1<System.Byte>,System.Span`1<System.Int32>)"
  from wotsBody
bind_callee writeBigEndian writeBigEndianBody :=
  "System.Void Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN18Core::WriteBigEndian(System.Span`1<System.Byte>,System.UInt64,System.Int32)"
  from writeAddressBody [0]

#eval (verify, writeDigestInput, context, splitDigest, treeMethod, leafMethod, heightMethod, layerOffsetMethod,
  fors, wots, climb, th, writeAddress, digitsMethod, writeBigEndian)

bind_entry verifyEntry (memory : Memory) (publicKey message signature : SpanView) (formed : memory.WellFormed)
    (pValid : publicKey.validate memory = .ok ()) (pWidth : publicKey.width = 1)
    (pReadOnly : publicKey.writable = false) (mValid : message.validate memory = .ok ())
    (mWidth : message.width = 1) (mReadOnly : message.writable = false)
    (sValid : signature.validate memory = .ok ()) (sWidth : signature.width = 1)
    (sReadOnly : signature.writable = false) :=
  verifyBody with [.bufferSpan publicKey, .bufferSpan message, .bufferSpan signature]
  from memory allocating formed simplifying [pValid, pWidth, pReadOnly, mValid, mWidth, mReadOnly, sValid, sWidth,
    sReadOnly]
bind_loop layerLoop := verifyBody

prove_write_big_endian writeBigEndian_holds writeBigEndian writeBigEndianBody
prove_write_address writeAddress_holds writeAddress writeAddressBody writeBigEndian_holds Extracted.method7
prove_th th_holds th thBody Extracted.method6
prove_climb climb_holds climb climbBody th writeAddress th_holds writeAddress_holds
prove_fors fors_holds fors forsBody th writeAddress climb th_holds writeAddress_holds climb_holds
prove_digits digits_holds digitsMethod digitsBody
prove_wots wots_holds wots wotsBody th writeAddress digitsMethod th_holds writeAddress_holds digits_holds 15
prove_split_digest splitDigest_holds splitDigest splitDigestBody
prove_write_digest_input writeDigestInput_holds writeDigestInput writeDigestInputBody Extracted.method13 context_holds
  context Extracted.method14StaticFields
prove_positions height_holds layerOffset_holds positionTree_holds positionLeaf_holds heightMethod layerOffsetMethod
  treeMethod leafMethod

/-- The arguments of a `Verify` call and the bytes its spans hold. -/
structure VerifyCall where
  publicKey : SpanView
  publicKeyAt : Reference
  pk : List (BitVec 8)
  message : SpanView
  messageAt : Reference
  m : List (BitVec 8)
  signature : SpanView
  signatureAt : Reference
  sig : List (BitVec 8)

/-- `Verify(publicKey, message, signature)`: for three read-only byte spans, returns `verifyBytes` of their bytes and
    writes no caller memory, given the static data `get_Context` reads. -/
def verifyContract (descriptors : List CIL.StaticDescriptor) : MethodContract VerifyCall Bool where
  args c := [.bufferSpan c.publicKey, .bufferSpan c.message, .bufferSpan c.signature]
  results ok := [.scalar (.i32 (if ok then 1#32 else 0#32))]
  pre c memory := memory.WellFormed ∧ StaticWorldValid descriptors memory ∧
    c.publicKey.validate memory = .ok () ∧ c.publicKey.width = 1 ∧ c.publicKey.writable = false ∧
    c.publicKey.reference = .address c.publicKeyAt ∧ read memory c.publicKeyAt c.publicKey.length 1 = .ok c.pk ∧
    c.message.validate memory = .ok () ∧ c.message.width = 1 ∧ c.message.writable = false ∧
    c.message.reference = .address c.messageAt ∧ read memory c.messageAt c.message.length 1 = .ok c.m ∧
    c.signature.validate memory = .ok () ∧ c.signature.width = 1 ∧ c.signature.writable = false ∧
    c.signature.reference = .address c.signatureAt ∧ read memory c.signatureAt c.signature.length 1 = .ok c.sig ∧
    stackReservation 132 + stackReservation 32 + stackReservation 64 + stackReservation 688 + stackReservation 18 ≤
      memory.stackLimit ∧
    stackReservation 32 + stackReservation 144 + stackReservation 648 ≤ memory.stackLimit ∧
    stackReservation 288 ≤ memory.stackLimit ∧ memory.stackLimit ≤ maxDynamicStack
  footprint _ := []
  post c _ _ ok := ok = verifyBytes c.pk c.m c.sig

/-- The frame of `Verify` before its key buffers: the public key prefix, the digest input, hash and indices buffers, the
    numeric homes and the three span arguments. -/
def verifyPrefixFrame (memory : Memory) (publicKey message signature p : SpanView)
    (digestAt hashAt indicesAt home4 home7 home8 home9 home10 : Reference) : Frame :=
  { activation := memory.nextIdentity,
    locals := [.span 1 false (some p), .span 1 true (some ⟨.address digestAt, 132, 1, true⟩),
      .span 1 true (some ⟨.address hashAt, 32, 1, true⟩), .span 4 true (some ⟨.address indicesAt, 16, 4, true⟩),
      .bytes .word32 home4, .span 1 true (some ⟨.null, 0, 1, true⟩), .span 1 true (some ⟨.null, 0, 1, true⟩),
      .bytes .word64 home7, .bytes .word32 home8, .bytes .word32 home9, .bytes .word32 home10,
      .span 1 false (some ⟨.null, 0, 1, false⟩), .span 1 false (some publicKey), .span 1 false (some message),
      .span 1 false (some signature)],
    owned := [indicesAt.allocation, hashAt.allocation, digestAt.allocation, home4.allocation, home7.allocation,
      home8.allocation, home9.allocation, home10.allocation],
    stackBytes := 0 + stackReservation 132 + stackReservation 32 + stackReservation 64 }

/-- The frame of `Verify` from its key buffers on, with the layer's part of the signature. -/
def verifyFrame (memory : Memory) (publicKey message signature p : SpanView)
    (digestAt hashAt indicesAt bufferAt nodeAt home4 home7 home8 home9 home10 : Reference) (part : SpanView) : Frame :=
  { activation := memory.nextIdentity,
    locals := [.span 1 false (some p), .span 1 true (some ⟨.address digestAt, 132, 1, true⟩),
      .span 1 true (some ⟨.address hashAt, 32, 1, true⟩), .span 4 true (some ⟨.address indicesAt, 16, 4, true⟩),
      .bytes .word32 home4, .span 1 true (some ⟨.address bufferAt, 688, 1, true⟩),
      .span 1 true (some ⟨.address nodeAt, 18, 1, true⟩), .bytes .word64 home7, .bytes .word32 home8,
      .bytes .word32 home9, .bytes .word32 home10, .span 1 false (some part), .span 1 false (some publicKey),
      .span 1 false (some message), .span 1 false (some signature)],
    owned := [nodeAt.allocation, bufferAt.allocation, indicesAt.allocation, hashAt.allocation, digestAt.allocation,
      home4.allocation, home7.allocation, home8.allocation, home9.allocation, home10.allocation],
    stackBytes := 0 + stackReservation 132 + stackReservation 32 + stackReservation 64 + stackReservation 688 +
      stackReservation 18 }

/-- A state at `Verify`'s layer test: the tree, the leaf, the layer, the height and the layer's part. -/
abbrev VerifyState (memory : Memory) (publicKey message signature p : SpanView)
    (digestAt hashAt indicesAt bufferAt nodeAt home4 home7 home8 home9 home10 : Reference) (index : W32) :=
  FrameState [] memory
    [.span 1 false, .span 1 true, .span 1 true, .span 4 true, .word32, .span 1 true, .span 1 true, .word64, .word32,
      .word32, .word32, .span 1 false, .span 1 false, .span 1 false, .span 1 false]
    (W64 × W32 × W32 × W32 × SpanView)
    (fun s => (verifyFrame memory publicKey message signature p digestAt hashAt indicesAt bufferAt nodeAt home4 home7
      home8 home9 home10 s.2.2.2.2).locals)
    fun s => [none, none, none, none, some (.i32 index), none, none, some (.i64 s.1), some (.i32 s.2.1),
      some (.i32 s.2.2.1), some (.i32 s.2.2.2.1), none, none, none, none]

bind_call verifyWriteDigestSite := writeDigestInput from verifyBody
bind_call verifyKeccakSite := 15 from verifyBody
bind_call verifySplitSite := splitDigest from verifyBody
bind_call verifyTreeSite := treeMethod from verifyBody [0]
bind_call verifyLeafSite := leafMethod from verifyBody [0]
bind_call verifyLayerTreeSite := treeMethod from verifyBody [1]
bind_call verifyLayerLeafSite := leafMethod from verifyBody [1]
bind_call verifyHeightSite := heightMethod from verifyBody
bind_call verifyOffsetSite := layerOffsetMethod from verifyBody
bind_call verifyForsSite := fors from verifyBody
bind_call verifyWotsSite := wots from verifyBody
bind_call verifyClimbSite := climb from verifyBody
bind_cutpoint layerHeader (memory : Memory) (publicKey message signature p : SpanView)
    (digestAt hashAt indicesAt bufferAt nodeAt home4 home7 home8 home9 home10 : Reference) (index : W32)
    (state : VerifyState memory publicKey message signature p digestAt hashAt indicesAt bufferAt nodeAt home4 home7 home8
      home9 home10 index) :=
  verifyBody at layerLoop.latch matching (· matches .blt _)
  with verifyFrame memory publicKey message signature p digestAt hashAt indicesAt bufferAt nodeAt home4 home7 home8 home9
      home10 state.values.2.2.2.2,
    [.scalar (.i32 3), .scalar (.i32 state.values.2.2.1)], state.memory

private theorem word_eq_iff (n k : Nat) (bound : n < 2 ^ 31) (small : k < 2 ^ 31) :
    BitVec.ofNat 32 n = BitVec.ofNat 32 k ↔ n = k := by
  constructor
  · intro same
    have := congrArg BitVec.toNat same
    simp only [BitVec.toNat_ofNat] at this
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  · intro same; rw [same]

set_option maxHeartbeats 4000000 in
theorem verify_runs (c : VerifyCall) (memory : Memory)
    (permitted : (verifyContract digestContextDescriptors).pre c memory) (rest : CIL.Program)
    (found : (Extracted.program ++ rest)[verify]? = some verifyBody)
    (wdHolds : (writeDigestInputContract digestContextDescriptors).Holds (Extracted.program ++ rest) writeDigestInput)
    (splitHolds : splitDigestContract.Holds (Extracted.program ++ rest) splitDigest)
    (treeHolds : positionTreeContract.Holds (Extracted.program ++ rest) positionTree)
    (leafHolds : positionLeafContract.Holds (Extracted.program ++ rest) positionLeaf)
    (heightHolds : heightContract.Holds (Extracted.program ++ rest) heightMethod)
    (offsetHolds : layerOffsetContract.Holds (Extracted.program ++ rest) layerOffsetMethod)
    (forsHolds : forsContract.Holds (Extracted.program ++ rest) fors)
    (wotsHolds : wotsContract.Holds (Extracted.program ++ rest) wots)
    (climbHolds : climbContract.Holds (Extracted.program ++ rest) climb)
    (keccakHolds : Nethermind.PQ.Hashing.keccak256Contract.Holds (Extracted.program ++ rest) 15) :
    ∃ fuel final values, invoke (Extracted.program ++ rest) fuel verify
        ((verifyContract digestContextDescriptors).args c) memory = .ok (final, values) ∧
      (Confined ((verifyContract digestContextDescriptors).footprint c) memory final ∧
        (verifyContract digestContextDescriptors).Returns c memory final values) := by
  obtain ⟨publicKey, publicKeyAt, pk, message, messageAt, mBytes, signature, signatureAt, sig⟩ := c
  obtain ⟨formed, world, pValid, pWidth, pReadOnly, pAddress, pRead, mValid, mWidth, mReadOnly, mAddress, mRead,
    sValid, sWidth, sReadOnly, sAddress, sRead, ownStack, wotsStack, forsStack, stackMax⟩ := permitted
  dsimp only [verifyContract] at *
  obtain ⟨home4, home7, home8, home9, home10, entered, enter⟩ := verifyEntry.checked memory publicKey message signature
    formed pValid pWidth pReadOnly mValid mWidth mReadOnly sValid sWidth sReadOnly
  have frameSetup := enterFrame_setup _ _ _ _ _ enter.setup
  have enteredFormed := enter.wellFormed
  have pkLength : pk.length = publicKey.length := read_length pRead
  have mLength : mBytes.length = message.length := read_length mRead
  have sigLength : sig.length = signature.length := read_length sRead
  have pBound := publicKey.length_bounded memory pValid
  have mBound := message.length_bounded memory mValid
  have sBound := signature.length_bounded memory sValid
  refine invoke_loop_satisfies (α := Empty) found ?_ enter.setup (fun e => e.elim) (fun _ => True) (fun _ => 0)
    (fun _ => ?_) (fun e => e.elim)
  · cil_checked_side [pValid, mValid, sValid]
  have initTrue : verifyBody.declared.initLocals = true := by first | rfl | decide
  have homeBounds : ∀ id ∈ [home4.allocation, home7.allocation, home8.allocation, home9.allocation, home10.allocation],
      memory.nextIdentity ≤ id ∧ id < entered.nextIdentity := fun id member =>
    frameSetup.fresh.2 id (by simpa [verifyEntry.frame] using member)
  have owned0 : ∀ id ∈ (verifyEntry.frame memory publicKey message signature home4 home7 home8 home9 home10).owned,
      memory.nextIdentity ≤ id := fun id member => (frameSetup.fresh.2 id member).1
  by_cases pk36 : publicKey.length = 36
  rotate_left
  · have differ : BitVec.ofNat 32 publicKey.length ≠ 36#32 := fun same =>
      pk36 ((word_eq_iff _ 36 pBound (by decide)).mp same)
    have framed := (enter.frame []).confined.after_leaveFrame owned0
    cil_loop_finish [differ]
    all_goals first
      | exact ⟨framed, false, rfl, by simp [verifyBytes, pkLength, pk36]⟩
      | exact framed
      | exact ⟨false, rfl, by simp [verifyBytes, pkLength, pk36]⟩
  by_cases m36 : message.length = 36
  rotate_left
  · have differ : BitVec.ofNat 32 message.length ≠ 36#32 := fun same =>
      m36 ((word_eq_iff _ 36 mBound (by decide)).mp same)
    have framed := (enter.frame []).confined.after_leaveFrame owned0
    cil_loop_finish [pk36, differ]
    all_goals first
      | exact ⟨framed, false, rfl, by simp [verifyBytes, mLength, m36]⟩
      | exact framed
      | exact ⟨false, rfl, by simp [verifyBytes, mLength, m36]⟩
  by_cases s5646 : signature.length = 5646
  rotate_left
  · have differ : BitVec.ofNat 32 signature.length ≠ 5646#32 := fun same =>
      s5646 ((word_eq_iff _ 5646 sBound (by decide)).mp same)
    have framed := (enter.frame []).confined.after_leaveFrame owned0
    cil_loop_finish [pk36, m36, differ]
    all_goals first
      | exact ⟨framed, false, rfl, by simp [verifyBytes, sigLength, s5646]⟩
      | exact framed
      | exact ⟨false, rfl, by simp [verifyBytes, sigLength, s5646]⟩
  have baseFrame := enter.frame []
  have worldE : StaticWorldValid digestContextDescriptors entered :=
    enterFrame_preserves_static_world _ _ _ _ _ _ formed world enter.setup
  obtain ⟨p, pCut, pLen, pW, pWr⟩ := SpanView.slice_succeeds publicKey memory 0 18 pValid (by omega)
  have pValidM := SpanView.slice_valid _ _ _ _ _ pCut
  have pAt : p.reference = .address publicKeyAt := by
    rw [SpanView.slice_reference _ _ _ _ _ publicKeyAt pAddress pCut]; simp
  have pCutE := baseFrame.caller_slice formed pCut
  have pValidE := baseFrame.caller_valid formed pValidM
  have pStore := storeLocal_span entered (some ⟨.null, 0, 1, false⟩) p 1 false pValidE (by rw [pW, pWidth])
    (by rw [pWr, pReadOnly])
  obtain ⟨digestAt, m1, allocated1, formed1, fresh1, offset1, below1, live1, digestRoom⟩ :=
    allocate_stack (frame := { verifyEntry.frame memory publicKey message signature home4 home7 home8 home9 home10 with
        locals := (verifyEntry.frame memory publicKey message signature home4 home7 home8 home9 home10).locals.set 0
          (.span 1 false (some p)) })
      (size := 132) enteredFormed (by decide) (by decide)
      (by simp only [verifyEntry.frame, frameSetup.stackLimit]; omega) (by rw [frameSetup.stackLimit]; exact stackMax)
  have digestValid : SpanView.validate ⟨.address digestAt, 132, 1, true⟩ m1 = .ok () :=
    SpanView.validate_of_access formed1 (by simpa using digestRoom) (by decide) (by decide)
  have digestStore := storeLocal_span m1 (some ⟨.null, 0, 1, true⟩) ⟨.address digestAt, 132, 1, true⟩ 1 true
    digestValid rfl rfl
  obtain ⟨hashAt, m2, allocated2, formed2, fresh2, offset2, below2, live2, hashRoom⟩ :=
    allocate_stack (frame := { verifyEntry.frame memory publicKey message signature home4 home7 home8 home9 home10 with
        locals := ((verifyEntry.frame memory publicKey message signature home4 home7 home8 home9 home10).locals.set 0
          (.span 1 false (some p))).set 1 (.span 1 true (some ⟨.address digestAt, 132, 1, true⟩)),
        owned := digestAt.allocation ::
          (verifyEntry.frame memory publicKey message signature home4 home7 home8 home9 home10).owned,
        stackBytes := (verifyEntry.frame memory publicKey message signature home4 home7 home8 home9 home10).stackBytes +
          stackReservation 132 })
      (size := 32) formed1 (by decide) (by decide)
      (by simp only [verifyEntry.frame, allocateStack_stackLimit allocated1, frameSetup.stackLimit]; omega)
      (by rw [allocateStack_stackLimit allocated1, frameSetup.stackLimit]; exact stackMax)
  have hashValid : SpanView.validate ⟨.address hashAt, 32, 1, true⟩ m2 = .ok () :=
    SpanView.validate_of_access formed2 (by simpa using hashRoom) (by decide) (by decide)
  have hashStore := storeLocal_span m2 (some ⟨.null, 0, 1, true⟩) ⟨.address hashAt, 32, 1, true⟩ 1 true
    hashValid rfl rfl
  obtain ⟨indicesAt, m3, allocated3, formed3, fresh3, offset3, below3, live3, indicesRoom⟩ :=
    allocate_stack (frame := { verifyEntry.frame memory publicKey message signature home4 home7 home8 home9 home10 with
        locals := (((verifyEntry.frame memory publicKey message signature home4 home7 home8 home9 home10).locals.set 0
          (.span 1 false (some p))).set 1 (.span 1 true (some ⟨.address digestAt, 132, 1, true⟩))).set 2
          (.span 1 true (some ⟨.address hashAt, 32, 1, true⟩)),
        owned := hashAt.allocation :: digestAt.allocation ::
          (verifyEntry.frame memory publicKey message signature home4 home7 home8 home9 home10).owned,
        stackBytes := (verifyEntry.frame memory publicKey message signature home4 home7 home8 home9 home10).stackBytes +
          stackReservation 132 + stackReservation 32 })
      (size := 64) formed2 (by decide) (by decide)
      (by simp only [verifyEntry.frame, allocateStack_stackLimit allocated2, allocateStack_stackLimit allocated1,
        frameSetup.stackLimit]; omega)
      (by rw [allocateStack_stackLimit allocated2, allocateStack_stackLimit allocated1, frameSetup.stackLimit]
          exact stackMax)
  have indicesValid : SpanView.validate ⟨.address indicesAt, 16, 4, true⟩ m3 = .ok () :=
    SpanView.validate_of_access formed3 (by simpa using indicesRoom) (by decide) (by decide)
  have indicesStore := storeLocal_span m3 (some ⟨.null, 0, 4, true⟩) ⟨.address indicesAt, 16, 4, true⟩ 4 true
    indicesValid rfl rfl
  simp only [verifyEntry.frame, List.set] at allocated1 allocated2 allocated3
  have world3 : StaticWorldValid digestContextDescriptors m3 :=
    allocateStack_preserves_static_world formed2 (allocateStack_preserves_static_world formed1
      (allocateStack_preserves_static_world enteredFormed worldE allocated1) allocated2) allocated3
  have frame1 := baseFrame.after_confined (called := [])
    (Confined.ofMemoryBelow below1 (Nat.le_refl _) (by rw [← fresh1]; exact Nat.le_of_lt live1)) formed1 (by simp)
    (by simp)
  have frame2 := frame1.after_confined (called := [])
    (Confined.ofMemoryBelow below2 (Nat.le_refl _) (by rw [← fresh2]; exact Nat.le_of_lt live2)) formed2 (by simp)
    (by simp)
  have frame3 := frame2.after_confined (called := [])
    (Confined.ofMemoryBelow below3 (Nat.le_refl _) (by rw [← fresh3]; exact Nat.le_of_lt live3)) formed3 (by simp)
    (by simp)
  have h4 := homeBounds home4.allocation (by simp)
  have h7 := homeBounds home7.allocation (by simp)
  have h8 := homeBounds home8.allocation (by simp)
  have h9 := homeBounds home9.allocation (by simp)
  have h10 := homeBounds home10.allocation (by simp)
  have enteredGrows : memory.nextIdentity ≤ entered.nextIdentity := Nat.le_of_lt (Nat.lt_of_le_of_lt h4.1 h4.2)
  have digestYoung : entered.nextIdentity = digestAt.allocation := fresh1.symm
  have hashAfter : digestAt.allocation < hashAt.allocation := by rw [fresh2]; exact live1
  have indicesAfter : hashAt.allocation < indicesAt.allocation := by rw [fresh3]; exact live2
  have pkOld : publicKeyAt.allocation < memory.nextIdentity := formed.access_bound (read_access pRead)
  have mOld : messageAt.allocation < memory.nextIdentity := formed.access_bound (read_access mRead)
  have sOld : signatureAt.allocation < memory.nextIdentity := formed.access_bound (read_access sRead)
  have digestNew : memory.nextIdentity ≤ digestAt.allocation := digestYoung ▸ enteredGrows
  -- the arguments of `WriteDigestInput`
  obtain ⟨sR, sRCut, sRLen, sRW, sRWr⟩ := SpanView.slice_succeeds signature memory 0 18 sValid (by omega)
  obtain ⟨root, rootCut, rootLen, rootW, rootWr⟩ := SpanView.slice_succeeds publicKey memory 18 18 pValid (by omega)
  have sRAt : sR.reference = .address signatureAt := by
    rw [SpanView.slice_reference _ _ _ _ _ signatureAt sAddress sRCut]; simp
  have rootAt : root.reference = .address { publicKeyAt with offset := publicKeyAt.offset + 18 } := by
    rw [SpanView.slice_reference _ _ _ _ _ publicKeyAt pAddress rootCut]; simp [pWidth]
  have readsKept : ∀ {r : Reference} {n : Nat} {bytes : List (BitVec 8)}, r.allocation < memory.nextIdentity →
      read memory r n 1 = .ok bytes → read m3 r n 1 = .ok bytes := fun old r0 =>
    frame3.confined.read_apart formed r0 (fun _ member => by simp at member)
  have sRRead : read m3 signatureAt 18 1 = .ok (sig.take 18) := by
    have r0 := read_slice_bytes formed sRead 0 18 (by decide) (by omega)
    simpa using readsKept sOld r0
  have pRead18 : read m3 publicKeyAt 18 1 = .ok (pk.take 18) := by
    have r0 := read_slice_bytes formed pRead 0 18 (by decide) (by omega)
    simpa using readsKept pkOld r0
  have rootRead : read m3 { publicKeyAt with offset := publicKeyAt.offset + 18 } 18 1 = .ok (pk.drop 18) := by
    have r0 := read_slice_bytes formed pRead 18 18 (by decide) (by omega)
    rw [show (pk.drop 18).take 18 = pk.drop 18 from List.take_of_length_le (by simp; omega)] at r0
    exact readsKept pkOld r0
  have mRead3 : read m3 messageAt 36 1 = .ok mBytes := by
    rw [← m36]; exact readsKept mOld mRead
  have digestOld : ∀ {r : Reference}, r.allocation < memory.nextIdentity → ∀ n, Apart r n (digestAt, 1 * 132) :=
    fun old _ => Or.inl (Nat.ne_of_lt (Nat.lt_of_lt_of_le old digestNew))
  have sRSource : Source m3 sR signatureAt 18 (sig.take 18) digestAt 132 :=
    ⟨frame3.caller_valid formed (SpanView.slice_valid _ _ _ _ _ sRCut), by rw [sRW, sWidth],
      by rw [sRWr, sReadOnly], sRAt, sRLen, sRRead, digestOld sOld 18⟩
  have pSource : Source m3 p publicKeyAt 18 (pk.take 18) digestAt 132 :=
    ⟨frame3.caller_valid formed pValidM, by rw [pW, pWidth], by rw [pWr, pReadOnly], pAt, pLen, pRead18,
      digestOld pkOld 18⟩
  have rootSource : Source m3 root { publicKeyAt with offset := publicKeyAt.offset + 18 } 18 (pk.drop 18) digestAt 132 :=
    ⟨frame3.caller_valid formed (SpanView.slice_valid _ _ _ _ _ rootCut), by rw [rootW, pWidth],
      by rw [rootWr, pReadOnly], rootAt, rootLen, rootRead, digestOld pkOld 18⟩
  have mSource : Source m3 message messageAt 36 mBytes digestAt 132 :=
    ⟨frame3.caller_valid formed mValid, mWidth, mReadOnly, mAddress, m36, mRead3, digestOld mOld 36⟩
  have digestAcc3 : access m3 digestAt 132 1 true = .ok () := by
    rw [below3.access digestAt (Nat.lt_trans live1 (by rw [← fresh2]; exact live2)), below2.access digestAt live1]
    exact digestRoom
  have digestValid3 : SpanView.validate ⟨.address digestAt, 132, 1, true⟩ m3 = .ok () :=
    SpanView.validate_of_access formed3 (by simpa using digestAcc3) (by decide) (by decide)
  cil_loop_advance [initTrue, pk36, m36, s5646, pCutE, pStore, allocated1, digestValid, digestStore, allocated2,
    hashValid, hashStore, allocated3, indicesValid, indicesStore, frame3.caller_slice formed sRCut,
    frame3.caller_slice formed rootCut, frame3.caller_valid formed pValid, frame3.caller_valid formed sValid,
    frame3.caller_valid formed mValid, digestValid3, pWidth, sWidth, mWidth, pReadOnly, sReadOnly, mReadOnly]
  have homeApart : ∀ (fresh : Reference), entered.nextIdentity ≤ fresh.allocation →
      ∀ (index : Nat) (kind : CIL.LocalKind) (home : Reference),
        (verifyEntry.frame memory publicKey message signature home4 home7 home8 home9 home10).locals[index]? =
          some (.bytes kind home) → home.allocation ≠ fresh.allocation := by
    intro fresh young index kind home slot
    rcases index with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | index <;>
      simp [verifyEntry.frame] at slot
    all_goals (obtain ⟨-, rfl⟩ := slot
               exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (homeBounds _ (by simp)).2 young))
  refine CIL.Safety.loop_terminates_call wdHolds
    (⟨⟨.address digestAt, 132, 1, true⟩, digestAt, sR, signatureAt, sig.take 18, p, publicKeyAt, pk.take 18, root,
      { publicKeyAt with offset := publicKeyAt.offset + 18 }, pk.drop 18, message, messageAt, mBytes⟩ : DigestInputCall)
    (by cil_lookup [verifyPrefixFrame]) verifyWriteDigestSite.call
    (by cil_checked_step_normalized [CIL.truth, verifyPrefixFrame, digestValid3,
      frame3.caller_valid formed (SpanView.slice_valid _ _ _ _ _ sRCut), frame3.caller_valid formed pValidM,
      frame3.caller_valid formed (SpanView.slice_valid _ _ _ _ _ rootCut), frame3.caller_valid formed mValid])
    (by rfl) ?_ ?_
  · exact ⟨frame3.wellFormed, world3, digestValid3, rfl, rfl, rfl, by decide, digestAcc3, sRSource, pSource, rootSource,
      mSource⟩
  intro mW outW callW
  obtain ⟨_, invokedW⟩ := callW.invoked
  have confinedW := callW.framed
  have writtenW := callW.post
  clear callW
  dsimp only [writeDigestInputContract] at writtenW confinedW ⊢
  have formedW := invoke_preserves_wellFormed _ _ _ _ _ _ _ frame3.wellFormed invokedW
  have frameW := frame3.after_owned confinedW formedW (fresh := [(digestAt, 1 * 132)])
    (fun entry member => ⟨entry, List.mem_append_left _ member, by simp [Within]⟩)
    (fun entry member => by simp only [List.mem_singleton] at member; subst member; exact digestNew)
    (fun index kind home slot entry member => by
      simp only [List.mem_singleton] at member; subst member
      exact homeApart digestAt (by rw [digestYoung]) index kind home slot)
  have limitW : mW.stackLimit = memory.stackLimit := by
    rw [invoke_preserves_stackLimit _ _ _ _ _ _ _ invokedW, allocateStack_stackLimit allocated3,
      allocateStack_stackLimit allocated2, allocateStack_stackLimit allocated1, frameSetup.stackLimit]
  have hashOld3 : hashAt.allocation < m3.nextIdentity := Nat.lt_trans live2 (by rw [← fresh3]; exact live3)
  have hashAcc3 : access m3 hashAt 32 1 true = .ok () := by
    rw [below3.access hashAt live2]; exact hashRoom
  have indicesAcc3 : access m3 indicesAt 64 1 true = .ok () := indicesRoom
  have keptW : ∀ {r : Reference} {n : Nat}, r.allocation ≠ digestAt.allocation → r.allocation < m3.nextIdentity →
      access m3 r n 1 true = .ok () → access mW r n 1 true = .ok () := fun _ old acc =>
    (confinedW.access_write _ old _ 1).trans acc
  have hashAccW : access mW hashAt 32 1 true = .ok () :=
    (confinedW.access_write hashAt hashOld3 32 1).trans hashAcc3
  have indicesAccW : access mW indicesAt 64 1 true = .ok () :=
    (confinedW.access_write indicesAt (formed3.access_bound indicesAcc3) 64 1).trans indicesAcc3
  have digestAccW : access mW digestAt 132 1 true = .ok () :=
    (confinedW.access_write digestAt (formed3.access_bound digestAcc3) 132 1).trans digestAcc3
  have inputLength : (digestInputBytes (sig.take 18) (pk.take 18) (pk.drop 18) mBytes).length = 132 := by
    have context : contextBytes.length = 40 := by decide
    simp only [digestInputBytes, List.length_append, List.length_take, List.length_drop, context, List.length_cons,
      List.length_nil, sigLength, pkLength, mLength, s5646, pk36, m36]
  have inputRead : read mW digestAt 132 1 = .ok (digestInputBytes (sig.take 18) (pk.take 18) (pk.drop 18) mBytes) := by
    have r := writtenW.read formedW (by decide) (by rw [inputLength]; simpa using digestAccW)
    rw [inputLength] at r
    simpa [elementBytes_one] using r
  have digestROValid : SpanView.validate ⟨.address digestAt, 132, 1, false⟩ mW = .ok () :=
    SpanView.validate_of_access formedW (by simpa using read_access inputRead) (by decide) (by decide)
  have digestValidW : SpanView.validate ⟨.address digestAt, 132, 1, true⟩ mW = .ok () :=
    SpanView.validate_of_access formedW (by simpa using digestAccW) (by decide) (by decide)
  have hashValidW : SpanView.validate ⟨.address hashAt, 32, 1, true⟩ mW = .ok () :=
    SpanView.validate_of_access formedW (by simpa using hashAccW) (by decide) (by decide)
  have readOnlyW : modelStep (some (.memory .spanReadOnly)) verifyBody 49
      (verifyPrefixFrame memory publicKey message signature p digestAt hashAt indicesAt home4 home7 home8 home9 home10)
      [.bufferSpan ⟨.address digestAt, 132, 1, true⟩] mW =
      .ok (.next 50 [.bufferSpan ⟨.address digestAt, 132, 1, false⟩]
        (verifyPrefixFrame memory publicKey message signature p digestAt hashAt indicesAt home4 home7 home8 home9 home10)
        mW) := by
    rw [modelStep_memory]
    simp [unspecifiedOperands, viewOperandCount, viewOperands, spanView, CIL.MemoryOp.argumentCount,
      Value.hasUnspecified, staticInstruction, memoryInstruction, otherMemoryInstruction, digestValidW, checkedAt,
      Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure, SpanView.asReadOnly]
  simp only [verifyPrefixFrame] at readOnlyW
  cil_loop_advance [readOnlyW, hashValidW, digestValidW]
  refine CIL.Safety.loop_terminates_call keccakHolds
    (⟨⟨.address digestAt, 132, 1, false⟩, ⟨.address hashAt, 32, 1, true⟩, digestAt, hashAt,
      digestInputBytes (sig.take 18) (pk.take 18) (pk.drop 18) mBytes⟩ : Nethermind.PQ.Hashing.Keccak256Call)
    (by cil_lookup [verifyPrefixFrame]) verifyKeccakSite.call
    (by cil_checked_step_normalized [CIL.truth, digestROValid, hashValidW]) (by rfl) ?_ ?_
  · exact ⟨formedW, digestROValid, rfl, rfl, rfl, inputLength.symm, by rw [inputLength]; exact inputRead, hashValidW,
      rfl, rfl, rfl, Nat.le_refl _, hashAccW⟩
  intro mK outK callK
  obtain ⟨_, invokedK⟩ := callK.invoked
  have confinedK := callK.framed
  have hashedK := callK.post
  clear callK
  dsimp only [Nethermind.PQ.Hashing.keccak256Contract] at hashedK confinedK ⊢
  rw [keccak256Bytes_eq] at hashedK
  have formedK := invoke_preserves_wellFormed _ _ _ _ _ _ _ formedW invokedK
  have hashYoung : memory.nextIdentity ≤ hashAt.allocation := Nat.le_of_lt (Nat.lt_of_le_of_lt digestNew hashAfter)
  have frameK := frameW.after_owned confinedK formedK (fresh := [(hashAt, 32)])
    (fun entry member => ⟨entry, List.mem_append_left _ member, by simp [Within]⟩)
    (fun entry member => by simp only [List.mem_singleton] at member; subst member; exact hashYoung)
    (fun index kind home slot entry member => by
      simp only [List.mem_singleton] at member; subst member
      exact homeApart hashAt (by rw [digestYoung]; exact Nat.le_of_lt hashAfter) index kind home slot)
  generalize hashDef : keccakBytes (digestInputBytes (sig.take 18) (pk.take 18) (pk.drop 18) mBytes) = hash at hashedK
  have hashLength : hash.length = 32 := hashDef ▸ keccak_length _
  have indicesAccK : access mK indicesAt 64 1 true = .ok () :=
    (confinedK.access_write indicesAt (formedW.access_bound indicesAccW) 64 1).trans indicesAccW
  have indicesValidK : SpanView.validate ⟨.address indicesAt, 16, 4, true⟩ mK = .ok () :=
    SpanView.validate_of_access formedK (by simpa using indicesAccK) (by decide) (by decide)
  have hashValidK : SpanView.validate ⟨.address hashAt, 32, 1, true⟩ mK = .ok () :=
    SpanView.validate_of_access formedK (by simpa using read_access hashedK) (by decide) (by decide)
  have hashROValidK : SpanView.validate ⟨.address hashAt, 32, 1, false⟩ mK = .ok () :=
    SpanView.validate_of_access formedK (by simpa using read_access hashedK) (by decide) (by decide)
  have readOnlyK : modelStep (some (.memory .spanReadOnly)) verifyBody 53
      (verifyPrefixFrame memory publicKey message signature p digestAt hashAt indicesAt home4 home7 home8 home9 home10)
      [.bufferSpan ⟨.address hashAt, 32, 1, true⟩] mK =
      .ok (.next 54 [.bufferSpan ⟨.address hashAt, 32, 1, false⟩]
        (verifyPrefixFrame memory publicKey message signature p digestAt hashAt indicesAt home4 home7 home8 home9 home10)
        mK) := by
    rw [modelStep_memory]
    simp [unspecifiedOperands, viewOperandCount, viewOperands, spanView, CIL.MemoryOp.argumentCount,
      Value.hasUnspecified, staticInstruction, memoryInstruction, otherMemoryInstruction, hashValidK, checkedAt,
      Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure, SpanView.asReadOnly]
  simp only [verifyPrefixFrame] at readOnlyK
  cil_loop_advance [hashValidK, hashROValidK, indicesValidK, readOnlyK]
  refine CIL.Safety.loop_terminates_call splitHolds
    ((⟨.address hashAt, 32, 1, false⟩, ⟨.address indicesAt, 16, 4, true⟩, indicesAt, hash) :
      SpanView × SpanView × Reference × List (BitVec 8))
    (by cil_lookup [verifyPrefixFrame]) verifySplitSite.call
    (by cil_checked_step_normalized [CIL.truth, hashROValidK, indicesValidK]) (by rfl) ?_ ?_
  · refine ⟨formedK, hashROValidK, rfl, ⟨rfl, by simp [hashLength], ?_⟩, by omega, indicesValidK, rfl, rfl, rfl,
      Nat.le_refl _, fun i bound => ?_, fun _ eq => ?_⟩
    · exact Contents.of_read formedK (by decide) (alignment := 1) (by simpa [elementBytes_one, hashLength] using hashedK)
    · simpa [Reference.element] using access_slice formedK indicesAccK (4 * (0 + i)) 4 (by decide) (by omega)
    · cases eq
      exact Or.inl (Nat.ne_of_lt indicesAfter)
  intro mS indexS callS
  obtain ⟨_, invokedS⟩ := callS.invoked
  have confinedS := callS.framed
  have splitS := callS.post
  clear callS
  dsimp only [splitDigestContract] at splitS confinedS ⊢
  obtain ⟨indicesContents, indexEq⟩ := splitS
  subst indexEq
  have formedS := invoke_preserves_wellFormed _ _ _ _ _ _ _ formedK invokedS
  have indicesYoung : memory.nextIdentity ≤ indicesAt.allocation := Nat.le_trans hashYoung (Nat.le_of_lt indicesAfter)
  have frameS := frameK.after_owned confinedS formedS (fresh := [(indicesAt, 4 * 16)])
    (fun entry member => ⟨entry, List.mem_append_left _ member, by simp [Within]⟩)
    (fun entry member => by simp only [List.mem_singleton] at member; subst member; exact indicesYoung)
    (fun index kind home slot entry member => by
      simp only [List.mem_singleton] at member; subst member
      exact homeApart indicesAt (by rw [digestYoung]; exact Nat.le_of_lt (Nat.lt_trans hashAfter indicesAfter))
        index kind home slot)
  obtain ⟨mI, storing4, frameI, belowI⟩ := frameS.store 4 (.i32 (leafIndex hash)) rfl
  have limitS : mS.stackLimit = memory.stackLimit := by
    rw [invoke_preserves_stackLimit _ _ _ _ _ _ _ invokedS, invoke_preserves_stackLimit _ _ _ _ _ _ _ invokedK, limitW]
  have limitI : mI.stackLimit = memory.stackLimit := (storeLocal_stackLimit storing4).trans limitS
  obtain ⟨bufferAt, m4, allocated4, formed4, fresh4, offset4, below4, live4, bufferRoom⟩ :=
    allocate_stack (frame := verifyPrefixFrame memory publicKey message signature p digestAt hashAt indicesAt home4 home7
        home8 home9 home10)
      (size := 688) frameI.wellFormed (by decide) (by decide)
      (by simp only [verifyPrefixFrame, limitI]; omega) (by rw [limitI]; exact stackMax)
  have bufferValid : SpanView.validate ⟨.address bufferAt, 688, 1, true⟩ m4 = .ok () :=
    SpanView.validate_of_access formed4 (by simpa using bufferRoom) (by decide) (by decide)
  have bufferStore := storeLocal_span m4 (some ⟨.null, 0, 1, true⟩) ⟨.address bufferAt, 688, 1, true⟩ 1 true
    bufferValid rfl rfl
  obtain ⟨nodeAt, m5, allocated5, formed5, fresh5, offset5, below5, live5, nodeRoom⟩ :=
    allocate_stack (frame := { verifyPrefixFrame memory publicKey message signature p digestAt hashAt indicesAt home4
        home7 home8 home9 home10 with
        locals := (verifyPrefixFrame memory publicKey message signature p digestAt hashAt indicesAt home4 home7 home8 home9
          home10).locals.set 5 (.span 1 true (some ⟨.address bufferAt, 688, 1, true⟩)),
        owned := bufferAt.allocation :: (verifyPrefixFrame memory publicKey message signature p digestAt hashAt indicesAt
          home4 home7 home8 home9 home10).owned,
        stackBytes := (verifyPrefixFrame memory publicKey message signature p digestAt hashAt indicesAt home4 home7 home8
          home9 home10).stackBytes + stackReservation 688 })
      (size := 18) formed4 (by decide) (by decide)
      (by simp only [verifyPrefixFrame, allocateStack_stackLimit allocated4, limitI]; omega)
      (by rw [allocateStack_stackLimit allocated4, limitI]; exact stackMax)
  simp only [verifyPrefixFrame, List.set] at allocated4 allocated5
  have nodeValid : SpanView.validate ⟨.address nodeAt, 18, 1, true⟩ m5 = .ok () :=
    SpanView.validate_of_access formed5 (by simpa using nodeRoom) (by decide) (by decide)
  have nodeStore := storeLocal_span m5 (some ⟨.null, 0, 1, true⟩) ⟨.address nodeAt, 18, 1, true⟩ 1 true
    nodeValid rfl rfl
  have frame4 := frameI.after_confined (called := [])
    (Confined.ofMemoryBelow below4 (Nat.le_refl _) (by rw [← fresh4]; exact Nat.le_of_lt live4)) formed4 (by simp)
    (by simp)
  have frame5 := frame4.after_confined (called := [])
    (Confined.ofMemoryBelow below5 (Nat.le_refl _) (by rw [← fresh5]; exact Nat.le_of_lt live5)) formed5 (by simp)
    (by simp)
  have indicesAccS : access mS indicesAt 64 1 true = .ok () :=
    (confinedS.access_write indicesAt (formedK.access_bound indicesAccK) 64 1).trans indicesAccK
  have indicesAccI := storeLocal_bytes_access storing4 indicesAccS
  have bufferAfter : indicesAt.allocation < bufferAt.allocation := by
    rw [fresh4]; exact frameI.wellFormed.access_bound indicesAccI
  have nodeAfter : bufferAt.allocation < nodeAt.allocation := by rw [fresh5]; exact live4
  have bufferYoung : memory.nextIdentity ≤ bufferAt.allocation := Nat.le_trans indicesYoung (Nat.le_of_lt bufferAfter)
  have nodeYoung : memory.nextIdentity ≤ nodeAt.allocation := Nat.le_trans bufferYoung (Nat.le_of_lt nodeAfter)
  have bufferAcc5 : access m5 bufferAt 688 1 true = .ok () := by rw [below5.access bufferAt live4]; exact bufferRoom
  have bufferValid5 : SpanView.validate ⟨.address bufferAt, 688, 1, true⟩ m5 = .ok () :=
    SpanView.validate_of_access formed5 (by simpa using bufferAcc5) (by decide) (by decide)
  -- `p.CopyTo(buffer)`
  have pRead5 : read m5 publicKeyAt 18 1 = .ok (pk.take 18) := by
    have r0 := read_slice_bytes formed pRead 0 18 (by decide) (by omega)
    simpa using frame5.confined.read_apart formed r0 (fun _ member => by simp at member)
  obtain ⟨mC, wC⟩ := write_succeeds (show access m5 bufferAt (pk.take 18).length 1 true = .ok () by
    rw [show (pk.take 18).length = 18 by simp; omega]
    exact access_slice_zero formed5 bufferAcc5 18 (by decide) (by decide))
  have pValid5 := frame5.caller_valid formed pValidM
  have copyP := copy_step (body := verifyBody) (pc := 71)
    (frame := verifyFrame memory publicKey message signature p digestAt hashAt indicesAt bufferAt nodeAt home4 home7 home8
      home9 home10 ⟨.null, 0, 1, false⟩)
    (slot := 0) rfl pValid5 (by rw [pW, pWidth]) (by rw [pWr, pReadOnly]) pAt pLen (by decide) bufferValid5 rfl rfl rfl
    (by decide) pRead5 wC
  have homeNe : ∀ (fresh : Reference), entered.nextIdentity ≤ fresh.allocation →
      ∀ home ∈ [home4, home7, home8, home9, home10], fresh.allocation ≠ home.allocation := by
    intro fresh young home member
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    all_goals exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (homeBounds _ (by simp)).2 young)
  have indicesE : entered.nextIdentity ≤ indicesAt.allocation := by
    rw [digestYoung]; exact Nat.le_of_lt (Nat.lt_trans hashAfter indicesAfter)
  have bufferE : entered.nextIdentity ≤ bufferAt.allocation := Nat.le_trans indicesE (Nat.le_of_lt bufferAfter)
  have nodeE : entered.nextIdentity ≤ nodeAt.allocation := Nat.le_trans bufferE (Nat.le_of_lt nodeAfter)
  have frameC := frame5.write_owned wC (owner := bufferAt) (size := 688)
    ⟨rfl, Nat.le_refl _, by dsimp only; simp; omega⟩ bufferYoung
    (fun index kind home slot => (homeApart bufferAt bufferE index kind home slot))
  have prefixC : read mC bufferAt 18 1 = .ok (pk.take 18) := by
    have r := write_readback _ _ _ _ _ wC
    rwa [show (pk.take 18).length = 18 by simp; omega] at r
  have indicesOldI : indicesAt.allocation < mI.nextIdentity := frameI.wellFormed.access_bound indicesAccI
  have indicesC : Contents mC indicesAt 4 (forsIndices hash 16) := fun index x found => by
    have r1 := storeLocal_bytes_read (r := indicesAt.element 4 index) storing4
      (by simpa [Reference.element] using homeNe indicesAt indicesE home4 (by simp)) (indicesContents index x found)
    have r2 : read m4 (indicesAt.element 4 index) 4 1 = .ok _ := by
      rw [below4.read _ (by simpa [Reference.element] using indicesOldI)]; exact r1
    have r3 : read m5 (indicesAt.element 4 index) 4 1 = .ok _ := by
      rw [below5.read _ (by simpa [Reference.element] using
        Nat.lt_of_lt_of_le indicesOldI (by rw [← fresh4]; exact Nat.le_of_lt live4))]
      exact r2
    exact write_preserves_disjoint_read wC r3 (Or.inl (by simpa [Reference.element] using Nat.ne_of_lt bufferAfter))
  have nodeAccC : access mC nodeAt 18 1 true = .ok () := write_preserves_access wC nodeRoom
  have bufferAccC : access mC bufferAt 688 1 true = .ok () := write_preserves_access wC bufferAcc5
  have indicesAccC : access mC indicesAt 64 1 true = .ok () := by
    have a4 : access m4 indicesAt 64 1 true = .ok () := by rw [below4.access indicesAt indicesOldI]; exact indicesAccI
    have a5 : access m5 indicesAt 64 1 true = .ok () := by
      rw [below5.access indicesAt (Nat.lt_of_lt_of_le indicesOldI (by rw [← fresh4]; exact Nat.le_of_lt live4))]
      exact a4
    exact write_preserves_access wC a5
  have limitC : mC.stackLimit = memory.stackLimit := by
    rw [write_stackLimit wC, allocateStack_stackLimit allocated5, allocateStack_stackLimit allocated4, limitI]
  -- `PositionTree(index, 0)` and `PositionLeaf(index, 0)`
  have load4C := frameC.load 4
  cil_loop_advance [storing4, allocated4, bufferValid, bufferStore, allocated5, nodeValid, nodeStore, copyP, load4C]
  refine CIL.Safety.loop_terminates_call treeHolds ((leafIndex hash, (0 : W32)) : W32 × W32)
    (by cil_lookup [verifyFrame]) verifyTreeSite.call (by cil_checked_step_normalized [CIL.truth]) (by rfl) ?_ ?_
  · exact frameC.wellFormed
  intro mT outT callT
  obtain ⟨_, invokedT⟩ := callT.invoked
  have confinedT := callT.framed
  have treeEq := callT.post
  clear callT
  dsimp only [positionTreeContract] at treeEq confinedT ⊢
  subst treeEq
  have formedT := invoke_preserves_wellFormed _ _ _ _ _ _ _ frameC.wellFormed invokedT
  have frameT := frameC.after_confined confinedT formedT (by simp) (by simp)
  obtain ⟨mT7, storing7, frameT7, belowT7⟩ := frameT.store 7 (.i64 (positionTree (leafIndex hash) 0)) rfl
  have load4T := frameT7.load 4
  cil_loop_advance [storing7, load4T]
  refine CIL.Safety.loop_terminates_call leafHolds ((leafIndex hash, (0 : W32)) : W32 × W32)
    (by cil_lookup [verifyFrame]) verifyLeafSite.call (by cil_checked_step_normalized [CIL.truth]) (by rfl) ?_ ?_
  · exact frameT7.wellFormed
  intro mL outL callL
  obtain ⟨_, invokedL⟩ := callL.invoked
  have confinedL := callL.framed
  have leafEq := callL.post
  clear callL
  dsimp only [positionLeafContract] at leafEq confinedL ⊢
  subst leafEq
  have formedL := invoke_preserves_wellFormed _ _ _ _ _ _ _ frameT7.wellFormed invokedL
  have frameL := frameT7.after_confined confinedL formedL (by simp) (by simp)
  obtain ⟨mL8, storing8, frameL8, belowL8⟩ := frameL.store 8 (.i32 (positionLeaf (leafIndex hash) 0)) rfl
  -- carry the owned buffers across both calls and stores
  have carryRead : ∀ {r : Reference} {n : Nat} {bytes : List (BitVec 8)}, entered.nextIdentity ≤ r.allocation →
      r.allocation < mC.nextIdentity → read mC r n 1 = .ok bytes → read mL8 r n 1 = .ok bytes := by
    intro r n bytes young old r0
    have r1 := confinedT.read_apart frameC.wellFormed r0 (fun _ member => by simp at member)
    have r2 := storeLocal_bytes_read storing7 (homeNe r young home7 (by simp)) r1
    have r3 := confinedL.read_apart frameT7.wellFormed r2 (fun _ member => by simp at member)
    exact storeLocal_bytes_read storing8 (homeNe r young home8 (by simp)) r3
  have carryAccess : ∀ {r : Reference} {n : Nat}, r.allocation < mC.nextIdentity →
      access mC r n 1 true = .ok () → access mL8 r n 1 true = .ok () := by
    intro r n old a0
    have a1 := (confinedT.access_write r old n 1).trans a0
    have a2 := storeLocal_bytes_access storing7 a1
    have a3 := (confinedL.access_write r (by
      have := frameT7.wellFormed.access_bound a2; exact this) n 1).trans a2
    exact storeLocal_bytes_access storing8 a3
  have bufferOldC := frameC.wellFormed.access_bound bufferAccC
  have nodeOldC := frameC.wellFormed.access_bound nodeAccC
  have indicesOldC := frameC.wellFormed.access_bound indicesAccC
  have bufferAccL := carryAccess bufferOldC bufferAccC
  have nodeAccL := carryAccess nodeOldC nodeAccC
  have prefixL := carryRead bufferE bufferOldC prefixC
  have indicesL : Contents mL8 indicesAt 4 (forsIndices hash 16) := fun index x found =>
    carryRead (r := indicesAt.element 4 index) (by simpa [Reference.element] using indicesE)
      (by simpa [Reference.element] using indicesOldC) (indicesC index x found)
  have indicesAccL := carryAccess indicesOldC indicesAccC
  have limitL : mL8.stackLimit = memory.stackLimit := by
    rw [storeLocal_stackLimit storing8, invoke_preserves_stackLimit _ _ _ _ _ _ _ invokedL,
      storeLocal_stackLimit storing7, invoke_preserves_stackLimit _ _ _ _ _ _ _ invokedT, limitC]
  have bufferValidL : SpanView.validate ⟨.address bufferAt, 688, 1, true⟩ mL8 = .ok () :=
    SpanView.validate_of_access frameL8.wellFormed (by simpa using bufferAccL) (by decide) (by decide)
  have nodeValidL : SpanView.validate ⟨.address nodeAt, 18, 1, true⟩ mL8 = .ok () :=
    SpanView.validate_of_access frameL8.wellFormed (by simpa using nodeAccL) (by decide) (by decide)
  have indicesValidL : SpanView.validate ⟨.address indicesAt, 16, 4, true⟩ mL8 = .ok () :=
    SpanView.validate_of_access frameL8.wellFormed (by simpa using indicesAccL) (by decide) (by decide)
  have indicesROValidL : SpanView.validate ⟨.address indicesAt, 16, 4, false⟩ mL8 = .ok () :=
    SpanView.validate_of_access frameL8.wellFormed (by simpa using indicesAccL) (by decide) (by decide)
  obtain ⟨opening, openingCut, openingLen, openingW, openingWr⟩ :=
    SpanView.slice_succeeds signature memory 18 3168 sValid (by omega)
  have openingAt : opening.reference = .address { signatureAt with offset := signatureAt.offset + 18 } := by
    rw [SpanView.slice_reference _ _ _ _ _ signatureAt sAddress openingCut]; simp [sWidth]
  have openingValidL := frameL8.caller_valid formed (SpanView.slice_valid _ _ _ _ _ openingCut)
  have openingRead : read mL8 { signatureAt with offset := signatureAt.offset + 18 } 3168 1 =
      .ok ((sig.drop 18).take 3168) := by
    have r0 := read_slice_bytes formed sRead 18 3168 (by decide) (by omega)
    exact frameL8.confined.read_apart formed r0 (fun _ member => by simp at member)
  have readOnlyI : modelStep (some (.memory .spanReadOnly)) verifyBody 84
      (verifyFrame memory publicKey message signature p digestAt hashAt indicesAt bufferAt nodeAt home4 home7 home8
        home9 home10 ⟨.null, 0, 1, false⟩)
      [.bufferSpan ⟨.address indicesAt, 16, 4, true⟩] mL8 =
      .ok (.next 85 [.bufferSpan ⟨.address indicesAt, 16, 4, false⟩]
        (verifyFrame memory publicKey message signature p digestAt hashAt indicesAt bufferAt nodeAt home4 home7 home8
          home9 home10 ⟨.null, 0, 1, false⟩) mL8) := by
    rw [modelStep_memory]
    simp [unspecifiedOperands, viewOperandCount, viewOperands, spanView, CIL.MemoryOp.argumentCount,
      Value.hasUnspecified, staticInstruction, memoryInstruction, otherMemoryInstruction, indicesValidL, checkedAt,
      Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure, SpanView.asReadOnly]
  simp only [verifyFrame] at readOnlyI
  cil_loop_advance [storing8, readOnlyI, frameL8.caller_slice formed openingCut, frameL8.caller_valid formed sValid,
    sWidth, sReadOnly, bufferValidL, nodeValidL, indicesROValidL, frameL8.load 7, frameL8.load 8]
  have bufferRoomL : access mL8 (bufferAt.element 1 18) 310 1 true = .ok () := by
    simpa [Reference.element] using access_slice frameL8.wellFormed bufferAccL 18 310 (by decide) (by decide)
  refine CIL.Safety.loop_terminates_call forsHolds
    (⟨⟨.address bufferAt, 688, 1, true⟩, bufferAt, positionTree (leafIndex hash) 0, positionLeaf (leafIndex hash) 0,
      ⟨.address indicesAt, 16, 4, false⟩, opening, { signatureAt with offset := signatureAt.offset + 18 },
      ⟨.address nodeAt, 18, 1, true⟩, nodeAt, pk.take 18, forsIndices hash 16, (sig.drop 18).take 3168⟩ : ForsCall)
    (by cil_lookup [verifyFrame]) verifyForsSite.call
    (by cil_checked_step_normalized [CIL.truth, bufferValidL, indicesROValidL, openingValidL, nodeValidL, openingW,
      openingWr, sWidth, sReadOnly])
    (by rfl) ?_ ?_
  · refine ⟨frameL8.wellFormed, bufferValidL, rfl, rfl, rfl, by decide, prefixL, bufferRoomL, indicesROValidL, rfl,
      ⟨rfl, by simp [forsIndices], indicesL⟩, by simp [forsIndices], openingValidL, by rw [openingW, sWidth],
      by rw [openingWr, sReadOnly], openingAt, by omega, openingRead, nodeValidL, rfl, rfl, rfl, rfl, nodeAccL,
      Or.inl (Nat.ne_of_gt nodeAfter), Or.inl (Nat.ne_of_lt (Nat.lt_of_lt_of_le sOld bufferYoung)),
      Or.inl (Nat.ne_of_lt (Nat.lt_of_lt_of_le sOld nodeYoung)), ?_, by rw [limitL]; exact forsStack,
      by rw [limitL]; exact stackMax⟩
    intro entry member base same
    cases same
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
    rcases member with rfl | rfl
    · exact Or.inl (by simpa [Reference.element] using Nat.ne_of_lt bufferAfter)
    · exact Or.inl (Nat.ne_of_lt (Nat.lt_trans bufferAfter nodeAfter))
  intro mF outF callF
  obtain ⟨_, invokedF⟩ := callF.invoked
  have confinedF := callF.framed
  have forsF := callF.post
  clear callF
  dsimp only [forsContract] at forsF confinedF ⊢
  have formedF := invoke_preserves_wellFormed _ _ _ _ _ _ _ frameL8.wellFormed invokedF
  have frameF := frameL8.after_owned confinedF formedF (fresh := [(bufferAt, 688), (nodeAt, 18)])
    (fun entry member => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
      rcases member with rfl | rfl
      · exact ⟨(bufferAt, 688), by simp, by simp [Within, Reference.element]; omega⟩
      · exact ⟨(nodeAt, 18), by simp, by simp [Within]⟩)
    (fun entry member => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
      rcases member with rfl | rfl
      · exact bufferYoung
      · exact nodeYoung)
    (fun index kind home slot entry member => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
      rcases member with rfl | rfl
      · simpa [Reference.element] using homeApart bufferAt bufferE index kind home slot
      · exact homeApart nodeAt nodeE index kind home slot)
  sorry

#print axioms verify_runs
#print axioms wots_holds
#print axioms fors_holds
#print axioms splitDigest_holds
#print axioms writeDigestInput_holds
#print axioms positionTree_holds
#print axioms positionLeaf_holds
#print axioms height_holds
#print axioms layerOffset_holds

end LeanSphincsProof.Verify
