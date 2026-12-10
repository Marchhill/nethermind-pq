import Nethermind.PQ.Ethereum.LeanSphincs.Contracts
import NethermindPQ.Hashing.Contracts

/-!
# `Th`, given `Keccak256`

`Th` hashes with `Nethermind.PQ.Hashing.Keccak.Keccak256`, whose contract its gates import from `contracts/`. That
contract states the digest with the interface's copy of Keccak-256; `keccak256Bytes_eq` proves it equal to the
specification's, so `thContract` and the methods above it are stated over `keccakBytes`. This module imports the
interface, which only a gate's workspace holds, so `leancil gates` checks it and `lake build` does not.
-/

open CIL.Safety
open CIL (W32 W64)
namespace LeanSphincsProof

private theorem absorbWith_eq {m : Type → Type} [Monad m]
    (π : Nethermind.PQ.Hashing.Keccak.KeccakState → m Nethermind.PQ.Hashing.Keccak.KeccakState) (first : UInt8) :
    ∀ count state data, Nethermind.PQ.Hashing.Keccak.absorbWith π first count state data =
      leanSphincs.Keccak.absorbWith π first count state data
  | 0, _, _ => rfl
  | count + 1, _, _ => by
    simp only [Nethermind.PQ.Hashing.Keccak.absorbWith, leanSphincs.Keccak.absorbWith]
    congr 1
    funext state
    exact absorbWith_eq π first count state _

/-- The interface's Keccak-256 is the specification's. -/
theorem keccak256_eq : Nethermind.PQ.Hashing.Keccak.keccak256 = leanSphincs.Keccak.keccak256 := by
  funext data
  simp only [Nethermind.PQ.Hashing.Keccak.keccak256, leanSphincs.Keccak.keccak256,
    Nethermind.PQ.Hashing.Keccak.keccak256With, leanSphincs.Keccak.keccak256With, absorbWith_eq]
  rfl

/-- The digest `keccak256Contract` states is `keccakBytes`. -/
theorem keccak256Bytes_eq : Nethermind.PQ.Hashing.keccak256Bytes = keccakBytes := by
  funext bytes
  simp only [Nethermind.PQ.Hashing.keccak256Bytes, keccakBytes, keccak256_eq]
  rfl

/-- `prove_th holds callee body method` proves `holds`, that `Th` meets `thContract` in every program linking the gate's
    extraction whose `Keccak256` import meets `keccak256Contract`, where `callee` and `body` are bound to `Th` and
    `method` is its `Extracted` method. -/
syntax "prove_th " ident ident ident ident : command

open Lean Elab Command in
set_option hygiene false in
elab_rules : command
  | `(prove_th $holds $callee $body $method) => do
    let methodLemma ← `(Lean.Parser.Tactic.simpLemma| $method:ident)
    elabCommand (← `(
      bind_entry thEntry (memory : Memory) (buffer output : SpanView) (payload : W32)
          (formed : memory.WellFormed) (valid : buffer.validate memory = .ok ()) (width : buffer.width = 1)
          (readOnly : buffer.writable = false) (oValid : output.validate memory = .ok ()) (oWidth : output.width = 1)
          (writable : output.writable = true) :=
        $body with [.bufferSpan buffer, .scalar (.i32 payload), .bufferSpan output]
        from memory allocating formed simplifying [valid, width, readOnly, oValid, oWidth, writable]))
    elabCommand (← `(
      theorem $holds : HoldsGiven Extracted.program Extracted.ImportsHold
          (fun linked => thContract.Holds linked $callee) := by
          rintro linked ⟨rest, rfl⟩ keccak
          have found : (Extracted.program ++ rest)[$callee]? = some $body := by
            have own := $(mkIdent (callee.getId ++ `found))
            rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp own).1]
            exact own
          rintro ⟨buffer, source, payload, bytes, output, target⟩ memory
            ⟨formed, valid, width, readOnly, address, long, fits, readBytes, oValid, oWidth, writable, oAddress, room,
              access, stack, stackMax⟩
          dsimp only [thContract, MethodContract.Returns]
          obtain ⟨entered, enter⟩ := thEntry.checked memory buffer output payload formed valid width readOnly oValid oWidth
            writable
          have setup := enter.setup
          obtain rfl : entered = memory := by
            simp [enterFrame, $methodLemma, makeLocals, makeParameterHomes, makeLocal, storeLocal,
              valid, width, readOnly, oValid, oWidth, writable, Value.hasUnspecified, checkedAt, Except.mapError,
              Bind.bind, Except.bind, Pure.pure, Except.pure, thEntry.frame] at setup
            first | exact setup.2.symm | exact setup.symm
          refine WP.enter found (by simp [checkedValue, numericValue, valid, width, readOnly, oValid, oWidth, writable,
            checkedAt, Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]) setup ?_
          obtain ⟨hash, m1, allocated, formed1, fresh, offset, below1, live1, hashRoom⟩ :=
            allocate_stack (frame := thEntry.frame entered buffer) (size := 32) formed (by decide) (by decide)
              (by simpa [thEntry.frame] using stack) stackMax
          have allocStep : step $method .localloc 2
              [.bufferSpan buffer, .scalar (.i32 payload), .bufferSpan output] (thEntry.frame entered buffer)
              [.scalar (.i64 32#64)] entered = .ok (.next 3 [.reference (.address hash)]
                ({ thEntry.frame entered buffer with owned := hash.allocation :: (thEntry.frame entered buffer).owned, stackBytes := (thEntry.frame entered buffer).stackBytes + stackReservation 32 } : Frame) m1) := by
            rw [step_localloc_eq]
            simp [unspecifiedOperands, Value.hasUnspecified, CIL.Value.hasUnspecified, localAllocation, allocated, $methodLemma, Bind.bind,
              Except.bind, Pure.pure, Except.pure]
          have hashValid : SpanView.validate ⟨.address hash, 32, 1, true⟩ m1 = .ok () :=
            SpanView.validate_of_access formed1 (by simpa using hashRoom) (by decide) (by decide)
          cil_contract_steps [found, allocStep, hashValid, thEntry.frame]
          have bufferShort : buffer.length < 2 ^ 31 := by
            have v := valid
            simp only [SpanView.validate] at v
            split at v <;> simp_all
            split at v <;> simp_all
          have sourceOld : source.allocation < entered.nextIdentity := by
            obtain ⟨reference, length, w, mode⟩ := buffer
            simp only at address
            subst address
            exact formed.form_bound (SpanView.validate_reference_valid valid (by have := fits; simp only at this; omega))
          have bufValid1 : buffer.validate m1 = .ok () := by
            obtain ⟨reference, length, w, mode⟩ := buffer
            simp only at address
            subst address
            rw [below1.spanView_validate sourceOld]; exact valid
          have inputLength : (40 + payload : W32).toNat = bytes.length := by
            rw [long, BitVec.toNat_add, Nat.mod_eq_of_lt] <;> simp <;> omega
          obtain ⟨input, cut, inputLen, inputWidth, inputMode⟩ :=
            SpanView.slice_succeeds buffer m1 0 bytes.length bufValid1 (by omega)
          rw [← inputLength] at cut
          have fitsNat : (40 + payload : W32).toNat ≤ buffer.length := by omega
          have rangeOk : (decide (0 ≤ buffer.length) && decide ((40 + payload : W32).toNat ≤ buffer.length - 0)) = true := by
            simp; omega
          cil_contract_steps [found, bufValid1, cut, width, readOnly, rangeOk]
          have inputRef := SpanView.slice_reference buffer input m1 0 _ source address cut
          have inputValid := SpanView.slice_valid buffer input m1 0 _ cut
          simp only [Nat.zero_mul, Nat.add_zero] at inputRef
          have sourceRead : read m1 source bytes.length 1 = .ok bytes := by
            rw [below1.read source sourceOld]; exact readBytes
          have keccakHolds : Nethermind.PQ.Hashing.keccak256Contract.Holds (Extracted.program ++ rest) _ := keccak
          cil_contract_step [found, hashValid]
          cil_contract_call keccakHolds
            (⟨input, ⟨.address hash, 32, 1, true⟩, source, hash, bytes⟩ : Nethermind.PQ.Hashing.Keccak256Call)
            [formed1, inputValid, inputWidth.trans width, inputMode.trans readOnly, inputRef, inputLen, sourceRead,
              hashValid, hashRoom] with m2 out2 call2
          have formed2 := call2.wellFormed formed1
          have hashed : read m2 hash 32 1 = .ok (keccakBytes bytes) := by rw [← keccak256Bytes_eq]; exact call2.post
          have hashValid2 : SpanView.validate ⟨.address hash, 32, 1, true⟩ m2 = .ok () :=
            SpanView.validate_of_access formed2 (by simpa using read_access hashed) (by decide) (by decide)
          have prefixRead := read_slice_bytes_zero formed2 hashed 18 (by decide) (by decide)
          obtain ⟨digest, cutDigest, digestLen, digestWidth, digestMode⟩ :=
            SpanView.slice_succeeds _ m2 0 18 hashValid2 (by simp)
          have digestRef := SpanView.slice_reference _ digest m2 0 18 hash rfl cutDigest
          simp only [Nat.zero_mul, Nat.add_zero] at digestRef
          have digestValid := SpanView.slice_valid _ _ _ _ _ cutDigest
          have outOld : target.allocation < entered.nextIdentity := by
            obtain ⟨reference, length, w, mode⟩ := output
            simp only at oAddress
            subst oAddress
            exact formed.form_bound (SpanView.validate_reference_valid oValid (by simp only at room; omega))
          have b0 : BufferAt 18 entered entered output target [] :=
            ⟨formed, oValid, outOld, Contents.nil, fun _ => by simpa [Reference.element] using access, Confined.refl _ _,
              by simp⟩
          have framed2 : Confined [] entered m2 :=
            (((Confined.ofMemoryBelow below1 (Nat.le_refl _) (by rw [← fresh]; exact Nat.le_of_lt live1)).trans call2.framed).forget_fresh
              (fresh := [(hash, 32)]) (footprint := []) (by simp [fresh]))
          have b2 := b0.across oAddress formed2 framed2
          obtain ⟨m3, w3, b3⟩ := b2.write ((keccakBytes bytes).take 18) (by simp [keccak_length])
            (by simp [keccak_length])
          have w3' : write m2 target ((keccakBytes bytes).take 18) 1 = .ok m3 := by
            simpa [Reference.element] using w3
          let frame3 : Frame := { thEntry.frame entered buffer with
            locals := [.span 1 true (some ⟨.address hash, 32, 1, true⟩), .span 1 true (some digest), .span 1 false (some buffer)]
            owned := [hash.allocation]
            stackBytes := stackReservation 32 }
          have copy := copy_step (body := $method) (pc := 21) (frame := frame3) (slot := 1) rfl digestValid
            digestWidth digestMode digestRef digestLen (by decide) b2.valid oWidth writable oAddress room
            (by simpa [keccak_length] using prefixRead) (by simpa [keccak_length] using w3')
          dsimp only [frame3, thEntry.frame] at copy
          simp only [Nethermind.PQ.Hashing.keccak256Contract, List.append_nil]
          cil_contract_steps [found, hashValid2, cutDigest, digestValid, copy]
          cil_contract_steps [found, digestValid, digestWidth, digestMode, b2.valid, copy]
          have owned : ∀ id ∈ [hash.allocation], entered.nextIdentity ≤ id := by simp [fresh]
          refine ⟨b3.framed.after_leaveFrame owned, (), rfl, ?_⟩
          rw [(leaveFrame_preserves_memory_below _ m3 _ owned).read target outOld]
          simpa [keccak_length] using write_readback _ _ _ _ _ w3'
))

end LeanSphincsProof
