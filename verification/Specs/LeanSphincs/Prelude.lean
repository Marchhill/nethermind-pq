/-!
# What the vendored leanSPHINCS specification takes from Mathlib and its model

`Keccak.lean`, `Shake.lean` and `Spec.lean` are ethereum/lean-sphincs's `formal/Scheme/` at 164608f, which builds
on Mathlib and VCVio (Lean 4.36). This project builds on LeanCIL's Lean 4.35 without either, so this module supplies
the three things the vendored files use from them, each defined as upstream defines it:

* `ℕ`, Mathlib's notation for `Nat` (`Mathlib/Data/Nat/Notation.lean`);
* `List.toChunks`, Mathlib's (`Mathlib/Data/List/Defs.lean`, Apache-2.0);
* `leanSphincs.Model.KeccakState`, the state of the permutation (`formal/Model/RandomPermutationModel.lean`).
-/

notation "ℕ" => Nat

namespace List

/-- Auxiliary of `toChunks`: `toChunksAux n xs i` is the first chunk of `xs` of length `i` and the chunks of length
`n + 1` after it. -/
def toChunksAux {α : Type _} (n : Nat) : List α → Nat → List α × List (List α)
  | [], _ => ([], [])
  | x :: xs, 0 =>
    let (l, L) := toChunksAux n xs n
    ([], (x :: l) :: L)
  | x :: xs, i + 1 =>
    let (l, L) := toChunksAux n xs i
    (x :: l, L)

/-- `xs.toChunks n` splits `xs` into chunks of length `n`, the last one shorter if need be; `toChunks 0` gives the
whole list as one chunk. -/
def toChunks {α : Type _} : Nat → List α → List (List α)
  | _, [] => []
  | 0, xs => [xs]
  | n + 1, x :: xs =>
    let (l, L) := toChunksAux n xs n
    (x :: l) :: L

end List

namespace leanSphincs.Model

/-- The Keccak-f[1600] state: 25 lanes of 64 bits, lane `x + 5y` at index `x + 5y`. -/
abbrev KeccakState := Vector UInt64 25

end leanSphincs.Model
