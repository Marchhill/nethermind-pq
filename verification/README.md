# Verification

Machine-checked proofs, with [LeanCIL](https://github.com/NethermindEth/LeanCIL), about the compiled leanSPHINCS
verifier of `Nethermind.PQ.Ethereum`, against the Lean specification of
[ethereum/lean-sphincs](https://github.com/ethereum/lean-sphincs). LeanCIL extracts a method's CIL from the Release
assembly into Lean and checks a proof against its semantics, so a proof is about the code that ships. We prove IL, not
machine code: the JIT and the .NET runtime are trusted.

## Layout

One Lake project, one LeanCIL pin and one `gates.json`.

- `Specs/LeanSphincs/` is ethereum/lean-sphincs's `formal/Scheme/` at 164608f, vendored by
  `scripts/vendor-lean-sphincs-spec.py` (see [its README](Specs/LeanSphincs/README.md)); `SpecTests/` holds its known
  answers, checked by `#guard` when the library builds.
- `Nethermind/PQ/Ethereum/LeanSphincs/` mirrors the C# namespace: `Model.lean` writes each verified method as the
  function of words it computes, `Refinement.lean` proves those functions equal to the specification's, and
  `Gates/` proves each compiled method computes its function. A gate extracts its method with the methods it calls,
  so `Contracts.lean` states each callee's contract once, with a command that proves it in every gate that needs it. Gate proofs import the extracted program, so
  `leancil gates` checks them and `lake build` does not.
- `artifacts/gates/<gate>` is LeanCIL's output.

## What is proved

| Method of `LeanSphincsN18Core` | Gate | Specification |
| --- | --- | --- |
| `Height(int)` | `Height-scalar`: returns `height` | `height_eq`: `LAYERS` of each layer |
| `LayerOffset(int)` | `LayerOffset-scalar`: returns `layerOffset` | `layerOffset_eq`: where `verify` takes each layer's part |
| `PositionTree(uint, int)` | `PositionTree-scalar`: returns `positionTree` | `position_eq`: the pair is `position` at each layer |
| `PositionLeaf(uint, int)` | `PositionLeaf-scalar`: returns `positionLeaf` | `position_eq` |
| `WriteBigEndian(Span<byte>, ulong, int)` | `WriteBigEndian-scalar`: `writeBigEndianContract`, writes `bigEndian` to the first `width ≤ 8` bytes, nothing else | `bigEndian_eq`: the bytes are `be` |
| `WriteAddress(Span<byte>, int, ulong, int, uint, uint, uint)` | `WriteAddress-scalar`: `writeAddressContract`, writes `addressBytes` to the first 22 bytes, nothing else, through four calls to `WriteBigEndian` | `addressBytes_eq`: the bytes are `adrs` |
| `Digits(ReadOnlySpan<byte>, Span<int>)` | `Digits-scalar`: writes `digitList` to the first 36 ints of a span apart from the hash, returns their sum | `digit_eq`: of a 32-byte hash, the digits `digits` takes |
| `WriteDigestInput(Span<byte>, ReadOnlySpan<byte> ×4)` | `WriteDigestInput-scalar`: writes `digestInputBytes` (`r ‖ P ‖ root ‖ 0x00 ‖ 0x28 ‖ Context ‖ message`) to the first 132 bytes of a span apart from its inputs, nothing else | `digestInputBytes_eq`: the bytes are what `digest` hashes |
| `SplitDigest(ReadOnlySpan<byte>, Span<int>)` | `SplitDigest-scalar`: writes `forsIndices` to the first 16 ints of a span apart from the hash, returns `leafIndex` | `forsIndex_eq`, `leafIndex_eq`: of a 32-byte hash, the indices `digest` takes |

Each gate takes about 10 to 60 seconds once LeanCIL's library is built. Its axioms are `propext` and `Quot.sound`,
with `Classical.choice` for the gates over spans. The refinement theorems use at most `propext`, `Classical.choice` and `Quot.sound`.

## Not yet proved

The methods that hash: `Th`, `Climb`, `ForsPublicKey`, `WotsPublicKey` and `Verify`. They call
`Nethermind.PQ.Hashing.Keccak.Keccak256` in the other assembly, which their gates will import as an assumed contract that
it computes the specification's `keccak256` (`Specs/LeanSphincs/Keccak.lean`), through LeanCIL's assumed contracts of
managed methods (NethermindEth/LeanCIL#799). `Verify` also compares the root with `MemoryExtensions.SequenceEqual`,
modelled by NethermindEth/LeanCIL#800. `Position`, which the signer calls, returns the pair of `PositionTree` and
`PositionLeaf` through out parameters and is not proved.

## Pins

- LeanCIL `d6bbbe7558e5858954e0eada72e917c3c9048f3b` (Lean 4.35.0, .NET SDK 11), the head of the branch
  `integration/nethermind-pq-leansphincs`: LeanCIL `main` with the open NethermindEth/LeanCIL#763, #764 and #799
  (contract imports and assumed contracts, for `Keccak256`) and #800 (`SequenceEqual`) merged in. The pin moves to
  `main` once those merge.
- ethereum/lean-sphincs `164608f`.

## Run

Install elan, the .NET SDK of `global.json` and the `leancil` tool built from the pinned revision.

```bash
dotnet build src/Nethermind.PQ.Ethereum/Nethermind.PQ.Ethereum.csproj -c Release -f net11.0

cd verification
lake build
leancil gates gates.json
```

A cold `leancil gates` first builds LeanCIL's certified library (several minutes). `.github/workflows/verification.yml`
runs both on every change to the verifier or the proofs.
