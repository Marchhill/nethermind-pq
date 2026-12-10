import Audit.Axioms
import Specs.LeanSphincs.Spec
import Nethermind.PQ.Ethereum.LeanSphincs.Refinement
import Nethermind.PQ.Ethereum.LeanSphincs.Contracts

#audit_axioms Specs.LeanSphincs.Prelude Specs.LeanSphincs.Keccak Specs.LeanSphincs.Shake Specs.LeanSphincs.Spec
  Nethermind.PQ.Ethereum.LeanSphincs.Model Nethermind.PQ.Ethereum.LeanSphincs.Contracts
  Nethermind.PQ.Ethereum.LeanSphincs.Refinement
