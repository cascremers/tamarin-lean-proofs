import Distribution.examples.idbased.proofs.BP_IBS_2_Full.Theory
import Distribution.examples.idbased.Shared.IdBasedProofCommands
import TamarinDyLean.ProtocolProofs.ExposureAlgebra
import TamarinDyLean.ProtocolProofs.QuotientApplication
import TamarinDyLean.ProtocolProofs.ExecutionInvariant
import TamarinDyLean.ProtocolProofs.ActionArguments

namespace BP_IBS_2.Signature
abbrev pairingArgs {α : Type} (p q : α) := [q,p]
end BP_IBS_2.Signature

run_cmd IdBasedProofCommands.inTheory "BP_IBS_2" "IdBasedIBS4Signature.lean" IBSProofInputs.ibs4Signature

namespace BP_IBS_2.Signature
abbrev smI (s _ : M) := pair (lit "Initiator") s
abbrev smR (a b _ : M) := pair (lit "Responder") (pair a b)
end BP_IBS_2.Signature

run_cmd IdBasedProofCommands.inTheory "BP_IBS_2" "IdBasedIBS4Invariant.lean" IBSProofInputs.ibs4Invariant
run_cmd IdBasedProofCommands.inTheory "BP_IBS_2" "IdBasedIBS4Preservation.lean" IBSProofInputs.ibs4Preservation
run_cmd IdBasedProofCommands.inTheory "BP_IBS_2" "IdBasedIBS4Protocol.lean" IBSProofInputs.ibs4Protocol
run_cmd IdBasedProofCommands.inTheory "BP_IBS_2" "IdBasedIBS4Origin.lean" IBSProofInputs.ibs4Origin
run_cmd IdBasedProofCommands.inTheory "BP_IBS_2" "IdBasedIBS4Actions.lean" IBSProofInputs.ibs4Actions
