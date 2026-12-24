import Distribution.examples.idbased.proofs.BP_IBS_4_Full.Theory
import Distribution.examples.idbased.Shared.IdBasedProofCommands
import TamarinDyLean.ProtocolProofs.ExposureAlgebra
import TamarinDyLean.ProtocolProofs.QuotientApplication

namespace BP_IBS_4.Signature
/-- The printed export commutes the two pairing operands. -/
abbrev pairingArgs {α : Type} (p q : α) := [q,p]
end BP_IBS_4.Signature

run_cmd IdBasedProofCommands.check "IdBasedIBS4Signature.lean" IBSProofInputs.ibs4Signature
