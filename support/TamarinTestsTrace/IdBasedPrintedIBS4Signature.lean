import TamarinTestsTrace.IdBasedPrintedIBS4
import TamarinTestsTrace.IdBasedProofCommands
import TamarinDyLean.ProtocolProofs.ExposureAlgebra
import TamarinDyLean.ProtocolProofs.QuotientApplication

namespace BP_IBS_4.Signature
/-- The printed export commutes the two pairing operands. -/
abbrev pairingArgs {α : Type} (p q : α) := [q,p]
end BP_IBS_4.Signature

run_cmd IdBasedProofCommands.check "IdBasedIBS4Signature.lean" IBSProofInputs.ibs4Signature
