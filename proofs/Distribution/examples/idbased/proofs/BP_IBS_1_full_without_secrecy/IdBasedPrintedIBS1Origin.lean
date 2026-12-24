import Distribution.examples.idbased.proofs.BP_IBS_1_full_without_secrecy.Theory
import Distribution.examples.idbased.Shared.IdBasedProofCommands
import TamarinDyLean.ProtocolProofs.ExposureAlgebra
import TamarinDyLean.ProtocolProofs.QuotientApplication
import TamarinDyLean.ProtocolProofs.ExecutionInvariant
import TamarinDyLean.ProtocolProofs.ActionArguments

namespace BP_IBS_1__BPIBS_1_ORACLE_auth_4004.Signature
abbrev pairingArgs {α : Type} (p q : α) := [q,p]
end BP_IBS_1__BPIBS_1_ORACLE_auth_4004.Signature

run_cmd IdBasedProofCommands.inTheory "BP_IBS_1__BPIBS_1_ORACLE_auth_4004" "IdBasedIBS4Signature.lean" IBSProofInputs.ibs4Signature

namespace BP_IBS_1__BPIBS_1_ORACLE_auth_4004.Signature
abbrev smI (s _ : M) := s
abbrev smR (a b _ : M) := pair a b
end BP_IBS_1__BPIBS_1_ORACLE_auth_4004.Signature

run_cmd IdBasedProofCommands.inTheory "BP_IBS_1__BPIBS_1_ORACLE_auth_4004" "IdBasedIBS4Invariant.lean" IBSProofInputs.ibs4Invariant
run_cmd IdBasedProofCommands.inTheory "BP_IBS_1__BPIBS_1_ORACLE_auth_4004" "IdBasedIBS4Preservation.lean" IBSProofInputs.ibs4Preservation
run_cmd IdBasedProofCommands.inTheory "BP_IBS_1__BPIBS_1_ORACLE_auth_4004" "IdBasedIBS4Protocol.lean" IBSProofInputs.ibs4Protocol
run_cmd IdBasedProofCommands.inTheory "BP_IBS_1__BPIBS_1_ORACLE_auth_4004" "IdBasedIBS4Origin.lean" IBSProofInputs.ibs4Origin
run_cmd IdBasedProofCommands.inTheory "BP_IBS_1__BPIBS_1_ORACLE_auth_4004" "IdBasedIBS4Actions.lean" IBSProofInputs.ibs4Actions
