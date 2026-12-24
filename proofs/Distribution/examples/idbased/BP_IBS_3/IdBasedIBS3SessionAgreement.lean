import Distribution.examples.idbased.BP_IBS_3.IdBasedIBS3InitiatorAgreement
import Distribution.examples.idbased.Shared.IdBasedProofCommands

run_cmd IdBasedProofCommands.inTheory "BP_IBS_3" "IdBasedIBS4Pairing.lean" IBSProofInputs.ibs4Pairing
run_cmd IdBasedProofCommands.inTheory "BP_IBS_3" "IdBasedIBS4Sessions.lean" IBSProofInputs.ibs4Sessions
run_cmd IdBasedProofCommands.inTheory "BP_IBS_3" "IdBasedIBS4SessionAgreement.lean" IBSProofInputs.ibs4SessionAgreement
