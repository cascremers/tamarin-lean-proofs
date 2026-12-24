import Distribution.examples.idbased.proofs.BP_IBS_3_Full.IdBasedPrintedIBS3SessionAgreement
import Distribution.examples.idbased.Shared.IdBasedProofCommands
import TamarinDyLean.ProtocolProofs.LinearStages
import TamarinDyLean.ProtocolProofs.TracePrefix

run_cmd IdBasedProofCommands.inTheory "BP_IBS_3" "IdBasedIBS4Exponent.lean" IBSProofInputs.ibs4Exponent
run_cmd IdBasedProofCommands.inTheory "BP_IBS_3" "IdBasedIBS4ExponentFlow.lean" IBSProofInputs.ibs4ExponentFlow
run_cmd IdBasedProofCommands.inTheory "BP_IBS_3" "IdBasedIBS4KeyIndices.lean" IBSProofInputs.ibs4KeyIndices
run_cmd IdBasedProofCommands.inTheory "BP_IBS_3" "IdBasedIBS4CommitUniqueness.lean" IBSProofInputs.ibs4CommitUniqueness
run_cmd IdBasedProofCommands.inTheory "BP_IBS_3" "IdBasedIBS4EventOrder.lean" IBSProofInputs.ibs4EventOrder
