import TamarinDyLean.ProtocolProofs.GroundBindings
import Distribution.examples.features.auto_sources.tamarin_repo.sapic.statVerifLeftRight.stateverif_left_right_without_SL.ReplayModel
import TamarinDyLean.ProtocolProofs.StateProvenance
import TamarinDyLean.ProtocolProofs.LinearStages
import TamarinDyLean.ProtocolProofs.AllocationConclusion
import TamarinDyLean.ProtocolProofs.ExecutionAgreement
import TamarinDyLean.ProtocolProofs.SealedExposure
import TamarinDyLean.Replay.Kernel
import Distribution.Shared.SharedProofCommands

/- Both source variants declare the same namespace. Replay the declarations
under this theory's import so every rule and restriction is checked again. -/
run_cmd SharedProofCommands.check "StatDeviceBase.lean" (include_str "../Shared/StatDeviceBase.lean")
run_cmd SharedProofCommands.check "StatDeviceWrites.lean" (include_str "../Shared/StatDeviceWrites.lean")
run_cmd SharedProofCommands.check "StatDeviceLocks.lean" (include_str "../Shared/StatDeviceLocks.lean")
run_cmd SharedProofCommands.check "StatDeviceAlgebra.lean" (include_str "../Shared/StatDeviceAlgebra.lean")
run_cmd SharedProofCommands.check "StatDeviceOrigins.lean" (include_str "../Shared/StatDeviceOrigins.lean")
run_cmd SharedProofCommands.check "StatDeviceRead.lean" (include_str "../Shared/StatDeviceRead.lean")
run_cmd SharedProofCommands.check "StatDeviceFlow.lean" (include_str "../Shared/StatDeviceFlow.lean")
run_cmd SharedProofCommands.check "StatDeviceKnowledge.lean" (include_str "../Shared/StatDeviceKnowledge.lean")
run_cmd SharedProofCommands.check "StatDeviceFinal.lean" (include_str "../Shared/StatDeviceFinal.lean")

namespace StatVerif_Security_Device

theorem secrecy_proof : secrecy := Device.exclusive_secret

#tamarin_check_axioms secrecy_proof

end StatVerif_Security_Device
