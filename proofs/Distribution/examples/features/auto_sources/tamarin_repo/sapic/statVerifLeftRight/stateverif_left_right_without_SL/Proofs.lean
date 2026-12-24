import ProofReuse.StatVerif.Device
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
run_cmd SharedProofCommands.check "StatDeviceBase.lean" (ProofReuse.StatVerif.Device.StatDeviceBase)
run_cmd SharedProofCommands.check "StatDeviceWrites.lean" (ProofReuse.StatVerif.Device.StatDeviceWrites)
run_cmd SharedProofCommands.check "StatDeviceLocks.lean" (ProofReuse.StatVerif.Device.StatDeviceLocks)
run_cmd SharedProofCommands.check "StatDeviceAlgebra.lean" (ProofReuse.StatVerif.Device.StatDeviceAlgebra)
run_cmd SharedProofCommands.check "StatDeviceOrigins.lean" (ProofReuse.StatVerif.Device.StatDeviceOrigins)
run_cmd SharedProofCommands.check "StatDeviceRead.lean" (ProofReuse.StatVerif.Device.StatDeviceRead)
run_cmd SharedProofCommands.check "StatDeviceFlow.lean" (ProofReuse.StatVerif.Device.StatDeviceFlow)
run_cmd SharedProofCommands.check "StatDeviceKnowledge.lean" (ProofReuse.StatVerif.Device.StatDeviceKnowledge)
run_cmd SharedProofCommands.check "StatDeviceFinal.lean" (ProofReuse.StatVerif.Device.StatDeviceFinal)

namespace StatVerif_Security_Device

theorem secrecy_proof : secrecy := Device.exclusive_secret

#tamarin_check_axioms secrecy_proof

end StatVerif_Security_Device
