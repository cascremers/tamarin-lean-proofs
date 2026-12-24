import ProofReuse.NoiseIK.ResponderSecrecy
import Distribution.examples.features.noise.secrecy_2_IK_proof.Theory
import Distribution.examples.features.noise.secrecy_2_IK_proof.NoiseIKPrintedProofCommands
import TamarinDyLean.ProtocolProofs.ActionArguments
import TamarinDyLean.ProtocolProofs.AllocationConclusion
import TamarinDyLean.ProtocolProofs.DHObservation
import TamarinDyLean.ProtocolProofs.IndexedBudget
import TamarinDyLean.ProtocolProofs.NamedInvariant
import TamarinDyLean.ProtocolProofs.QuotientApplication
import TamarinDyLean.ProtocolProofs.SealedProjection

run_cmd NoiseIKPrintedProofCommands.check "NoiseIKSecurityModel.lean" (ProofReuse.NoiseIK.ResponderSecrecy.NoiseIKSecurityModel)
run_cmd NoiseIKPrintedProofCommands.check "NoiseIKKeyRegistration.lean" (ProofReuse.NoiseIK.ResponderSecrecy.NoiseIKKeyRegistration)
run_cmd NoiseIKPrintedProofCommands.check "NoiseIKNetworkKeys.lean" (ProofReuse.NoiseIK.ResponderSecrecy.NoiseIKNetworkKeys)
-- The DH interpretation also covers honest registrations in an execution suffix.
-- Includes the guarded receive key for the first handshake flight.
run_cmd NoiseIKPrintedProofCommands.check "NoiseIKHandshakeKeys.lean" (ProofReuse.NoiseIK.ResponderSecrecy.NoiseIKHandshakeKeys)
run_cmd NoiseIKPrintedProofCommands.check "NoiseIKProtectedPayload.lean" (ProofReuse.NoiseIK.ResponderSecrecy.NoiseIKProtectedPayload)
run_cmd NoiseIKPrintedProofCommands.check "NoiseIKPayloadFlow.lean" (ProofReuse.NoiseIK.ResponderSecrecy.NoiseIKPayloadFlow)
run_cmd NoiseIKPrintedProofCommands.check "NoiseIKResponderSecrecy.lean" (ProofReuse.NoiseIK.ResponderSecrecy.NoiseIKResponderSecrecy)
