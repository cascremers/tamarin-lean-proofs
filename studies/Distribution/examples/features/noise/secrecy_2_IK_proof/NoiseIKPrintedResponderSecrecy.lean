import Distribution.examples.features.noise.secrecy_2_IK_proof.Theory
import Distribution.examples.features.noise.secrecy_2_IK_proof.NoiseIKPrintedProofCommands
import TamarinDyLean.ProtocolProofs.ActionArguments
import TamarinDyLean.ProtocolProofs.AllocationConclusion
import TamarinDyLean.ProtocolProofs.DHObservation
import TamarinDyLean.ProtocolProofs.IndexedBudget
import TamarinDyLean.ProtocolProofs.NamedInvariant
import TamarinDyLean.ProtocolProofs.QuotientApplication
import TamarinDyLean.ProtocolProofs.SealedProjection

run_cmd NoiseIKPrintedProofCommands.check "NoiseIKSecurityModel.lean" (include_str "../Shared/NoiseIKSecurityModel.lean")
run_cmd NoiseIKPrintedProofCommands.check "NoiseIKKeyRegistration.lean" (include_str "../Shared/NoiseIKKeyRegistration.lean")
run_cmd NoiseIKPrintedProofCommands.check "NoiseIKNetworkKeys.lean" (include_str "../Shared/NoiseIKNetworkKeys.lean")
-- The DH interpretation also covers honest registrations in an execution suffix.
-- Includes the guarded receive key for the first handshake flight.
run_cmd NoiseIKPrintedProofCommands.check "NoiseIKHandshakeKeys.lean" (include_str "../Shared/NoiseIKHandshakeKeys.lean")
run_cmd NoiseIKPrintedProofCommands.check "NoiseIKProtectedPayload.lean" (include_str "../Shared/NoiseIKProtectedPayload.lean")
run_cmd NoiseIKPrintedProofCommands.check "NoiseIKPayloadFlow.lean" (include_str "../Shared/NoiseIKPayloadFlow.lean")
run_cmd NoiseIKPrintedProofCommands.check "NoiseIKResponderSecrecy.lean" (include_str "../Shared/NoiseIKResponderSecrecy.lean")
