import Distribution.examples.features.noise.secrecy_2_IK_proof.NoiseIKPrintedInitiatorSecrecy
import TamarinDyLean.ProtocolProofs.TracePrefix
import TamarinDyLean.ProtocolProofs.TupleTags

run_cmd NoiseIKPrintedProofCommands.check "NoiseIKTranscriptKeys.lean" (include_str "../Shared/NoiseIKTranscriptKeys.lean")
run_cmd NoiseIKPrintedProofCommands.check "NoiseIKRevealPrefix.lean" (include_str "../Shared/NoiseIKRevealPrefix.lean")
run_cmd NoiseIKPrintedProofCommands.check "NoiseIKInitiatorForwardSecrecy.lean" (include_str "../Shared/NoiseIKInitiatorForwardSecrecy.lean")
