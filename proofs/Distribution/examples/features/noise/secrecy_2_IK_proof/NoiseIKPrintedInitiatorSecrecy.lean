import Distribution.examples.features.noise.secrecy_2_IK_proof.NoiseIKPrintedResponderSecrecy
import TamarinDyLean.ProtocolProofs.ConstructorFields

-- Both first-flight and second-flight origins use the handshake key depths.
run_cmd NoiseIKPrintedProofCommands.check "NoiseIKKeyStages.lean" (include_str "../Shared/NoiseIKKeyStages.lean")
run_cmd NoiseIKPrintedProofCommands.check "NoiseIKCiphertextOrigins.lean" (include_str "../Shared/NoiseIKCiphertextOrigins.lean")
run_cmd NoiseIKPrintedProofCommands.check "NoiseIKInitiatorSecrecy.lean" (include_str "../Shared/NoiseIKInitiatorSecrecy.lean")
