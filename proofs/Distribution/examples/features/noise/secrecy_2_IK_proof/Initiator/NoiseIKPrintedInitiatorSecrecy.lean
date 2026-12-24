import ProofReuse.NoiseIK.InitiatorSecrecy
import Distribution.examples.features.noise.secrecy_2_IK_proof.Responder.NoiseIKPrintedResponderSecrecy
import TamarinDyLean.ProtocolProofs.ConstructorFields

-- Both first-flight and second-flight origins use the handshake key depths.
run_cmd NoiseIKPrintedProofCommands.check "NoiseIKKeyStages.lean" (ProofReuse.NoiseIK.InitiatorSecrecy.NoiseIKKeyStages)
run_cmd NoiseIKPrintedProofCommands.check "NoiseIKCiphertextOrigins.lean" (ProofReuse.NoiseIK.InitiatorSecrecy.NoiseIKCiphertextOrigins)
run_cmd NoiseIKPrintedProofCommands.check "NoiseIKInitiatorSecrecy.lean" (ProofReuse.NoiseIK.InitiatorSecrecy.NoiseIKInitiatorSecrecy)
