import TamarinTestsTrace.NoiseIKPrintedResponderSecrecy
import TamarinDyLean.ProtocolProofs.ConstructorFields

-- Both first-flight and second-flight origins use the handshake key depths.
run_cmd NoiseIKPrintedProofCommands.check "NoiseIKKeyStages.lean" (include_str "NoiseIKKeyStages.lean")
run_cmd NoiseIKPrintedProofCommands.check "NoiseIKCiphertextOrigins.lean" (include_str "NoiseIKCiphertextOrigins.lean")
run_cmd NoiseIKPrintedProofCommands.check "NoiseIKInitiatorSecrecy.lean" (include_str "NoiseIKInitiatorSecrecy.lean")
