import TamarinTestsTrace.NoiseIKPrintedInitiatorSecrecy
import TamarinDyLean.ProtocolProofs.TracePrefix
import TamarinDyLean.ProtocolProofs.TupleTags

run_cmd NoiseIKPrintedProofCommands.check "NoiseIKTranscriptKeys.lean" (include_str "NoiseIKTranscriptKeys.lean")
run_cmd NoiseIKPrintedProofCommands.check "NoiseIKRevealPrefix.lean" (include_str "NoiseIKRevealPrefix.lean")
run_cmd NoiseIKPrintedProofCommands.check "NoiseIKInitiatorForwardSecrecy.lean" (include_str "NoiseIKInitiatorForwardSecrecy.lean")
