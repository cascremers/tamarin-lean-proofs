import TamarinTestsTrace.NoiseIKPrintedInitiatorForwardSecrecy

run_cmd NoiseIKPrintedProofCommands.check "NoiseIKPrefixWeights.lean" (include_str "NoiseIKPrefixWeights.lean")
run_cmd NoiseIKPrintedProofCommands.check "NoiseIKResponderForwardSecrecy.lean" (include_str "NoiseIKResponderForwardSecrecy.lean")
