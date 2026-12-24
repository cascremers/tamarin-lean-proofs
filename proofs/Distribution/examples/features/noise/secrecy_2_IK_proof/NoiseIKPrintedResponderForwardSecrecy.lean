import Distribution.examples.features.noise.secrecy_2_IK_proof.NoiseIKPrintedInitiatorForwardSecrecy

run_cmd NoiseIKPrintedProofCommands.check "NoiseIKPrefixWeights.lean" (include_str "../Shared/NoiseIKPrefixWeights.lean")
run_cmd NoiseIKPrintedProofCommands.check "NoiseIKResponderForwardSecrecy.lean" (include_str "../Shared/NoiseIKResponderForwardSecrecy.lean")
