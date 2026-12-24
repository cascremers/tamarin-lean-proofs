namespace ProofReuse.NoiseIK.ResponderSecrecy

def NoiseIKSecurityModel : String := include_str "../../Distribution/examples/features/noise/Shared/NoiseIKSecurityModel.lean"
def NoiseIKKeyRegistration : String := include_str "../../Distribution/examples/features/noise/Shared/NoiseIKKeyRegistration.lean"
def NoiseIKNetworkKeys : String := include_str "../../Distribution/examples/features/noise/Shared/NoiseIKNetworkKeys.lean"
def NoiseIKHandshakeKeys : String := include_str "../../Distribution/examples/features/noise/Shared/NoiseIKHandshakeKeys.lean"
def NoiseIKProtectedPayload : String := include_str "../../Distribution/examples/features/noise/Shared/NoiseIKProtectedPayload.lean"
def NoiseIKPayloadFlow : String := include_str "../../Distribution/examples/features/noise/Shared/NoiseIKPayloadFlow.lean"
def NoiseIKResponderSecrecy : String := include_str "../../Distribution/examples/features/noise/Shared/NoiseIKResponderSecrecy.lean"

end ProofReuse.NoiseIK.ResponderSecrecy
