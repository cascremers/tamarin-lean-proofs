namespace ProofReuse.YubiKey.Complete

def YubiManualBase : String := include_str "../../Distribution/examples/sapic/manual_proofs/Yubikey/Shared/YubiManualBase.lean"
def YubiAlgebra : String := include_str "../../Distribution/examples/sapic/manual_proofs/Yubikey/Shared/YubiAlgebra.lean"
def YubiManualUnlock : String := include_str "../../Distribution/examples/sapic/manual_proofs/Yubikey/Shared/YubiManualUnlock.lean"
def YubiLinear : String := include_str "../../Distribution/examples/sapic/manual_proofs/Yubikey/Shared/YubiLinear.lean"
def YubiHistory : String := include_str "../../Distribution/examples/sapic/manual_proofs/Yubikey/Shared/YubiHistory.lean"
def YubiSnapshot : String := include_str "../../Distribution/examples/sapic/manual_proofs/Yubikey/Shared/YubiSnapshot.lean"
def YubiOrder : String := include_str "../../Distribution/examples/sapic/manual_proofs/Yubikey/Shared/YubiOrder.lean"
def YubiResults : String := include_str "../../Distribution/examples/sapic/manual_proofs/Yubikey/Shared/YubiResults.lean"

end ProofReuse.YubiKey.Complete
