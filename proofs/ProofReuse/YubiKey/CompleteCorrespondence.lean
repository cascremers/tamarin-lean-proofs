namespace ProofReuse.YubiKey.CompleteCorrespondence

def YubiOwner : String := include_str "../../Distribution/examples/sapic/manual_proofs/Yubikey/Shared/YubiOwner.lean"
def YubiMarks : String := include_str "../../Distribution/examples/sapic/manual_proofs/Yubikey/Shared/YubiMarks.lean"
def YubiPress : String := include_str "../../Distribution/examples/sapic/manual_proofs/Yubikey/Shared/YubiPress.lean"
def YubiNetwork : String := include_str "../../Distribution/examples/sapic/manual_proofs/Yubikey/Shared/YubiNetwork.lean"

end ProofReuse.YubiKey.CompleteCorrespondence
