namespace ProofReuse.YubiKey.ModelCorrespondence

def YubiOwner : String := include_str "../../Distribution/examples/sapic/manual_proofs/Yubikey/Shared/YubiOwner.lean"
def YubiMarks : String := include_str "../../Distribution/examples/sapic/manual_proofs/Yubikey/Shared/YubiMarks.lean"
def YubiPress : String := include_str "../../Distribution/examples/sapic/manual_proofs/Yubikey/Shared/YubiPress.lean"

end ProofReuse.YubiKey.ModelCorrespondence
