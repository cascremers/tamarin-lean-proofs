namespace ChaumMintingInputs

def theorySource : String := include_str "../../Distribution/examples/features/xor/chaum_offline_anonymity/ReplayModel.lean"
def userXorSource : String := include_str "../../Distribution/examples/csf26_ac/fast/chaum_offline_anonymity/Theory.lean"
def mintingProof : String := include_str "../../Distribution/examples/csf18_xor/chaum_offline_anonymity/Proofs.lean"

end ChaumMintingInputs
