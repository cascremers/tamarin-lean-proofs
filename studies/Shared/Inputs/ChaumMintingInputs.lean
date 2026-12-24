namespace ChaumMintingInputs

def theorySource : String := include_str "../../TamarinCorpus/examples/features/xor/chaum_offline_anonymity.lean"
def userXorSource : String := include_str "../../Distribution/examples/csf26_ac/fast/chaum_offline_anonymity/Theory.lean"
def mintingProof : String := include_str "../../Distribution/examples/csf18_xor/chaum_offline_anonymity/Proofs.lean"

end ChaumMintingInputs
