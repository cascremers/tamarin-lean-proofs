namespace ChaumMintingInputs

def theorySource : String := include_str "../../TamarinCorpus/examples/features/xor/chaum_offline_anonymity.lean"
def userXorSource : String := include_str "../../TamarinTestsTrace/Csf26ChaumOfflineAnonymity.lean"
def mintingProof : String := include_str "../../TamarinTests/ConvChaumOfflineProofs.lean"

end ChaumMintingInputs
