namespace AletheaBallotInputs

def ballotProof : String := include_str "../../TamarinTestsTrace/AletheaDVotingBallotOriginProofs.lean"
def functionalSetup : String := include_str "../../TamarinTestsTrace/AletheaDSmHhFunctionalEligibility.lean"

end AletheaBallotInputs
