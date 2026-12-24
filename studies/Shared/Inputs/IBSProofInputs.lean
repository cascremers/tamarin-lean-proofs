/-! Sources of the shared identity-based signature proofs. Lake tracks the
input directory for this module. Each model elaborates the declarations in
its own signature and verifies its own theorem. -/

namespace IBSProofInputs

def ibs1ResponderOrigin : String := include_str "../../TamarinTestsTrace/IdBasedIBS1ResponderOrigin.lean"
def ibs2InitiatorOrigin : String := include_str "../../TamarinTestsTrace/IdBasedIBS2InitiatorOrigin.lean"
def ibs3ResponderOrigin : String := include_str "../../TamarinTestsTrace/IdBasedIBS3ResponderOrigin.lean"
def ibs4Actions : String := include_str "../../TamarinTestsTrace/IdBasedIBS4Actions.lean"
def ibs4Agreement : String := include_str "../../TamarinTestsTrace/IdBasedIBS4Agreement.lean"
def ibs4CommitUniqueness : String := include_str "../../TamarinTestsTrace/IdBasedIBS4CommitUniqueness.lean"
def ibs4EventOrder : String := include_str "../../TamarinTestsTrace/IdBasedIBS4EventOrder.lean"
def ibs4Exponent : String := include_str "../../TamarinTestsTrace/IdBasedIBS4Exponent.lean"
def ibs4ExponentFlow : String := include_str "../../TamarinTestsTrace/IdBasedIBS4ExponentFlow.lean"
def ibs4InitiatorAgreement : String := include_str "../../TamarinTestsTrace/IdBasedIBS4InitiatorAgreement.lean"
def ibs4ForwardSecrecy : String := include_str "../../TamarinTestsTrace/IdBasedIBS4ForwardSecrecy.lean"
def ibs4Invariant : String := include_str "../../TamarinTestsTrace/IdBasedIBS4Invariant.lean"
def ibs4KeyIndices : String := include_str "../../TamarinTestsTrace/IdBasedIBS4KeyIndices.lean"
def ibs4Messages : String := include_str "../../TamarinTestsTrace/IdBasedIBS4Messages.lean"
def ibs4Origin : String := include_str "../../TamarinTestsTrace/IdBasedIBS4Origin.lean"
def ibs4Pairing : String := include_str "../../TamarinTestsTrace/IdBasedIBS4Pairing.lean"
def ibs4Preservation : String := include_str "../../TamarinTestsTrace/IdBasedIBS4Preservation.lean"
def ibs4Protocol : String := include_str "../../TamarinTestsTrace/IdBasedIBS4Protocol.lean"
def ibs4ResponderAgreement : String := include_str "../../TamarinTestsTrace/IdBasedIBS4ResponderAgreement.lean"
def ibs4ResponderUniqueness : String := include_str "../../TamarinTestsTrace/IdBasedIBS4ResponderUniqueness.lean"
def ibs4ResponseShare : String := include_str "../../TamarinTestsTrace/IdBasedIBS4ResponseShare.lean"
def ibs4SecrecyDegree : String := include_str "../../TamarinTestsTrace/IdBasedIBS4SecrecyDegree.lean"
def ibs4SecretSessions : String := include_str "../../TamarinTestsTrace/IdBasedIBS4SecretSessions.lean"
def ibs4SessionAgreement : String := include_str "../../TamarinTestsTrace/IdBasedIBS4SessionAgreement.lean"
def ibs4Sessions : String := include_str "../../TamarinTestsTrace/IdBasedIBS4Sessions.lean"
def ibs4Signature : String := include_str "../../TamarinTestsTrace/IdBasedIBS4Signature.lean"

end IBSProofInputs
