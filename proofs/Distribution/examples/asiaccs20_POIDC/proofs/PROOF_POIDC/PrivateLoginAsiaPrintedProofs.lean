import Distribution.examples.asiaccs20_POIDC.proofs.PROOF_POIDC.Theory
import ProofReuse.POIDC.PrivateLogin

run_cmd PrivateLoginProofCommands.check true false

namespace POIDC

theorem Intent_Consent_and_Correct_Browser_proof : Intent_Consent_and_Correct_Browser := privateLogin

end POIDC
