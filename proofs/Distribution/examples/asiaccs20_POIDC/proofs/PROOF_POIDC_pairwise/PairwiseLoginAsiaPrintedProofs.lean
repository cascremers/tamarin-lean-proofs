import Distribution.examples.asiaccs20_POIDC.proofs.PROOF_POIDC_pairwise.Theory
import ProofReuse.POIDC.PairwiseLogin

run_cmd PairwiseLoginProofCommands.check true true

namespace POIDC_pairwise

theorem Intent_Consent_and_Correct_Browser_proof : Intent_Consent_and_Correct_Browser := pairwiseLogin

end POIDC_pairwise
