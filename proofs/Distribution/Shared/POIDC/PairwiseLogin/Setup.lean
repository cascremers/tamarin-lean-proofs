import Distribution.Shared.POIDC.PairwiseLogin.Model
import ProofReuse.POIDC.PairwiseSources

run_cmd do
  SharedProofCommands.check "pairwise sessions" (PairwiseLoginCommon.localize (← PairwiseLoginCommon.sessions))
  SharedProofCommands.check "pairwise signatures" (PairwiseLoginCommon.localize PairwiseLoginCommon.signatures)
  SharedProofCommands.check "pairwise signature verification" (PairwiseLoginCommon.localize PairwiseLoginCommon.verification)
