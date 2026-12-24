import Distribution.Shared.POIDC.PairwiseLogin.Evidence
import ProofReuse.POIDC.PairwiseRules

run_cmd SharedProofCommands.check "pairwise login invariant" (PairwiseLoginCommon.localize (← PairwiseLoginRules.invariant))
