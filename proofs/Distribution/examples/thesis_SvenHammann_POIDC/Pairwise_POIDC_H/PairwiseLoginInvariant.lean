import Distribution.Shared.PairwiseLoginEvidence
import ProofReuse.POIDC.PairwiseRules

run_cmd SharedProofCommands.check "pairwise login invariant" (PairwiseLoginCommon.localize (← PairwiseLoginRules.invariant))
