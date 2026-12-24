import Distribution.Shared.PairwiseLoginEvidence
import Distribution.Shared.PairwiseLoginRuleCommands

run_cmd SharedProofCommands.check "pairwise login invariant" (PairwiseLoginCommon.localize (← PairwiseLoginRules.invariant))
