import TamarinTestsTrace.PairwiseLoginEvidence
import TamarinTestsTrace.PairwiseLoginRuleCommands

run_cmd SharedProofCommands.check "pairwise login invariant" (PairwiseLoginCommon.localize (← PairwiseLoginRules.invariant))
