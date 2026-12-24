import External.one_for_all.output_cases_generated.NotHonestKeys_NonMatchingKey_signingHonest
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `testcases.NotHonestKeys_NonMatchingKey_signingHonest` of `corpus-large/one-for-all/output_cases_generated.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.one_for_all.output_cases_generated.NotHonestKeys_NonMatchingKey_signingHonest.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.testcases.deep _root_.testcases.NotHonestKeys_NonMatchingKey_signingHonest.deep :=
  testcases.NotHonestKeys_NonMatchingKey_signingHonest.proof
#semantics_holds_axioms TamarinProofs.Large.one_for_all.output_cases_generated.NotHonestKeys_NonMatchingKey_signingHonest.holds via testcases.NotHonestKeys_NonMatchingKey_signingHonest.proof
