import External.one_for_all.output_cases_generated.NotHonestKeys_NonMatchingNumbers
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `testcases.NotHonestKeys_NonMatchingNumbers` of `corpus-large/one-for-all/output_cases_generated.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.one_for_all.output_cases_generated.NotHonestKeys_NonMatchingNumbers.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.testcases.deep _root_.testcases.NotHonestKeys_NonMatchingNumbers.deep :=
  testcases.NotHonestKeys_NonMatchingNumbers.proof
#semantics_holds_axioms TamarinProofs.Large.one_for_all.output_cases_generated.NotHonestKeys_NonMatchingNumbers.holds via testcases.NotHonestKeys_NonMatchingNumbers.proof
