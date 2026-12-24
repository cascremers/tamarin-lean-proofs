import External.one_for_all.output_cases_generated.NotHonestKeys_DEO
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `testcases.NotHonestKeys_DEO` of `corpus-large/one-for-all/output_cases_generated.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.one_for_all.output_cases_generated.NotHonestKeys_DEO.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.testcases.deep _root_.testcases.NotHonestKeys_DEO.deep :=
  testcases.NotHonestKeys_DEO.proof
#semantics_holds_axioms TamarinProofs.Large.one_for_all.output_cases_generated.NotHonestKeys_DEO.holds via testcases.NotHonestKeys_DEO.proof
