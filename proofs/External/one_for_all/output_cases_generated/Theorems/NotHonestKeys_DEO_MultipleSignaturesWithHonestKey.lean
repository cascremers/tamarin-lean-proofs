import External.one_for_all.output_cases_generated.NotHonestKeys_DEO_MultipleSignaturesWithHonestKey
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `testcases.NotHonestKeys_DEO_MultipleSignaturesWithHonestKey` of `corpus-large/one-for-all/output_cases_generated.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.one_for_all.output_cases_generated.NotHonestKeys_DEO_MultipleSignaturesWithHonestKey.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.testcases.deep _root_.testcases.NotHonestKeys_DEO_MultipleSignaturesWithHonestKey.deep :=
  testcases.NotHonestKeys_DEO_MultipleSignaturesWithHonestKey.proof
#semantics_holds_axioms TamarinProofs.Large.one_for_all.output_cases_generated.NotHonestKeys_DEO_MultipleSignaturesWithHonestKey.holds via testcases.NotHonestKeys_DEO_MultipleSignaturesWithHonestKey.proof
