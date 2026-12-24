import External.one_for_all.output_cases_generated.MissingNumber_incorrectSignature_false
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `testcases.MissingNumber_incorrectSignature_false` of `corpus-large/one-for-all/output_cases_generated.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.one_for_all.output_cases_generated.MissingNumber_incorrectSignature_false.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.testcases.deep _root_.testcases.MissingNumber_incorrectSignature_false.deep :=
  testcases.MissingNumber_incorrectSignature_false.proof
#semantics_holds_axioms TamarinProofs.Large.one_for_all.output_cases_generated.MissingNumber_incorrectSignature_false.holds via testcases.MissingNumber_incorrectSignature_false.proof
