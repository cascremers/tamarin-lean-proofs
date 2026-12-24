import External.one_for_all.output_cases_generated.MissingNumber_incorrectSignature
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `testcases.MissingNumber_incorrectSignature` of `corpus-large/one-for-all/output_cases_generated.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.one_for_all.output_cases_generated.MissingNumber_incorrectSignature.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.testcases.deep _root_.testcases.MissingNumber_incorrectSignature.deep :=
  testcases.MissingNumber_incorrectSignature.proof
#semantics_holds_axioms TamarinProofs.Large.one_for_all.output_cases_generated.MissingNumber_incorrectSignature.holds via testcases.MissingNumber_incorrectSignature.proof
