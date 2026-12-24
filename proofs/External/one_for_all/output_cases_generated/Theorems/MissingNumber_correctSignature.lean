import External.one_for_all.output_cases_generated.MissingNumber_correctSignature
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `testcases.MissingNumber_correctSignature` of `corpus-large/one-for-all/output_cases_generated.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.one_for_all.output_cases_generated.MissingNumber_correctSignature.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.testcases.deep _root_.testcases.MissingNumber_correctSignature.deep :=
  testcases.MissingNumber_correctSignature.proof
#semantics_holds_axioms TamarinProofs.Large.one_for_all.output_cases_generated.MissingNumber_correctSignature.holds via testcases.MissingNumber_correctSignature.proof
