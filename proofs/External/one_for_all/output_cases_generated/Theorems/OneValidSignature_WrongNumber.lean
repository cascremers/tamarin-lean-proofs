import External.one_for_all.output_cases_generated.OneValidSignature_WrongNumber
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `testcases.OneValidSignature_WrongNumber` of `corpus-large/one-for-all/output_cases_generated.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.one_for_all.output_cases_generated.OneValidSignature_WrongNumber.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.testcases.deep _root_.testcases.OneValidSignature_WrongNumber.deep :=
  testcases.OneValidSignature_WrongNumber.proof
#semantics_holds_axioms TamarinProofs.Large.one_for_all.output_cases_generated.OneValidSignature_WrongNumber.holds via testcases.OneValidSignature_WrongNumber.proof
