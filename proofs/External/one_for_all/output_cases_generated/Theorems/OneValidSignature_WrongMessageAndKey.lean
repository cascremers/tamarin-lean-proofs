import External.one_for_all.output_cases_generated.OneValidSignature_WrongMessageAndKey
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `testcases.OneValidSignature_WrongMessageAndKey` of `corpus-large/one-for-all/output_cases_generated.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.one_for_all.output_cases_generated.OneValidSignature_WrongMessageAndKey.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.testcases.deep _root_.testcases.OneValidSignature_WrongMessageAndKey.deep :=
  testcases.OneValidSignature_WrongMessageAndKey.proof
#semantics_holds_axioms TamarinProofs.Large.one_for_all.output_cases_generated.OneValidSignature_WrongMessageAndKey.holds via testcases.OneValidSignature_WrongMessageAndKey.proof
