import External.one_for_all.output_cases_generated.OneValidSignature_WrongMessage
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `testcases.OneValidSignature_WrongMessage` of `corpus-large/one-for-all/output_cases_generated.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.one_for_all.output_cases_generated.OneValidSignature_WrongMessage.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.testcases.deep _root_.testcases.OneValidSignature_WrongMessage.deep :=
  testcases.OneValidSignature_WrongMessage.proof
#semantics_holds_axioms TamarinProofs.Large.one_for_all.output_cases_generated.OneValidSignature_WrongMessage.holds via testcases.OneValidSignature_WrongMessage.proof
