import External.one_for_all.output_cases_generated.TooManyMessages
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `testcases.TooManyMessages` of `corpus-large/one-for-all/output_cases_generated.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.one_for_all.output_cases_generated.TooManyMessages.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.testcases.deep _root_.testcases.TooManyMessages.deep :=
  testcases.TooManyMessages.proof
#semantics_holds_axioms TamarinProofs.Large.one_for_all.output_cases_generated.TooManyMessages.holds via testcases.TooManyMessages.proof
