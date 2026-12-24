import External.one_for_all.output_cases_generated.TwiceTheSameNrMessageAndKey
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `testcases.TwiceTheSameNrMessageAndKey` of `corpus-large/one-for-all/output_cases_generated.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.one_for_all.output_cases_generated.TwiceTheSameNrMessageAndKey.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.testcases.deep _root_.testcases.TwiceTheSameNrMessageAndKey.deep :=
  testcases.TwiceTheSameNrMessageAndKey.proof
#semantics_holds_axioms TamarinProofs.Large.one_for_all.output_cases_generated.TwiceTheSameNrMessageAndKey.holds via testcases.TwiceTheSameNrMessageAndKey.proof
