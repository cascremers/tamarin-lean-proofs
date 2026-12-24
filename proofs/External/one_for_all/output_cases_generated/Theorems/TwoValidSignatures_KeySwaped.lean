import External.one_for_all.output_cases_generated.TwoValidSignatures_KeySwaped
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `testcases.TwoValidSignatures_KeySwaped` of `corpus-large/one-for-all/output_cases_generated.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.one_for_all.output_cases_generated.TwoValidSignatures_KeySwaped.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.testcases.deep _root_.testcases.TwoValidSignatures_KeySwaped.deep :=
  testcases.TwoValidSignatures_KeySwaped.proof
#semantics_holds_axioms TamarinProofs.Large.one_for_all.output_cases_generated.TwoValidSignatures_KeySwaped.holds via testcases.TwoValidSignatures_KeySwaped.proof
