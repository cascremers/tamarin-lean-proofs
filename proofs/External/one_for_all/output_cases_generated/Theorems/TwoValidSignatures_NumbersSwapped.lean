import External.one_for_all.output_cases_generated.TwoValidSignatures_NumbersSwapped
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `testcases.TwoValidSignatures_NumbersSwapped` of `corpus-large/one-for-all/output_cases_generated.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.one_for_all.output_cases_generated.TwoValidSignatures_NumbersSwapped.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.testcases.deep _root_.testcases.TwoValidSignatures_NumbersSwapped.deep :=
  testcases.TwoValidSignatures_NumbersSwapped.proof
#semantics_holds_axioms TamarinProofs.Large.one_for_all.output_cases_generated.TwoValidSignatures_NumbersSwapped.holds via testcases.TwoValidSignatures_NumbersSwapped.proof
