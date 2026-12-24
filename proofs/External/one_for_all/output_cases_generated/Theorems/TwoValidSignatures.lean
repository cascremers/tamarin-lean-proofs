import External.one_for_all.output_cases_generated.TwoValidSignatures
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `testcases.TwoValidSignatures` of `corpus-large/one-for-all/output_cases_generated.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.one_for_all.output_cases_generated.TwoValidSignatures.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.testcases.deep _root_.testcases.TwoValidSignatures.deep :=
  testcases.TwoValidSignatures.proof
#semantics_holds_axioms TamarinProofs.Large.one_for_all.output_cases_generated.TwoValidSignatures.holds via testcases.TwoValidSignatures.proof
