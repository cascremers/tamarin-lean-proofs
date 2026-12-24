import External.one_for_all.output_cases_generated.TwoValidSignatures_MessagesSwapped
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `testcases.TwoValidSignatures_MessagesSwapped` of `corpus-large/one-for-all/output_cases_generated.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.one_for_all.output_cases_generated.TwoValidSignatures_MessagesSwapped.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.testcases.deep _root_.testcases.TwoValidSignatures_MessagesSwapped.deep :=
  testcases.TwoValidSignatures_MessagesSwapped.proof
#semantics_holds_axioms TamarinProofs.Large.one_for_all.output_cases_generated.TwoValidSignatures_MessagesSwapped.holds via testcases.TwoValidSignatures_MessagesSwapped.proof
