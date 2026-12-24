import External.one_for_all.output_cases_generated.ThreeValidSignatures_twiceTheSameKey
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `testcases.ThreeValidSignatures_twiceTheSameKey` of `corpus-large/one-for-all/output_cases_generated.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.one_for_all.output_cases_generated.ThreeValidSignatures_twiceTheSameKey.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.testcases.deep _root_.testcases.ThreeValidSignatures_twiceTheSameKey.deep :=
  testcases.ThreeValidSignatures_twiceTheSameKey.proof
#semantics_holds_axioms TamarinProofs.Large.one_for_all.output_cases_generated.ThreeValidSignatures_twiceTheSameKey.holds via testcases.ThreeValidSignatures_twiceTheSameKey.proof
