import External.one_for_all.output_cases_generated.ThreeValidSignatures_twiceTheSameSignature_false
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `testcases.ThreeValidSignatures_twiceTheSameSignature_false` of `corpus-large/one-for-all/output_cases_generated.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.one_for_all.output_cases_generated.ThreeValidSignatures_twiceTheSameSignature_false.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.testcases.deep _root_.testcases.ThreeValidSignatures_twiceTheSameSignature_false.deep :=
  testcases.ThreeValidSignatures_twiceTheSameSignature_false.proof
#semantics_holds_axioms TamarinProofs.Large.one_for_all.output_cases_generated.ThreeValidSignatures_twiceTheSameSignature_false.holds via testcases.ThreeValidSignatures_twiceTheSameSignature_false.proof
