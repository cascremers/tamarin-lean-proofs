import External.one_for_all.output_cases_generated.ThreeValidSignatures_twiceTheSameSignature
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `testcases.ThreeValidSignatures_twiceTheSameSignature` of `corpus-large/one-for-all/output_cases_generated.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.one_for_all.output_cases_generated.ThreeValidSignatures_twiceTheSameSignature.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.testcases.deep _root_.testcases.ThreeValidSignatures_twiceTheSameSignature.deep :=
  testcases.ThreeValidSignatures_twiceTheSameSignature.proof
#semantics_holds_axioms TamarinProofs.Large.one_for_all.output_cases_generated.ThreeValidSignatures_twiceTheSameSignature.holds via testcases.ThreeValidSignatures_twiceTheSameSignature.proof
