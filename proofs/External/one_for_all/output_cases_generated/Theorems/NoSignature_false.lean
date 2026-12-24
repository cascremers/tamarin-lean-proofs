import External.one_for_all.output_cases_generated.NoSignature_false
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `testcases.NoSignature_false` of `corpus-large/one-for-all/output_cases_generated.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.one_for_all.output_cases_generated.NoSignature_false.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.testcases.deep _root_.testcases.NoSignature_false.deep :=
  testcases.NoSignature_false.proof
#semantics_holds_axioms TamarinProofs.Large.one_for_all.output_cases_generated.NoSignature_false.holds via testcases.NoSignature_false.proof
