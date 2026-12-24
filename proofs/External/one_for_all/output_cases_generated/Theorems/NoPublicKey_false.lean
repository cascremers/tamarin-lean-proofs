import External.one_for_all.output_cases_generated.NoPublicKey_false
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `testcases.NoPublicKey_false` of `corpus-large/one-for-all/output_cases_generated.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.one_for_all.output_cases_generated.NoPublicKey_false.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.testcases.deep _root_.testcases.NoPublicKey_false.deep :=
  testcases.NoPublicKey_false.proof
#semantics_holds_axioms TamarinProofs.Large.one_for_all.output_cases_generated.NoPublicKey_false.holds via testcases.NoPublicKey_false.proof
