import External.one_for_all.output_cases_generated.NoPublicKey
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `testcases.NoPublicKey` of `corpus-large/one-for-all/output_cases_generated.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.one_for_all.output_cases_generated.NoPublicKey.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.testcases.deep _root_.testcases.NoPublicKey.deep :=
  testcases.NoPublicKey.proof
#semantics_holds_axioms TamarinProofs.Large.one_for_all.output_cases_generated.NoPublicKey.holds via testcases.NoPublicKey.proof
