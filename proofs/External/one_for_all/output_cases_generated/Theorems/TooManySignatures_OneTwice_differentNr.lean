import External.one_for_all.output_cases_generated.TooManySignatures_OneTwice_differentNr
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `testcases.TooManySignatures_OneTwice_differentNr` of `corpus-large/one-for-all/output_cases_generated.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.one_for_all.output_cases_generated.TooManySignatures_OneTwice_differentNr.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.testcases.deep _root_.testcases.TooManySignatures_OneTwice_differentNr.deep :=
  testcases.TooManySignatures_OneTwice_differentNr.proof
#semantics_holds_axioms TamarinProofs.Large.one_for_all.output_cases_generated.TooManySignatures_OneTwice_differentNr.holds via testcases.TooManySignatures_OneTwice_differentNr.proof
