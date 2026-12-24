import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.MPAuth_MA_NoTellOK.Variants.ruleBased.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `MPAuth_MA_NoTellOK_ruleBased.functional` of `examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/AuthenticationProtocols/MPAuth_MA_NoTellOK+ruleBased.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.MPAuth_MA_NoTellOK_ruleBased.functional.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.MPAuth_MA_NoTellOK_ruleBased.deep _root_.MPAuth_MA_NoTellOK_ruleBased.functional.deep :=
  MPAuth_MA_NoTellOK_ruleBased.functional_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.MPAuth_MA_NoTellOK_ruleBased.functional.fails via MPAuth_MA_NoTellOK_ruleBased.functional_refutation
