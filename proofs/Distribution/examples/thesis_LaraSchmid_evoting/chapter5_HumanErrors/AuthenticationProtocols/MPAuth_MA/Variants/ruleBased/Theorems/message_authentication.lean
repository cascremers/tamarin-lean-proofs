import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.MPAuth_MA.Variants.ruleBased.Replay.message_authentication
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `MPAuth_MA_ruleBased.message_authentication` of `examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/AuthenticationProtocols/MPAuth_MA+ruleBased.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.MPAuth_MA_ruleBased.message_authentication.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.MPAuth_MA_ruleBased.deep _root_.MPAuth_MA_ruleBased.message_authentication.deep :=
  MPAuth_MA_ruleBased.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.MPAuth_MA_ruleBased.message_authentication.fails via MPAuth_MA_ruleBased.Replay.refutation
