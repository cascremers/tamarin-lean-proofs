import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.MPAuth_MA.Variants.untrained.Replay.message_authentication
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `MPAuth_MA_untrained.message_authentication` of `examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/AuthenticationProtocols/MPAuth_MA+untrained.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.MPAuth_MA_untrained.message_authentication.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.MPAuth_MA_untrained.deep _root_.MPAuth_MA_untrained.message_authentication.deep :=
  MPAuth_MA_untrained.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.MPAuth_MA_untrained.message_authentication.fails via MPAuth_MA_untrained.Replay.refutation
