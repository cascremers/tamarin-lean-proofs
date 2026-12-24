import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.MPAuth_VC.Variants.untrained.Replay.functional
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `MPAuth_VC_untrained.functional` of `examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/AuthenticationProtocols/MPAuth_VC+untrained.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.MPAuth_VC_untrained.functional.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.MPAuth_VC_untrained.deep _root_.MPAuth_VC_untrained.functional.deep :=
  MPAuth_VC_untrained.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.MPAuth_VC_untrained.functional.holds via MPAuth_VC_untrained.Replay.proof
