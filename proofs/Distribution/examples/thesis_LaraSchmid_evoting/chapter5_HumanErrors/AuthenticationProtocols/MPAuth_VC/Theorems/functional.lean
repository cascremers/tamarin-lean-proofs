import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.MPAuth_VC.Replay.functional
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `MPAuth_VC.functional` of `examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/AuthenticationProtocols/MPAuth_VC.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.MPAuth_VC.functional.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.MPAuth_VC.deep _root_.MPAuth_VC.functional.deep :=
  MPAuth_VC.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.MPAuth_VC.functional.holds via MPAuth_VC.Replay.proof
