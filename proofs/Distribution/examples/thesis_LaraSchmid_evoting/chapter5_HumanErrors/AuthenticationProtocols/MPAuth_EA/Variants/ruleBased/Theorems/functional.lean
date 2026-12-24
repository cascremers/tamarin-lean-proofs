import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.MPAuth_EA.Variants.ruleBased.Replay.functional
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `MPAuth_EA_ruleBased.functional` of `examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/AuthenticationProtocols/MPAuth_EA+ruleBased.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.MPAuth_EA_ruleBased.functional.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.MPAuth_EA_ruleBased.deep _root_.MPAuth_EA_ruleBased.functional.deep :=
  MPAuth_EA_ruleBased.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.MPAuth_EA_ruleBased.functional.holds via MPAuth_EA_ruleBased.Replay.proof
