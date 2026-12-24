import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.Google2Step_EA.Variants.untrained.Replay.functional
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Google2Step_EA_untrained.functional` of `examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/AuthenticationProtocols/Google2Step_EA+untrained.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.Google2Step_EA_untrained.functional.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Google2Step_EA_untrained.deep _root_.Google2Step_EA_untrained.functional.deep :=
  Google2Step_EA_untrained.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.Google2Step_EA_untrained.functional.holds via Google2Step_EA_untrained.Replay.proof
