import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.Cronto_EA.Variants.infallible.Replay.functional
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Cronto_EA_infallible.functional` of `examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/AuthenticationProtocols/Cronto_EA+infallible.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.Cronto_EA_infallible.functional.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Cronto_EA_infallible.deep _root_.Cronto_EA_infallible.functional.deep :=
  Cronto_EA_infallible.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.Cronto_EA_infallible.functional.holds via Cronto_EA_infallible.Replay.proof
