import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.Cronto_EA.Variants.ruleBased.Replay.functional
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Cronto_EA_ruleBased.functional` of `examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/AuthenticationProtocols/Cronto_EA+ruleBased.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.Cronto_EA_ruleBased.functional.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Cronto_EA_ruleBased.deep _root_.Cronto_EA_ruleBased.functional.deep :=
  Cronto_EA_ruleBased.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.Cronto_EA_ruleBased.functional.holds via Cronto_EA_ruleBased.Replay.proof
