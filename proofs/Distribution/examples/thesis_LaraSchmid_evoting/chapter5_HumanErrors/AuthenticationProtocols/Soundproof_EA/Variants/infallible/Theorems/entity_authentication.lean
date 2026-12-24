import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.Soundproof_EA.Variants.infallible.Replay.entity_authentication
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Soundproof_EA_infallible.entity_authentication` of `examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/AuthenticationProtocols/Soundproof_EA+infallible.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.Soundproof_EA_infallible.entity_authentication.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Soundproof_EA_infallible.deep _root_.Soundproof_EA_infallible.entity_authentication.deep :=
  Soundproof_EA_infallible.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.Soundproof_EA_infallible.entity_authentication.fails via Soundproof_EA_infallible.Replay.refutation
