import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.Soundproof_EA.Variants.untrained.Replay.entity_authentication
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Soundproof_EA_untrained.entity_authentication` of `examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/AuthenticationProtocols/Soundproof_EA+untrained.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.Soundproof_EA_untrained.entity_authentication.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Soundproof_EA_untrained.deep _root_.Soundproof_EA_untrained.entity_authentication.deep :=
  Soundproof_EA_untrained.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.Soundproof_EA_untrained.entity_authentication.fails via Soundproof_EA_untrained.Replay.refutation
