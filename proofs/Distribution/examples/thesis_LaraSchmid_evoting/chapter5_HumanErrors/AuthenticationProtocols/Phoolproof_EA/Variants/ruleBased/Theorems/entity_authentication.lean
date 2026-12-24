import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.Phoolproof_EA.Variants.ruleBased.Replay.entity_authentication
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Phoolproof_EA_ruleBased.entity_authentication` of `examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/AuthenticationProtocols/Phoolproof_EA+ruleBased.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.Phoolproof_EA_ruleBased.entity_authentication.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Phoolproof_EA_ruleBased.deep _root_.Phoolproof_EA_ruleBased.entity_authentication.deep :=
  Phoolproof_EA_ruleBased.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.Phoolproof_EA_ruleBased.entity_authentication.fails via Phoolproof_EA_ruleBased.Replay.refutation
