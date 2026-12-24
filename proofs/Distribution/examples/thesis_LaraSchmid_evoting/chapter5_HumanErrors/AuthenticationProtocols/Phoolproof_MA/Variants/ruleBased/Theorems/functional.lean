import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.Phoolproof_MA.Variants.ruleBased.Replay.functional
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Phoolproof_MA_ruleBased.functional` of `examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/AuthenticationProtocols/Phoolproof_MA+ruleBased.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.Phoolproof_MA_ruleBased.functional.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Phoolproof_MA_ruleBased.deep _root_.Phoolproof_MA_ruleBased.functional.deep :=
  Phoolproof_MA_ruleBased.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.Phoolproof_MA_ruleBased.functional.holds via Phoolproof_MA_ruleBased.Replay.proof
