import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.Phoolproof_MA.Variants.untrained.Replay.functional
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Phoolproof_MA_untrained.functional` of `examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/AuthenticationProtocols/Phoolproof_MA+untrained.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.Phoolproof_MA_untrained.functional.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Phoolproof_MA_untrained.deep _root_.Phoolproof_MA_untrained.functional.deep :=
  Phoolproof_MA_untrained.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.Phoolproof_MA_untrained.functional.holds via Phoolproof_MA_untrained.Replay.proof
