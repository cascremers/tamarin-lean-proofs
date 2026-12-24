import Distribution.examples.sapic.manual_proofs.Yubikey.complete_proof.YubiCompleteProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Yubikey.no_replay` of `examples/sapic/manual-proofs/Yubikey/complete_proof.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.manual_proofs.Yubikey.complete_proof.no_replay.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Yubikey.deep _root_.Yubikey.no_replay.deep :=
  Yubikey.no_replay_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.manual_proofs.Yubikey.complete_proof.no_replay.holds via Yubikey.no_replay_proof
