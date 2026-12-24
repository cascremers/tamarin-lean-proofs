import Distribution.examples.features.xor.chaum_offline_anonymity.Replay.exec
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Chaum_Offline_Anonymity.exec` of `examples/features/xor/chaum_offline_anonymity.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.xor.chaum_offline_anonymity.exec.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Chaum_Offline_Anonymity.deep _root_.Chaum_Offline_Anonymity.exec.deep :=
  Chaum_Offline_Anonymity.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.xor.chaum_offline_anonymity.exec.holds via Chaum_Offline_Anonymity.Replay.proof
