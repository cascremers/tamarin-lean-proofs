import Distribution.examples.csf26_ac.Shared.Csf26ChaumOfflineAnonymityExecutableProofs
import TamarinDyLean.SemanticsHolds

/-! The theorems of `Distribution.examples.csf26_ac.Shared.Csf26ChaumOfflineAnonymityExecutableProofs` as statements of Tamarin's trace semantics (D402). -/

/-- `Chaum_Offline_Anonymity.exec` of `examples/csf26-ac/fast/chaum_offline_anonymity.spthy`, `examples/csf26-ac/jcs19-xor-UD/chaum_offline_anonymity.spthy` holds in Tamarin's trace semantics. -/
theorem Chaum_Offline_Anonymity.exec.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV Chaum_Offline_Anonymity.deep Chaum_Offline_Anonymity.exec.deep :=
  Chaum_Offline_Anonymity.Replay.exec_proof
#semantics_holds_axioms Chaum_Offline_Anonymity.exec.holds via Chaum_Offline_Anonymity.Replay.exec_proof
