import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.Soundproof_EA.Proofs
import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.Soundproof_EA.Correspondence
import TamarinDyLean.SemanticsHolds

/-! The theorems of `Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.Soundproof_EA.Proofs` as statements of Tamarin's trace semantics (D402). -/

/-- `Soundproof_EA.device_authentication` of `examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/AuthenticationProtocols/Soundproof_EA.spthy` holds in Tamarin's trace semantics. -/
theorem Soundproof_EA.device_authentication.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV Soundproof_EA.deep Soundproof_EA.device_authentication.deep :=
  Soundproof_EA.device_authentication.semantics_iff.2 Soundproof_EA.device_authentication_proof
#semantics_holds_axioms Soundproof_EA.device_authentication.holds via Soundproof_EA.device_authentication_proof
