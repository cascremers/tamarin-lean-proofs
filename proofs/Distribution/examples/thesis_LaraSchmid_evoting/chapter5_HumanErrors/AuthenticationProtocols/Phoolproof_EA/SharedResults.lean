import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.Phoolproof_EA.Proofs
import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.Phoolproof_EA.Correspondence
import TamarinDyLean.SemanticsHolds

/-! The theorems of `Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.Phoolproof_EA.Proofs` as statements of Tamarin's trace semantics (D402). -/

/-- `Phoolproof_EA.device_authentication` of `examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/AuthenticationProtocols/Phoolproof_EA.spthy` holds in Tamarin's trace semantics. -/
theorem Phoolproof_EA.device_authentication.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV Phoolproof_EA.deep Phoolproof_EA.device_authentication.deep :=
  Phoolproof_EA.device_authentication.semantics_iff.2 Phoolproof_EA.device_authentication_proof
#semantics_holds_axioms Phoolproof_EA.device_authentication.holds via Phoolproof_EA.device_authentication_proof
