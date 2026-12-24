import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.Cronto_EA.Proofs
import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.Cronto_EA.Correspondence
import TamarinDyLean.SemanticsHolds

/-! The theorems of `Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.Cronto_EA.Proofs` as statements of Tamarin's trace semantics (D402). -/

/-- `Cronto_EA.device_authentication` of `examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/AuthenticationProtocols/Cronto_EA.spthy` holds in Tamarin's trace semantics. -/
theorem Cronto_EA.device_authentication.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV Cronto_EA.deep Cronto_EA.device_authentication.deep :=
  Cronto_EA.device_authentication.semantics_iff.2 Cronto_EA.device_authentication_proof
#semantics_holds_axioms Cronto_EA.device_authentication.holds via Cronto_EA.device_authentication_proof

/-- `Cronto_EA.entity_authentication` of `examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/AuthenticationProtocols/Cronto_EA.spthy` holds in Tamarin's trace semantics. -/
theorem Cronto_EA.entity_authentication.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV Cronto_EA.deep Cronto_EA.entity_authentication.deep :=
  Cronto_EA.entity_authentication.semantics_iff.2 Cronto_EA.entity_authentication_proof
#semantics_holds_axioms Cronto_EA.entity_authentication.holds via Cronto_EA.entity_authentication_proof
