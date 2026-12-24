import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.Google2Step_EA.Proofs
import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.Google2Step_EA.Correspondence
import TamarinDyLean.SemanticsHolds

/-! The theorems of `Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.Google2Step_EA.Proofs` as statements of Tamarin's trace semantics (D402). -/

/-- `Google2Step_EA.device_authentication` of `examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/AuthenticationProtocols/Google2Step_EA.spthy` holds in Tamarin's trace semantics. -/
theorem Google2Step_EA.device_authentication.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV Google2Step_EA.deep Google2Step_EA.device_authentication.deep :=
  Google2Step_EA.device_authentication.semantics_iff.2 Google2Step_EA.device_authentication_proof
#semantics_holds_axioms Google2Step_EA.device_authentication.holds via Google2Step_EA.device_authentication_proof

/-- `Google2Step_EA.entity_authentication` of `examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/AuthenticationProtocols/Google2Step_EA.spthy` holds in Tamarin's trace semantics. -/
theorem Google2Step_EA.entity_authentication.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV Google2Step_EA.deep Google2Step_EA.entity_authentication.deep :=
  Google2Step_EA.entity_authentication.semantics_iff.2 Google2Step_EA.entity_authentication_proof
#semantics_holds_axioms Google2Step_EA.entity_authentication.holds via Google2Step_EA.entity_authentication_proof
