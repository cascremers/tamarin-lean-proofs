import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.OTPoverSMS_EA.Proofs
import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.OTPoverSMS_EA.Correspondence
import TamarinDyLean.SemanticsHolds

/-! The theorems of `Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.OTPoverSMS_EA.Proofs` as statements of Tamarin's trace semantics (D402). -/

/-- `OTPoverSMS_EA.device_authentication` of `examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/AuthenticationProtocols/OTPoverSMS_EA.spthy` holds in Tamarin's trace semantics. -/
theorem OTPoverSMS_EA.device_authentication.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV OTPoverSMS_EA.deep OTPoverSMS_EA.device_authentication.deep :=
  OTPoverSMS_EA.device_authentication.semantics_iff.2 OTPoverSMS_EA.device_authentication_proof
#semantics_holds_axioms OTPoverSMS_EA.device_authentication.holds via OTPoverSMS_EA.device_authentication_proof

/-- `OTPoverSMS_EA.entity_authentication` of `examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/AuthenticationProtocols/OTPoverSMS_EA.spthy` holds in Tamarin's trace semantics. -/
theorem OTPoverSMS_EA.entity_authentication.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV OTPoverSMS_EA.deep OTPoverSMS_EA.entity_authentication.deep :=
  OTPoverSMS_EA.entity_authentication.semantics_iff.2 OTPoverSMS_EA.entity_authentication_proof
#semantics_holds_axioms OTPoverSMS_EA.entity_authentication.holds via OTPoverSMS_EA.entity_authentication_proof
