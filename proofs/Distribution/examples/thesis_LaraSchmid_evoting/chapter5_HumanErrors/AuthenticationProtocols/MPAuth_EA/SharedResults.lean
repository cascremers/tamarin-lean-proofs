import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.MPAuth_EA.Proofs
import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.MPAuth_EA.Correspondence
import TamarinDyLean.SemanticsHolds

/-! The theorems of `Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.MPAuth_EA.Proofs` as statements of Tamarin's trace semantics (D402). -/

/-- `MPAuth_EA.weak_data_agreement_D_claims_wrt_known_S` of `examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/AuthenticationProtocols/MPAuth_EA.spthy` holds in Tamarin's trace semantics. -/
theorem MPAuth_EA.weak_data_agreement_D_claims_wrt_known_S.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV MPAuth_EA.deep MPAuth_EA.weak_data_agreement_D_claims_wrt_known_S.deep :=
  MPAuth_EA.weak_data_agreement_D_claims_wrt_known_S.semantics_iff.2 MPAuth_EA.weak_data_agreement_D_claims_wrt_known_S_proof
#semantics_holds_axioms MPAuth_EA.weak_data_agreement_D_claims_wrt_known_S.holds via MPAuth_EA.weak_data_agreement_D_claims_wrt_known_S_proof
