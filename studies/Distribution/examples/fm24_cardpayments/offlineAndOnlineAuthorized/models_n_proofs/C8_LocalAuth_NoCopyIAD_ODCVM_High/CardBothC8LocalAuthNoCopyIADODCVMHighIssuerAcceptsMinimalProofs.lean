import Distribution.examples.fm24_cardpayments.offlineAndOnlineAuthorized.models_n_proofs.C8_LocalAuth_NoCopyIAD_ODCVM_High.ReplayModel
import Distribution.examples.fm24_cardpayments.offlineAndOnlineAuthorized.models_n_proofs.C8_LocalAuth_NoCopyIAD_ODCVM_High.CardBothC8LocalAuthNoCopyIADODCVMHighIssuerAcceptsProofs

namespace C8_LocalAuth_NoCopyIAD_ODCVM_High

theorem issuer_accepts_minimal_proof : issuer_accepts_minimal := by
  intro tr adm θ ht t built u ⟨_,accepted⟩
  exact issuer_accepts_proof tr adm θ ht t built u accepted

end C8_LocalAuth_NoCopyIAD_ODCVM_High
