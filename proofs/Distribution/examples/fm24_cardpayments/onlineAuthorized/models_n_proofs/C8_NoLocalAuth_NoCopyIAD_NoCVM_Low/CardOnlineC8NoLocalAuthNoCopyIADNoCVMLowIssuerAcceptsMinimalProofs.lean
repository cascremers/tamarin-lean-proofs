import Distribution.examples.fm24_cardpayments.onlineAuthorized.models_n_proofs.C8_NoLocalAuth_NoCopyIAD_NoCVM_Low.ReplayModel
import Distribution.examples.fm24_cardpayments.onlineAuthorized.models_n_proofs.C8_NoLocalAuth_NoCopyIAD_NoCVM_Low.CardOnlineC8NoLocalAuthNoCopyIADNoCVMLowIssuerAcceptsProofs

namespace C8_NoLocalAuth_NoCopyIAD_NoCVM_Low
open Tamarin.Semantics

theorem issuer_accepts_minimal_proof : issuer_accepts_minimal := by
  intro tr adm θ ht tx built i premise
  exact issuer_accepts_proof tr adm θ ht tx built i premise.2

end C8_NoLocalAuth_NoCopyIAD_NoCVM_Low
