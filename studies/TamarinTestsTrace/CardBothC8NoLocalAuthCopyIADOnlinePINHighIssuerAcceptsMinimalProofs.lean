import TamarinCorpus.examples.fm24_cardpayments.offlineAndOnlineAuthorized.models_n_proofs.C8_NoLocalAuth_CopyIAD_OnlinePIN_High
import TamarinTestsTrace.CardBothC8NoLocalAuthCopyIADOnlinePINHighIssuerAcceptsProofs

namespace C8_NoLocalAuth_CopyIAD_OnlinePIN_High
open Tamarin.Semantics

theorem issuer_accepts_minimal_proof : issuer_accepts_minimal := by
  intro tr adm θ ht tx built i premise
  exact issuer_accepts_proof tr adm θ ht tx built i premise.2

end C8_NoLocalAuth_CopyIAD_OnlinePIN_High
