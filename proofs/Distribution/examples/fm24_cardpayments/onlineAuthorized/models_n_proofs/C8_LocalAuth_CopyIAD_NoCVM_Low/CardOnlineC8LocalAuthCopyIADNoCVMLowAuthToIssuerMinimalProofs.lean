import Distribution.examples.fm24_cardpayments.onlineAuthorized.models_n_proofs.C8_LocalAuth_CopyIAD_NoCVM_Low.ReplayModel
import Distribution.examples.fm24_cardpayments.Shared.Issuer.CardIssuerCommitOrigin

namespace C8_LocalAuth_CopyIAD_NoCVM_Low
open Tamarin.Semantics

theorem auth_to_issuer_minimal_proof : auth_to_issuer_minimal := by
  intro tr adm θ ht bank _ peer _ role _ t _ u premise
  obtain ⟨ex,ok,rfl⟩ := adm.1
  rcases CardAuthentication.commitCorrespondence ok adm θ ht premise.2 with ⟨j,run,_⟩ | leaked
  · exact Or.inl ⟨j,run⟩
  · exact Or.inr leaked

end C8_LocalAuth_CopyIAD_NoCVM_Low
