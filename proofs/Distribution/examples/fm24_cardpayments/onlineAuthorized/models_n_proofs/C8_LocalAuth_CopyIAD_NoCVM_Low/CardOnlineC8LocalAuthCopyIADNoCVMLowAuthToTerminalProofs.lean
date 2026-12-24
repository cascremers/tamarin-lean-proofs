import Distribution.examples.fm24_cardpayments.onlineAuthorized.models_n_proofs.C8_LocalAuth_CopyIAD_NoCVM_Low.ReplayModel
import Distribution.examples.fm24_cardpayments.Shared.Terminal.CardTerminalInjectivity

namespace C8_LocalAuth_CopyIAD_NoCVM_Low
open Tamarin.Semantics

theorem auth_to_terminal_proof : auth_to_terminal := by
  intro tr adm θ ht bank _ peer _ role _ t _ u commit
  obtain ⟨ex,ok,rfl⟩ := adm.1
  rcases CardAuthentication.terminalCorrespondence ok adm θ ht (by decide +kernel) commit with run | leaked
  · exact Or.inl ⟨run,fun ⟨b,_,p,_,v,other,ne⟩ => ne (CardAuthentication.terminalTime ok adm θ ht (by decide +kernel) other commit)⟩
  · exact Or.inr leaked

end C8_LocalAuth_CopyIAD_NoCVM_Low
