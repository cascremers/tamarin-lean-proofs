import External.oauth_wim.OAuth_proof.RedirectBody
import TamarinDyLean.Replay.Kernel

namespace OAuth.aux_redirect_chain
open Tamarin.Semantics Redirect

theorem proof : OAuth.aux_redirect_chain := by
  intro tr adm θ _ b _ n _ body _ dom _ t event
  obtain ⟨orig,d,scheme,msg,q,seen,h⟩ := rootBody adm.1 event (cls b) (cls n) (cls body)
    ⟨cols "Send_redirnonce" [0,1],.head _,rfl⟩ ⟨cols "Send_redirnonce" [0,1,2],.head _,rfl⟩
  exact ⟨orig,orig.2,d,d.2,scheme,scheme.2,msg,msg.2,q,seen,h.imp Msg.cls_eq_iff.mp Msg.cls_eq_iff.mp⟩

#tamarin_check_axioms proof
end OAuth.aux_redirect_chain
