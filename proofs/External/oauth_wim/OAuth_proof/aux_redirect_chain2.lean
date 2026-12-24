import External.oauth_wim.OAuth_proof.RedirectBody
import TamarinDyLean.Replay.Kernel

namespace OAuth.aux_redirect_chain2
open Tamarin.Semantics Redirect

theorem proof : OAuth.aux_redirect_chain2 := by
  intro tr adm θ _ b _ n _ body _ dom _ i _ s _ o _ t event
  obtain ⟨orig,d,scheme,msg,q,seen,h⟩ := rootBody adm.1 event (cls b) (cls n) (cls body)
    ⟨cols "Continue_Redir" [0,3],.tail _ (.head _),rfl⟩ ⟨cols "Continue_Redir" [0,3,6],.tail _ (.head _),rfl⟩
  exact ⟨orig,orig.2,d,d.2,scheme,scheme.2,msg,msg.2,q,seen,h.imp Msg.cls_eq_iff.mp Msg.cls_eq_iff.mp⟩

#tamarin_check_axioms proof
end OAuth.aux_redirect_chain2
