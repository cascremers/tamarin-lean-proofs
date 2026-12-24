import External.oauth_wim.OAuth_proof.Redirect
import TamarinDyLean.Replay.Kernel

namespace OAuth.redir_loops_beginning_ordering
open Tamarin.Semantics Redirect

theorem proof : OAuth.redir_loops_beginning_ordering := by
  intro tr adm θ _ b _ d hd i hi n _ s hs o ho body hb t event
  have hop : Hop tr (cls b) (cls n) ⟨i,hi⟩ ⟨o,ho⟩ t :=
    ⟨⟨d,hd⟩,⟨s,hs⟩,⟨body,hb⟩,event⟩
  rcases beginning adm.1 hop with ⟨x,y,k,l,⟨req,dom,method,h⟩,⟨next,status,payload,hc⟩,lt⟩ | ⟨q,payload,dom,scheme,h⟩
  · exact .inl ⟨method,method.2,req,req.2,dom,dom.2,next,next.2,x,x.2,y,y.2,status,status.2,payload,payload.2,k,l,⟨h,hc⟩,lt⟩
  · exact .inr ⟨scheme,scheme.2,payload,payload.2,dom,dom.2,q,h⟩

#tamarin_check_axioms proof
end OAuth.redir_loops_beginning_ordering
