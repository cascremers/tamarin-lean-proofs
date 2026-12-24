import External.oauth_wim.OAuth_proof.Redirect
import TamarinDyLean.Replay.Kernel

namespace OAuth.redir_loops
open Tamarin.Semantics Redirect

theorem proof : OAuth.redir_loops := by
  intro tr adm θ _ b _ d hd i hi n _ s hs o ho body hb t event
  have hop : Hop tr (cls b) (cls n) ⟨i,hi⟩ ⟨o,ho⟩ t :=
    ⟨⟨d,hd⟩,⟨s,hs⟩,⟨body,hb⟩,event⟩
  rcases parent adm.1 hop with ⟨x,q,⟨dom,status,payload,h⟩,_⟩ | ⟨q,⟨payload,dom,scheme,h⟩,_⟩
  · exact .inl ⟨dom,dom.2,x,x.2,status,status.2,payload,payload.2,q,h⟩
  · exact .inr ⟨scheme,scheme.2,payload,payload.2,dom,dom.2,q,h⟩

#tamarin_check_axioms proof
end OAuth.redir_loops
