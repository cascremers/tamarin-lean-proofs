import External.oauth_wim.OAuth_proof.RedirectOrder
import TamarinDyLean.Replay.Kernel

namespace OAuth.linearize
open Tamarin.Semantics Redirect

theorem proof : OAuth.linearize := by
  intro tr adm θ _ b _ n _ d hd other hother d' hd' i hi o ho p hp body hb s hs s' hs' j k d'' hd'' x hx y hy ss hss bb hbb l ⟨⟨⟨⟨a,c⟩,e⟩,hj⟩,hk⟩
  have left : Hop tr (cls b) (cls n) ⟨i,hi⟩ ⟨o,ho⟩ j := ⟨⟨d,hd⟩,⟨s,hs⟩,⟨body,hb⟩,a⟩
  have right : Hop tr (cls b) (cls n) ⟨o,ho⟩ ⟨p,hp⟩ k := ⟨⟨d',hd'⟩,⟨s',hs'⟩,⟨other,hother⟩,c⟩
  have third : Hop tr (cls b) (cls n) ⟨x,hx⟩ ⟨y,hy⟩ l := ⟨⟨d'',hd''⟩,⟨ss,hss⟩,⟨bb,hbb⟩,e⟩
  exact outsideLink adm.1 left right third hj hk

#tamarin_check_axioms proof
end OAuth.linearize
