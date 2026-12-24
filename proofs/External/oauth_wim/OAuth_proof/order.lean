import External.oauth_wim.OAuth_proof.RedirectOrder
import TamarinDyLean.Replay.Kernel

namespace OAuth.order
open Tamarin.Semantics Redirect

theorem proof : OAuth.order := by
  intro tr adm θ _ b _ n _ d hd other hother d' hd' i hi o ho p hp body hb s hs s' hs' j k ⟨a,c⟩
  have left : Hop tr (cls b) (cls n) ⟨i,hi⟩ ⟨o,ho⟩ j := ⟨⟨d,hd⟩,⟨s,hs⟩,⟨body,hb⟩,a⟩
  have right : Hop tr (cls b) (cls n) ⟨o,ho⟩ ⟨p,hp⟩ k := ⟨⟨d',hd'⟩,⟨s',hs'⟩,⟨other,hother⟩,c⟩
  rintro ⟨_,_,_,_,_,_,_,_,_,_,l,⟨_,kl⟩,lj⟩
  exact Rat.lt_irrefl (Std.lt_trans (linkedBefore adm.1 left right) (Std.lt_trans kl lj))

#tamarin_check_axioms proof
end OAuth.order
