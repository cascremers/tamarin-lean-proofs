import External.oauth_wim.OAuth_proof.RedirectOrder
import TamarinDyLean.Replay.Kernel

namespace OAuth.ordering_helper
open Tamarin.Semantics Redirect

theorem proof : OAuth.ordering_helper := by
  intro tr adm θ _ b _ d hd i hi n _ o ho body hb d' hd' x hx p hp other hother s hs s' hs' j k ⟨⟨a,c⟩,lt⟩
  have left : Hop tr (cls b) (cls n) ⟨i,hi⟩ ⟨o,ho⟩ j := ⟨⟨d,hd⟩,⟨s,hs⟩,⟨body,hb⟩,a⟩
  have right : Hop tr (cls b) (cls n) ⟨x,hx⟩ ⟨p,hp⟩ k := ⟨⟨d',hd'⟩,⟨s',hs'⟩,⟨other,hother⟩,c⟩
  rcases nextBefore adm.1 left right lt with eq | ⟨y,q,⟨dd,ss,bb,event⟩,before⟩
  · exact .inl (Msg.cls_eq_iff.mp eq)
  · exact .inr ⟨dd,dd.2,y,y.2,ss,ss.2,bb,bb.2,q,event,before⟩

#tamarin_check_axioms proof
end OAuth.ordering_helper
