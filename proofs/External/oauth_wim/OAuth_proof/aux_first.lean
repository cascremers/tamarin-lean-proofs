import External.oauth_wim.OAuth_proof.RedirectOrder
import TamarinDyLean.Replay.Kernel

namespace OAuth.aux_first
open Tamarin.Semantics Redirect

theorem proof : OAuth.aux_first := by
  intro tr adm θ _ b _ n _ req hr dom hd method hm i hi s hs o ho body hb outdom hod d' hd' x hx s' hs' p hp other hother l j k ⟨⟨r,a⟩,c⟩
  have root : Root tr (cls b) (cls n) ⟨i,hi⟩ l := ⟨⟨req,hr⟩,⟨dom,hd⟩,⟨method,hm⟩,r⟩
  have left : Hop tr (cls b) (cls n) ⟨i,hi⟩ ⟨o,ho⟩ j := ⟨⟨outdom,hod⟩,⟨s,hs⟩,⟨body,hb⟩,a⟩
  have right : Hop tr (cls b) (cls n) ⟨x,hx⟩ ⟨p,hp⟩ k := ⟨⟨d',hd'⟩,⟨s',hs'⟩,⟨other,hother⟩,c⟩
  rcases Std.lt_trichotomy j k with lt | eq | backwards
  · exact .inl lt
  · exact .inr eq
  · exact False.elim (Rat.not_lt.mpr (firstBefore adm.1 root left right) backwards)

#tamarin_check_axioms proof
end OAuth.aux_first
