import External.oauth_wim.OAuth_proof.Methods
import TamarinDyLean.Replay.Kernel

namespace OAuth.«303_clears_body_redirs»
open Tamarin.Semantics Redirect

theorem proof : OAuth.«303_clears_body_redirs» := by
  intro tr adm θ _ b _ n _ d hd other hother d' hd' i hi o ho x hx y hy body hb s hs j k ⟨⟨a,c⟩,lt⟩
  rcases (responseStatus adm a).2 rfl with cleared | compromised
  · exact .inl (Msg.cls_eq_iff.mp (emptyAfter (d := ⟨d,hd⟩) (i := ⟨i,hi⟩) (s := ⟨lit "303",.pub _⟩)
      (o := ⟨o,ho⟩) (body := ⟨body,hb⟩) (d' := ⟨d',hd'⟩) (j := ⟨x,hx⟩) (s' := ⟨s,hs⟩)
      (p := ⟨y,hy⟩) (other := ⟨other,hother⟩) adm.1 a c cleared lt))
  · exact .inr compromised

#tamarin_check_axioms proof
end OAuth.«303_clears_body_redirs»
