import External.oauth_wim.OAuth_proof.Methods
import TamarinDyLean.Replay.Kernel

namespace OAuth.aux_303_clears_next
open Tamarin.Semantics Redirect

theorem proof : OAuth.aux_303_clears_next := by
  intro tr adm θ _ b _ n _ d hd other _ d' _ i hi o ho body hb s' _ p _ j k ⟨a,c⟩
  rcases (responseStatus adm a).2 rfl with cleared | compromised
  · rcases stepBody (d := ⟨d,hd⟩) (i := ⟨i,hi⟩) (s := ⟨lit "303",by constructor⟩)
        (o := ⟨o,ho⟩) (body := ⟨body,hb⟩) adm.1 a c with eq | empty
    · exact .inl (Msg.cls_eq_iff.mp (eq.trans cleared))
    · exact .inl (Msg.cls_eq_iff.mp empty)
  · exact .inr compromised

#tamarin_check_axioms proof
end OAuth.aux_303_clears_next
