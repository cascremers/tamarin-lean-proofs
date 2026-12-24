import External.oauth_wim.OAuth_proof.RedirectBody
import TamarinDyLean.Replay.Kernel

namespace OAuth.single_iter_body
open Tamarin.Semantics Redirect

theorem proof : OAuth.single_iter_body := by
  intro tr adm θ _ b _ n _ d hd other _ d' _ i hi o ho p _ body hb s hs s' _ j k ⟨a,c⟩
  exact (stepBody (d := ⟨d,hd⟩) (i := ⟨i,hi⟩) (s := ⟨s,hs⟩) (o := ⟨o,ho⟩)
    (body := ⟨body,hb⟩) adm.1 a c).imp Msg.cls_eq_iff.mp Msg.cls_eq_iff.mp

#tamarin_check_axioms proof
end OAuth.single_iter_body
