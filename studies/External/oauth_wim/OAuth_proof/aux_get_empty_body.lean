import External.oauth_wim.OAuth_proof.Methods
import TamarinDyLean.Replay.Kernel

namespace OAuth.aux_get_empty_body
open Tamarin.Semantics Redirect

theorem proof : OAuth.aux_get_empty_body := by
  intro tr adm θ _ b _ m _ body _ t ⟨sent,method⟩
  exact (sentMethod adm sent (method.imp Msg.cls_eq_iff.mpr Msg.cls_eq_iff.mpr)).imp Msg.cls_eq_iff.mp id

#tamarin_check_axioms proof
end OAuth.aux_get_empty_body
