import External._5g_eap_tls.pk_ausf_source.PrekeyNetwork

namespace «5G_EAP_TLS».Prekey.Context
open Tamarin.Semantics SealedMessages «5G_EAP_TLS».Channel «5G_EAP_TLS».SessionKeyBudget «5G_EAP_TLS».SessionKeyOrigin
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {ex : Exe} (C : Context ex)

theorem sessionSecret {a p b : M} (h : cls p = cls C.nonce) : C.term (prf a p b) = .secret := by
  change session (C.view (cls p)) = _
  rw [h]
  change session (C.term C.nonce) = _
  rw [C.nonceSecret]
  rfl

theorem derivedSecret {k n : M} (h : C.term k = .secret) : C.term (kdf k n) = .secret := by
  change derived (.pair (C.term k) (C.term n)) = _
  rw [h]
  rfl

theorem revealOfKnowledge (adm : T.IsAdmissibleTrace ex.trace) {x : M} {t}
    (secret : C.term x = .secret) (seen : ex.trace.actionOccursAt (row "K" [cls x]) t) :
    ∃ k, ex.trace.actionOccursAt (row "Reveal" [cls (pair (lit "UE") C.peer)]) ((k+1 : Nat) : Rat) := by
  classical
  apply Classical.byContradiction
  intro absent
  obtain ⟨ep,he,σ,i,fire,_,eq⟩ := Execution.fired_of_action C.valid seen
  change ep ∈ [((T.protocolAndDeductionRules ++ [freshRule])[37],(T.protocolAndDeductionRules ++ [freshRule])[37].actions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  let r := (T.protocolAndDeductionRules ++ [freshRule])[37]
  have clear := premisePublic C adm (bound := i) (fun k _ h => absent ⟨k,h⟩) fire (Nat.le_refl i)
    r.premises[0] (List.getElem_mem ..) rfl (congrArg (fun f : GFact FV PV E => f.args) eq)
  change (C.term x).Public at clear
  rw [secret] at clear
  exact clear

end «5G_EAP_TLS».Prekey.Context
