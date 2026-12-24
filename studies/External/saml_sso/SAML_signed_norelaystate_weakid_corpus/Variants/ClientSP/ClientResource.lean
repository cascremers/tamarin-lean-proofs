import External.saml_sso.SAML_signed_norelaystate_weakid_corpus.Variants.ClientSP.ClientFinishEvidence

namespace SAML_signed_norelaystate_weakid.ClientResource
open Tamarin.Semantics GroundExecution Envelope TLS Identity Resource
variable {tr : Trace FV PV E}

theorem originOnClientSP (adm : SamlClientSP.commonTheory.IsAdmissibleTrace tr) {t u σ τ}
    (σfire : FiringAt T tr t R[28] σ) (τfire : FiringAt T tr u R[20] τ)
    (idEq : cls (τ ⟨"clientID",.fresh⟩) = cls (σ ⟨"clientID",.fresh⟩)) : ∃ v, tr.actionOccursAt
      (row "Register_Resource_at_SP" [cls (σ ⟨"C",.pub⟩),cls (τ ⟨"SP",.pub⟩),cls (τ ⟨"clientID",.fresh⟩),cls (τ ⟨"res",.fresh⟩),cls (τ ⟨"url",.pub⟩)]) v := by
  have terminal := assigned σfire R[28].premises[2] (List.getElem_mem ..) rfl rfl
  change Assigned tr (cls (σ ⟨"C",.pub⟩)) (cls (σ ⟨"clientID",.fresh⟩)) at terminal
  obtain ⟨ep,he,x,v,_,xfire,eq⟩ := τfire.origin R[20].premises[2] (List.getElem_mem ..)
  change ep ∈ [(R[8],R[8].conclusions[0]),(R[9],R[9].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  all_goals
    replace eq := congrArg (fun f : GFact FV PV E => f.args) eq
    change [cls (x ⟨"SP",.pub⟩),cls (x ⟨"clientID",.fresh⟩),cls (x ⟨"url",.pub⟩),cls (x ⟨"res",.fresh⟩)] = [cls (τ ⟨"SP",.pub⟩),cls (τ ⟨"clientID",.fresh⟩),cls (τ ⟨"url",.pub⟩),cls (τ ⟨"res",.fresh⟩)] at eq
    simp only [List.cons.injEq,and_true] at eq
  · have owner := assigned xfire R[8].premises[2] (List.getElem_mem ..) rfl rfl
    change Assigned tr (cls (x ⟨"C",.pub⟩)) (cls (x ⟨"clientID",.fresh⟩)) at owner
    rw [eq.2.1,idEq] at owner
    have agent := sameAgent adm.1 owner terminal
    have reg := xfire.action R[8].actions[0] (List.getElem_mem ..)
    change tr.actionOccursAt (row "Register_Resource_at_SP" [cls (x ⟨"C",.pub⟩),cls (x ⟨"SP",.pub⟩),cls (x ⟨"clientID",.fresh⟩),cls (x ⟨"res",.fresh⟩),cls (x ⟨"url",.pub⟩)]) _ at reg
    rw [agent,eq.1,eq.2.1,eq.2.2.2,eq.2.2.1] at reg
    exact ⟨v,reg⟩
  · have owner := assigned xfire R[9].premises[2] (List.getElem_mem ..) rfl rfl
    change Assigned tr (cls (x ⟨"C",.pub⟩)) (cls (x ⟨"clientID",.fresh⟩)) at owner
    rw [eq.2.1,idEq] at owner
    have agent := sameAgent adm.1 owner terminal
    have bad := compromised xfire R[9].premises[0] (List.getElem_mem ..) rfl rfl
    change Comp (tr := tr) (cls (x ⟨"C",.pub⟩)) at bad
    rw [agent] at bad
    obtain ⟨ep,he,w,wTime,wLt,wfire,wEq⟩ := σfire.origin R[28].premises[0] (List.getElem_mem ..)
    change ep ∈ [(R[27],R[27].conclusions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    replace wEq := congrArg (fun f : GFact FV PV E => f.args) wEq
    change [cls (w ⟨"C",.pub⟩),cls (w ⟨"SP",.pub⟩),cls (w ⟨"IdP",.pub⟩),cls (w ⟨"client_session_id",.fresh⟩),cls (w ⟨"tls_session_id_C_SP",.fresh⟩)] = [cls (σ ⟨"C",.pub⟩),cls (σ ⟨"SP",.pub⟩),cls (σ ⟨"IdP",.pub⟩),cls (σ ⟨"client_session_id",.fresh⟩),cls (σ ⟨"tls_session_id_C_SP",.fresh⟩)] at wEq
    simp only [List.cons.injEq,and_true] at wEq
    exact False.elim (redirectHonest adm wfire (wEq.1.symm ▸ bad))

theorem origin (adm : T.IsAdmissibleTrace tr) {t u σ τ}
    (σfire : FiringAt T tr t R[28] σ) (τfire : FiringAt T tr u R[20] τ)
    (idEq : cls (τ ⟨"clientID",.fresh⟩) = cls (σ ⟨"clientID",.fresh⟩)) : ∃ v, tr.actionOccursAt
      (row "Register_Resource_at_SP" [cls (σ ⟨"C",.pub⟩),cls (τ ⟨"SP",.pub⟩),cls (τ ⟨"clientID",.fresh⟩),cls (τ ⟨"res",.fresh⟩),cls (τ ⟨"url",.pub⟩)]) v :=
  originOnClientSP (SamlClientSP.ofExecutables adm) σfire τfire idEq

end SAML_signed_norelaystate_weakid.ClientResource
