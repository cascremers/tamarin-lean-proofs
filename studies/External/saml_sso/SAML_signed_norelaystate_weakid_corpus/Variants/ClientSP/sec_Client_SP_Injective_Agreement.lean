import External.saml_sso.SAML_signed_norelaystate_weakid_corpus.Variants.ClientSP.ClientFinishUniqueness
import External.saml_sso.SAML_signed_norelaystate_weakid_corpus.Variants.ClientSP.ClientFinishEvidence

open SAML_signed_norelaystate_weakid

namespace SAML_signed_norelaystate_weakid_ClientSP.sec_Client_SP_Injective_Agreement
open Tamarin.Semantics GroundExecution Envelope TLS Identity ClientFinishEvidence

theorem proof : SAML_signed_norelaystate_weakid_ClientSP.sec_Client_SP_Injective_Agreement := by
  intro tr adm θ _ C hC S _ I hI cid _ csid _ url _ res _ ts _ t seen
  obtain ⟨ep,he,σ,σfire,actEq⟩ := T.firing_of_action adm.1 seen
  change ep ∈ [(R[28],R[28].actions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  replace actEq := congrArg (fun f : GFact FV PV E => f.args) actEq
  change [cls (σ ⟨"C",.pub⟩),cls (σ ⟨"SP",.pub⟩),cls (σ ⟨"IdP",.pub⟩),cls (σ ⟨"clientID",.fresh⟩),cls (σ ⟨"client_session_id",.fresh⟩),cls (.app "pair" [σ ⟨"res",.fresh⟩, .app "pair" [σ ⟨"url",.pub⟩, σ ⟨"ts_res",.fresh⟩]])] = [cls C,cls S,cls I,cls cid,cls csid,cls (pair res (pair url ts))] at actEq
  simp only [List.cons.injEq,and_true] at actEq
  by_cases badSP : Comp (tr := tr) (cls S)
  · exact .inl (.inr badSP)
  rcases finishOnClientSP adm σfire with bad | ⟨bad,registered⟩ | ⟨τ,u,τfire,sp,idp,idEq,resEq,urlEq,tsEq⟩
  · rw [actEq.2.1] at bad
    exact .inl (.inr bad)
  · rw [actEq.2.2.1] at bad
    rw [actEq.2.1,actEq.2.2.1] at registered
    obtain ⟨q,hq⟩ := bad
    obtain ⟨v,hv⟩ := registered
    exact .inr ⟨I,hI,q,v,hq,hv⟩
  · have resF := subEq actEq.2.2.2.2.2 [0] (x := σ ⟨"res",.fresh⟩) (y := res) rfl rfl
    have urlF := subEq actEq.2.2.2.2.2 [1,0] (x := σ ⟨"url",.pub⟩) (y := url) rfl rfl
    have tsF := subEq actEq.2.2.2.2.2 [1,1] (x := σ ⟨"ts_res",.fresh⟩) (y := ts) rfl rfl
    have dataEq : cls (pair (τ ⟨"res",.fresh⟩) (pair (τ ⟨"url",.pub⟩) (τ ⟨"ts_res",.fresh⟩))) = cls (pair res (pair url ts)) :=
      pairClassCong (resEq.trans resF) (pairClassCong (urlEq.trans urlF) (tsEq.trans tsF))
    have peer := τfire.action R[20].actions[0] (List.getElem_mem ..)
    change tr.actionOccursAt (row "SP_Params_Client" [cls (τ ⟨"SP",.pub⟩),cls (τ ⟨"IdP",.pub⟩),cls (τ ⟨"clientID",.fresh⟩),cls (.app "pair" [τ ⟨"res",.fresh⟩, .app "pair" [τ ⟨"url",.pub⟩, τ ⟨"ts_res",.fresh⟩]]),cls (τ ⟨"id_authnrequest",.fresh⟩)]) _ at peer
    rw [sp,actEq.2.1,idp,actEq.2.2.1,idEq,actEq.2.2.2.1,dataEq] at peer
    refine Or.inl (Or.inl ⟨u,τ ⟨"id_authnrequest",.fresh⟩,T.built_term (by intro h; contradiction) τfire.sorted (.var ⟨"id_authnrequest",.fresh⟩) (by decide +kernel),peer,?_⟩)
    rintro ⟨csid2,_,I2,_,u2,peer2,different⟩
    apply different
    obtain ⟨ep,mem,w,wfire,eq⟩ := T.firing_of_action adm.1 peer2
    change ep ∈ [(R[28],R[28].actions[1])] at mem
    obtain rfl := List.mem_singleton.mp mem
    have srv : cls (w ⟨"SP",.pub⟩) = cls S :=
      Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[1]?) eq)
    have data := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[5]?) eq)
    have stamp := subEq data [1,1] (x := w ⟨"ts_res",.fresh⟩) (y := ts) rfl rfl
    exact ClientFinishUniqueness.time adm.1 σfire wfire (actEq.2.1 ▸ badSP)
      (actEq.2.1.trans srv.symm) (tsF.trans stamp.symm)

#tamarin_check_axioms proof
end SAML_signed_norelaystate_weakid_ClientSP.sec_Client_SP_Injective_Agreement
