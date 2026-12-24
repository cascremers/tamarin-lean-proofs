import External.saml_sso.SAML_signed_norelaystate_weakid_corpus.Variants.ClientSP.ClientTimestamp

open SAML_signed_norelaystate_weakid

namespace SAML_signed_norelaystate_weakid_ClientSP.sec_Client_Resource_Secrecy_Strong
open Tamarin.Semantics GroundExecution Envelope TLS

theorem proof : SAML_signed_norelaystate_weakid_ClientSP.sec_Client_Resource_Secrecy_Strong := by
  intro tr adm θ _ C _ S _ I _ cid _ csid _ url _ res _ ts _ t seen
  obtain ⟨ep,he,σ,σfire,actEq⟩ := T.firing_of_action adm.1 seen
  change ep ∈ [(R[28],R[28].actions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  replace actEq := congrArg (fun f : GFact FV PV E => f.args) actEq
  change [cls (σ ⟨"C",.pub⟩),cls (σ ⟨"SP",.pub⟩),cls (σ ⟨"IdP",.pub⟩),cls (σ ⟨"clientID",.fresh⟩),cls (σ ⟨"client_session_id",.fresh⟩),cls (.app "pair" [σ ⟨"res",.fresh⟩, .app "pair" [σ ⟨"url",.pub⟩, σ ⟨"ts_res",.fresh⟩]])] = [cls C,cls S,cls I,cls cid,cls csid,cls (pair res (pair url ts))] at actEq
  simp only [List.cons.injEq,and_true] at actEq
  by_cases corrupt : Comp (tr := tr) (cls (σ ⟨"SP",.pub⟩))
  · rw [actEq.2.1] at corrupt
    exact .inl (.inr corrupt)
  · apply Or.inl (Or.inl ?_)
    rintro ⟨u,known⟩
    have timestamp := subEq actEq.2.2.2.2.2 [1,1] (x := σ ⟨"ts_res",.fresh⟩) (y := ts) rfl rfl
    change tr.actionOccursAt (row "K" [cls ts]) u at known
    rw [← timestamp] at known
    exact Resource.clientTimestamp adm σfire corrupt known

#tamarin_check_axioms proof
end SAML_signed_norelaystate_weakid_ClientSP.sec_Client_Resource_Secrecy_Strong
