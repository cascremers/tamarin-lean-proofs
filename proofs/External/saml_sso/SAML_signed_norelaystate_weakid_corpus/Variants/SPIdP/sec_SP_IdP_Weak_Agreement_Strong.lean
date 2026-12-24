import External.saml_sso.Shared.Agreement

open SAML_signed_norelaystate_weakid

namespace SAML_signed_norelaystate_weakid_SPIdP.sec_SP_IdP_Weak_Agreement_Strong
open Tamarin.Semantics GroundExecution Envelope TLS Agreement

theorem proof : SAML_signed_norelaystate_weakid_SPIdP.sec_SP_IdP_Weak_Agreement_Strong := by
  intro tr adm θ sorted S hS I hI cid hc ida ha mh hm idr hd t seen
  obtain ⟨ep,he,σ,σfire,actEq⟩ := T.firing_of_action adm.1 seen
  change ep ∈ [(R[20],R[20].actions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  replace actEq := congrArg (fun f : GFact FV PV E => f.args) actEq
  change [cls (σ ⟨"SP",.pub⟩),cls (σ ⟨"IdP",.pub⟩),cls (σ ⟨"clientID",.fresh⟩),cls (σ ⟨"id_authnrequest",.fresh⟩),cls (σ ⟨"messageHandle",.fresh⟩),cls (σ ⟨"id_artifactresolve",.fresh⟩)] = [cls S,cls I,cls cid,cls ida,cls mh,cls idr] at actEq
  simp only [List.cons.injEq,and_true] at actEq
  rcases artifactResponse adm.1 σfire with corrupt | ⟨τ,u,lt,τfire,eqI,eqS,eqC,eqA,eqD,eqTLS,eqSecret⟩
  · obtain ⟨v,comp⟩ := corrupt
    rw [actEq.2.1] at comp
    exact Or.inr ⟨v,comp⟩
  · have event := τfire.action R[23].actions[1] (List.getElem_mem ..)
    change tr.actionOccursAt (row "IdP_Params" [cls (τ ⟨"IdP",.pub⟩),cls (τ ⟨"SP",.pub⟩),cls (τ ⟨"clientID",.fresh⟩),cls (τ ⟨"id_authnrequest",.fresh⟩),cls (τ ⟨"messageHandle",.fresh⟩),cls (τ ⟨"id_artifactresolve",.fresh⟩)]) _ at event
    left
    refine ⟨τ ⟨"SP",.pub⟩, T.built_term (by intro h; contradiction) τfire.sorted (.var ⟨"SP",.pub⟩) (by decide +kernel), τ ⟨"id_authnrequest",.fresh⟩, T.built_term (by intro h; contradiction) τfire.sorted (.var ⟨"id_authnrequest",.fresh⟩) (by decide +kernel), τ ⟨"messageHandle",.fresh⟩, T.built_term (by intro h; contradiction) τfire.sorted (.var ⟨"messageHandle",.fresh⟩) (by decide +kernel), τ ⟨"id_artifactresolve",.fresh⟩, T.built_term (by intro h; contradiction) τfire.sorted (.var ⟨"id_artifactresolve",.fresh⟩) (by decide +kernel),u,?_⟩
    rw [eqI,actEq.2.1,eqC,actEq.2.2.1] at event
    exact event

#tamarin_check_axioms proof
end SAML_signed_norelaystate_weakid_SPIdP.sec_SP_IdP_Weak_Agreement_Strong
