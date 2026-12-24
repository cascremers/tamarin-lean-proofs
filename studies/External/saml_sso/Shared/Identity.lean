import External.saml_sso.Shared.Resource
import TamarinDyLean.ProtocolProofs.RegisteredBudget

namespace SAML_signed_norelaystate_weakid.Identity
open Tamarin.Semantics GroundExecution Envelope TLS

variable {tr : Trace FV PV E}
def Assigned (tr : Trace FV PV E) (agent id : Q) := ∃ t, tr.actionOccursAt (row "Agent_ID" [agent,id]) t

theorem assigned {r t σ} (fire : FiringAt T tr t r σ) (p : Fact TheoryTerm) (hp : p ∈ r.premises)
    (name : p.name = "ClientID") {agent id : Q} (fields : (p.inst E σ).args = [agent,id]) : Assigned tr agent id := by
  obtain ⟨ep,he,τ,u,_,before,eq⟩ := fire.origin p hp
  rw [name] at he
  change ep ∈ [(R[0],R[0].conclusions[4])] at he
  obtain rfl := List.mem_singleton.mp he
  have data := (congrArg (fun f : GFact FV PV E => f.args) eq).trans fields
  have event := before.action R[0].actions[2] (List.getElem_mem ..)
  change tr.actionOccursAt (row "Agent_ID" ((R[0].conclusions[4]).inst E τ).args) u at event
  exact ⟨u,data ▸ event⟩

theorem sameRegisteredID (adm : SamlClientSP.commonTheory.IsAdmissibleTrace tr) (agent : Value T.sig) {id id' : Q}
    (a : Assigned tr (cls agent.term) id) (b : Assigned tr (cls agent.term) id') : id = id' := by
  obtain ⟨t,a⟩ := a
  obtain ⟨u,b⟩ := b
  let names : GroundBindings T.sig := {}
  let θ : Valuation FV PV := ⟨names.subst,fun _ => 0⟩
  have once := adm.2 SAML_signed_norelaystate_weakid_ClientSP.Agent_Initializes_Once.deep
    (List.getElem_mem (l := SamlClientSP.commonTheory.restrictions) (n := 0) (by decide)) θ names.sorted agent.term agent.built
  have initA := Theory.coaction_prefix adm.1 "Agent_ID" "Initialize_Agent" 1 (by decide +kernel) a
  have initB := Theory.coaction_prefix adm.1 "Agent_ID" "Initialize_Agent" 1 (by decide +kernel) b
  obtain rfl : t = u := once t u ⟨initA,initB⟩
  have same := Theory.sameTimeAction adm.1 "Agent_ID" (by decide +kernel) rfl rfl a b
  exact Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[1]?) same)

theorem sameID (adm : T.IsAdmissibleTrace tr) (agent : Value T.sig) {id id' : Q}
    (a : Assigned tr (cls agent.term) id) (b : Assigned tr (cls agent.term) id') : id = id' :=
  sameRegisteredID (SamlClientSP.ofExecutables adm) agent a b

theorem sameAgent (valid : IsTrace T.sig T.protocolAndDeductionRules tr) {a b id : Q}
    (one : Assigned tr a id) (two : Assigned tr b id) : a = b := by
  obtain ⟨t,one⟩ := one
  obtain ⟨u,two⟩ := two
  obtain rfl : t = u := Theory.fresh_action_time valid (by decide +kernel) 1 1
    (by change (T.protocolAndDeductionRules ++ [freshRule]).all (·.freshArgument "Agent_ID" 1) = true; decide +kernel)
    (by change (T.protocolAndDeductionRules ++ [freshRule]).all (·.freshArgument "Agent_ID" 1) = true; decide +kernel)
    (x := id) rfl rfl one two
  have same := Theory.sameTimeAction valid "Agent_ID" (by decide +kernel) rfl rfl one two
  exact Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) same)

theorem authTime (adm : T.IsAdmissibleTrace tr) (idp : Value T.sig) {c c' req req' : Q} {t u : Rat}
    (a : tr.actionOccursAt (row "IdP_Client_Authentication" [cls idp.term,c,req]) t)
    (b : tr.actionOccursAt (row "IdP_Client_Authentication" [cls idp.term,c',req']) u) : t = u := by
  let names : GroundBindings T.sig := {}
  let θ : Valuation FV PV := ⟨names.subst,fun _ => 0⟩
  apply IndexedBudget.uniqueFromAction (T := T) [("IdP_State_1",0)] [("IdP_Client_Authentication",0)]
    "Start_IdP" (by decide +kernel) (by decide +kernel) adm.1 (cls idp.term) _ rfl rfl a b
  intro i j first second
  exact adm.2 SAML_signed_norelaystate_weakid_Executables.One_IdP_Session.deep
    (List.getElem_mem (l := T.restrictions) (n := 7) (by decide)) θ names.sorted idp.term idp.built i j ⟨first,second⟩

theorem clientTime (adm : T.IsAdmissibleTrace tr) (client : Value T.sig) {a b : GFact FV PV E}
    (na : a.name = "Client_Params") (nb : b.name = "Client_Params")
    (ia : a.args[0]? = some (cls client.term)) (ib : b.args[0]? = some (cls client.term)) {t u : Rat}
    (first : tr.actionOccursAt a t) (second : tr.actionOccursAt b u) : t = u := by
  let names : GroundBindings T.sig := {}
  let θ : Valuation FV PV := ⟨names.subst,fun _ => 0⟩
  apply IndexedBudget.uniqueFromAction (T := T) [("Client_State_1",0),("Client_State_2",0),("Client_State_3",0),
    ("Client_State_4",0)] [("Client_Params",0)] "Start_Client" (by decide +kernel) (by decide +kernel)
    adm.1 (cls client.term) _ _ _ first second
  · intro i j a b
    exact adm.2 SAML_signed_norelaystate_weakid_Executables.One_Client_Session.deep
      (List.getElem_mem (l := T.restrictions) (n := 5) (by decide)) θ names.sorted client.term client.built i j ⟨a,b⟩
  · simpa [IndexedBudget.field,na] using ia
  · simpa [IndexedBudget.field,nb] using ib

end SAML_signed_norelaystate_weakid.Identity
