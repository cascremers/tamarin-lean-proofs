import External.saml_sso.Shared.TLS
import TamarinDyLean.ProtocolProofs.ExposureFlow
import TamarinDyLean.ProtocolProofs.DistinctAllocations

namespace SAML_signed_norelaystate_weakid.SigningKeys
open Tamarin.Semantics GroundExecution Envelope TLS Exposure
variable {tr : Trace FV PV E}
abbrev rules := T.protocolAndDeductionRules ++ [freshRule]
def Key (tr : Trace FV PV E) (agent key : Q) := ∃ t, tr.actionOccursAt (row "Agent_Key" [agent,key]) t

theorem issued {t r σ} (fire : FiringAt T tr t r σ) (p : Fact TheoryTerm) (hp : p ∈ r.premises)
    (name : p.name = "Ltk") {agent key : Q} (fields : (p.inst E σ).args = [agent,key]) : Key tr agent key := by
  obtain ⟨ep,he,τ,u,_,before,eq⟩ := fire.origin p hp
  rw [name] at he
  change ep ∈ [(R[0],R[0].conclusions[3])] at he
  obtain rfl := List.mem_singleton.mp he
  have data := (congrArg (fun f : GFact FV PV E => f.args) eq).trans fields
  have event := before.action R[0].actions[1] (List.getElem_mem ..)
  change tr.actionOccursAt (row "Agent_Key" ((R[0].conclusions[3]).inst E τ).args) u at event
  exact ⟨u,data ▸ event⟩

private def cols : Columns := [("Agent_Compromised",[0]), ("Agent_Initialized",[0]), ("ClientID",[0, 1]), ("Client_Has_Resource",[0, 1, 2, 3]), ("Client_Initialized",[0]), ("Client_Registered_at_IdP",[0, 1, 2]), ("Client_State_1",[0, 1, 2, 3]), ("Client_State_2",[0, 1, 2, 3, 4]), ("Client_State_3",[0, 1, 2, 3, 4]), ("Client_State_4",[0, 1, 2, 3, 4]), ("IdP_Initialized",[0]), ("IdP_State_1",[0, 1, 2, 3]), ("IdP_State_2",[0, 1, 2, 3]), ("In",[0]), ("Is_Agent",[0]), ("Is_Registered",[0, 1]), ("Is_Resource",[0, 1]), ("K",[0]), ("Ltk",[0]), ("New_Client_TLS_Session",[0, 1, 2]), ("New_Id",[0]), ("New_Server_TLS_Session",[0, 1]), ("Out",[0]), ("Pk",[0, 1]), ("SP_Initialized",[0]), ("SP_State_1",[0, 1, 2, 3]), ("SP_State_2",[0, 1, 2, 3, 4, 5, 6]), ("St_Adversary_Client_TLS_Session",[0])]
private def extra (r : Rule) (v : Var) := independent "Agent_Key" r v ||
  (r.name == R[0].name && v == ⟨"clientID",.fresh⟩) || (r.name == R[1].name && v == ⟨"ltk",.fresh⟩)

private theorem separate (valid : IsTrace T.sig T.protocolAndDeductionRules tr) {tag : Nat} {agent : Q} {t₀ : Rat}
    (made : tr.actionOccursAt (row "Agent_Key" [agent,cls (.fresh tag)]) t₀) (honest : ¬ Comp (tr := tr) agent)
    {t r σ} (fire : FiringAt T tr t r σ) (mem : r ∈ rules) (v : Var) (h : extra r v = true) :
    env tag σ v = clear := by
  simp only [extra,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  rcases h with (ind | ⟨name,rfl⟩) | ⟨name,rfl⟩
  · exact independent_clear fire (by decide +kernel) (f := row "Agent_Key" [agent,cls (.fresh tag)]) (k := 1)
      (by change rules.all (·.freshArgument "Agent_Key" 1) = true; decide +kernel) rfl made ind
  · have hm : r ∈ rules.filter (·.name == R[0].name) := List.mem_filter.mpr ⟨mem,beq_iff_eq.mpr name⟩
    change r ∈ [R[0]] at hm
    obtain rfl := List.mem_singleton.mp hm
    apply clear_of_separate_fresh fire ⟨"clientID",.fresh⟩ rfl tag
    intro eq
    exact Theory.distinct_allocations (f := R[0].actions[2].inst E σ) (h := row "Agent_Key" [agent,cls (.fresh tag)])
      valid (by decide +kernel) "Agent_ID" "Agent_Key" 1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      rfl rfl (by exact congrArg some eq) rfl (fire.action R[0].actions[2] (List.getElem_mem ..)) made
  · have hm : r ∈ rules.filter (·.name == R[1].name) := List.mem_filter.mpr ⟨mem,beq_iff_eq.mpr name⟩
    change r ∈ [R[1]] at hm
    obtain rfl := List.mem_singleton.mp hm
    apply clear_of_separate_fresh fire ⟨"ltk",.fresh⟩ rfl tag
    intro eq
    obtain ⟨u,here⟩ := issued fire R[1].premises[1] (List.getElem_mem ..) rfl rfl
    change tr.actionOccursAt (row "Agent_Key" [cls (σ ⟨"Agent",.pub⟩),cls (σ ⟨"ltk",.fresh⟩)]) u at here
    change cls (σ ⟨"ltk",.fresh⟩) = cls (.fresh tag) at eq
    rw [eq] at here
    obtain rfl : u = t₀ := Theory.fresh_action_time valid (by decide +kernel) 1 1
      (by change rules.all (·.freshArgument "Agent_Key" 1) = true; decide +kernel)
      (by change rules.all (·.freshArgument "Agent_Key" 1) = true; decide +kernel)
      (x := cls (.fresh tag)) rfl rfl here made
    have same := Theory.sameTimeAction valid "Agent_Key" (by decide +kernel) rfl rfl here made
    have owner : cls (σ ⟨"Agent",.pub⟩) = agent := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) same)
    have bad := fire.action R[1].actions[0] (List.getElem_mem ..)
    change tr.actionOccursAt (row "Compromise_Agent" [cls (σ ⟨"Agent",.pub⟩)]) t at bad
    exact honest ⟨t,owner ▸ bad⟩

theorem notKnowledgePremise (valid : IsTrace T.sig T.protocolAndDeductionRules tr) {agent key : Q}
    (issuedKey : Key tr agent key) (honest : ¬ Comp (tr := tr) agent) {t r σ}
    (fire : FiringAt T tr t r σ) (p : Fact TheoryTerm) (hp : p ∈ r.premises) (name : p.name = "K")
    (args : (p.inst E σ).args = [key]) : False := by
  obtain ⟨t₀,made⟩ := issuedKey
  obtain ⟨ep,he,τ,origin,same⟩ := T.firing_of_action valid made
  change ep ∈ [(R[0],R[0].actions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨tag,fresh⟩ := origin.sorted (⟨"ltk",.fresh⟩ : Var)
  change τ ⟨"ltk",.fresh⟩ = .fresh tag at fresh
  have k : cls (τ ⟨"ltk",.fresh⟩) = key := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[1]?) same)
  rw [fresh] at k
  subst key
  let ok := Exposure.respects (E := E) (by decide +kernel) tag
  have safe := safePremiseUsing ok cols extra (by decide +kernel) (fun f m => separate valid made honest f m) fire p hp
  have hn : (p.inst E σ).name = "K" := name
  have knows : cols.lookup "K" = some [0] := by decide
  have good := safe (cls (.fresh tag)) (by simp [select,hn,args,knows])
  have bit := congrFun good []
  change decide (tag = tag) = false at bit
  simp at bit

end SAML_signed_norelaystate_weakid.SigningKeys
