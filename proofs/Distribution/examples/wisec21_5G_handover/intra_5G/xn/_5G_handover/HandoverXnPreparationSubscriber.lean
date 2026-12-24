import Distribution.examples.wisec21_5G_handover.intra_5G.xn._5G_handover.HandoverXnPreparationKeys

namespace «5G_xn_handover».KeySecurity
open Tamarin.Semantics GroundExecution CausalPredecessor
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

private def views : List TermProjection := [⟨"PDU_Session",false,[.arg 0,.arg 2]⟩]
private abbrev sources := [(R[7],R[7].conclusions[4]),(R[27],R[27].conclusions[2])]
private inductive Creator where | setup | switched
private def Creator.rule : Creator → Rule | .setup => R[7] | .switched => R[27]
private def Creator.id : Creator → Var | .setup => sid | .switched => var "PDU_SESSION_ID_new"
private abbrev Session (ex : Exe) (k sub : Q) := ∃ (l : Creator), ∃ i σ,
  Execution.Fired T ex i l.rule σ ∧ cls (σ l.id) = k ∧ cls (σ supi) = sub
private theorem record {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i r σ}
    (used : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises) {id sub}
    (selected : StateProvenance.key (KeyExpr.classAlgebra FV PV E) views (p.inst E σ) = some [id,sub]) : Session ex id sub := by
  obtain ⟨ep,found,τ,u,_,made,eq⟩ := StateProvenance.originIn views sources (by decide +kernel) valid used p mem selected
  simp only [sources,List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl|rfl
  all_goals have xs := Option.some.inj eq
  · exact ⟨.setup,u,τ,made,(List.cons.inj xs).1,(List.cons.inj (List.cons.inj xs).2).1⟩
  · exact ⟨.switched,u,τ,made,(List.cons.inj xs).1,(List.cons.inj (List.cons.inj xs).2).1⟩

/-- The receiving target's PDU record names the subscriber from this setup or
reset. Forwarding a record cannot change the subscriber for its allocated id. -/
theorem preparationSubscriber {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (e : Epoch ex)
    {i σ} (peer : Execution.Fired T ex i R[17] σ) (same : cls (e.subst sid) = cls (σ sid)) :
    cls (e.subst supi) = cls (σ supi) := by
  have one : Session ex (cls (e.subst sid)) (cls (e.subst supi)) := by
    obtain ⟨k,h,τ,u,start⟩ := e
    cases k
    · contradiction
    · exact ⟨.setup,u,τ,start,rfl,rfl⟩
    · exact record valid start R[34].premises[3] (List.getElem_mem ..) rfl
  have two : Session ex (cls (σ sid)) (cls (σ supi)) := record valid peer R[17].premises[0] (List.getElem_mem ..) rfl
  obtain ⟨l,u,τ,a,first,sub⟩ := one
  obtain ⟨n,v,ρ,b,last,user⟩ := two
  have slot (l : Creator) : Execution.freshSlot l.id ∈ l.rule.premises := by cases l <;> decide +kernel
  have eq := a.sameAllocation b valid clean (first.trans (same.trans last.symm))
    (List.mem_map_of_mem (f := Fact.inst E τ) (slot l)) (List.mem_map_of_mem (f := Fact.inst E ρ) (slot n))
  have raw := congrArg (fun g : GroundRuleInstance FV PV E => (g.conclusions.find? (fun p => p.name == "PDU_Session")).bind (fun p => p.args[2]?)) eq
  cases l <;> cases n <;> exact sub.symm.trans ((Option.some.inj raw).trans user)

end «5G_xn_handover».KeySecurity
