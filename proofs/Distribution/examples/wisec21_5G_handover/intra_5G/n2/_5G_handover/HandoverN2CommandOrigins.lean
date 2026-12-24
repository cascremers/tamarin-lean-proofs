import Distribution.examples.wisec21_5G_handover.intra_5G.n2._5G_handover.HandoverN2CoreAgreementProofs

namespace «5G_n2_handover».Amf
open Tamarin.Semantics GroundExecution Seaf Subscriber
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

abbrev sran := var "SRAN_ID"
def Basis.serving {ex} (e : Basis ex) := e.subst (match e.epoch with | .initial => sran | .reset => tran)
private def radioState (g : GroundRuleInstance FV PV E) := g.conclusions[5]?.bind (fun f => f.args[0]?)
private def sessionId (g : GroundRuleInstance FV PV E) := g.conclusions[5]?.bind (fun f => f.args[2]?)

theorem basisAgreement {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {a b : Basis ex}
    (seed : cls (a.subst key) = cls (b.subst key)) :
    cls a.serving = cls b.serving ∧ cls (a.subst sid) = cls (b.subst sid) := by
  obtain ⟨k,σ,i,left⟩ := a
  obtain ⟨n,τ,j,right⟩ := b
  have eq := left.sameAllocation right valid clean seed
    (List.mem_map_of_mem (f := Fact.inst E σ) (List.mem_of_getElem? (atSlot k)))
    (List.mem_map_of_mem (f := Fact.inst E τ) (List.mem_of_getElem? (atSlot n)))
  cases k <;> cases n <;> exact ⟨Option.some.inj (congrArg radioState eq),Option.some.inj (congrArg sessionId eq)⟩

/-- A new session identifier funds a single start of a serving RAN. At reset,
the identifier comes from the previous core handover's target session. -/
theorem sessionBasis {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {a b : Basis ex}
    (same : cls (a.subst sid) = cls (b.subst sid)) : cls (a.subst key) = cls (b.subst key) := by
  let states : IndexedBudget.Fields := [("St_2_CN",8),("St_3_CN",9),("St_4_CN",7),("St_5_CN",7),("St_6_CN",7),
    ("St_6a_CN",8),("St_6b_CN",8),("St_7_CN",8),("St_8_CN",8),("St_9_CN",8),("St_10_CN",4)]
  let outputs : IndexedBudget.Fields := [("St_1_SRAN",2)]
  have check : rules.all (IndexedBudget.balancedOutputs states outputs) = true := by decide +kernel
  obtain ⟨k,σ,i,left⟩ := a
  obtain ⟨n,τ,j,right⟩ := b
  have conc (k : Seaf.Epoch) {i σ} (f : Execution.Fired T ex i k.rule σ) :
      (k.rule.conclusions[5]'(by cases k <;> decide)).inst E σ ∈ (ex.seq[i]'f.within).1.conclusions := by
    rw [f.same]; apply List.mem_map_of_mem; exact List.getElem_mem ..
  have field (k : Seaf.Epoch) (σ : GSubst FV PV) : IndexedBudget.field outputs
      ((k.rule.conclusions[5]'(by cases k <;> decide)).inst E σ) = some (cls (σ sid)) := by cases k <;> rfl
  have eq := IndexedBudget.uniqueOutput valid states outputs check clean (cls (σ sid)) left.within right.within
    (conc k left) (conc n right) (field k σ) ((field n τ).trans (congrArg some same.symm))
  subst j
  have equal := left.same.symm.trans right.same
  have atSeed := congrArg (fun g : GroundRuleInstance FV PV E => g.conclusions[7]?.bind (fun f => f.args[1]?)) equal
  cases k <;> cases n <;> exact Option.some.inj atSeed

theorem servingUE {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (l : Mode) {i σ}
    (f : Execution.Fired T ex i l.user σ) : ∃ e : Basis ex, cls e.radio = cls (msg σ "K_gNB") ∧
    cls e.serving = cls (σ sran) := by
  obtain ⟨ep,found,τ,j,_,step,eq⟩ := f.origin valid (l.user.premises[0]'(by cases l <;> decide)) (List.getElem_mem (h := by cases l <;> decide))
  have sources : ep ∈ [(R[8],R[8].conclusions[6]),(R[44],R[44].conclusions[6])] := by cases l <;> exact found
  simp only [List.mem_cons,List.not_mem_nil,or_false] at sources
  rcases sources with rfl|rfl
  all_goals have col (n : Nat) := congrArg (fun p : GFact FV PV E => p.args[n]?) eq
  · refine ⟨⟨.initial,τ,j,step⟩,?_⟩
    cases l <;> exact ⟨Option.some.inj (col 5),Option.some.inj (col 8)⟩
  · refine ⟨⟨.reset,τ,j,step⟩,?_⟩
    cases l <;> exact ⟨Option.some.inj (col 5),Option.some.inj (col 8)⟩

theorem servingRAN {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (f : Execution.Fired T ex i R[22] σ) : ∃ e : Basis ex, cls e.radio = cls (msg σ "K_gNB") ∧
    cls e.serving = cls (σ sran) ∧ cls (e.subst sid) = cls (σ sid) := by
  obtain ⟨ep,found,τ,j,_,prev,eq⟩ := f.origin valid R[22].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[16],R[16].conclusions[0])] at found
  obtain rfl := List.mem_singleton.mp found
  have col (n : Nat) := congrArg (fun p : GFact FV PV E => p.args[n]?) eq
  obtain ⟨ep,found,ρ,u,_,made,eq2⟩ := prev.origin valid R[16].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[8],R[8].conclusions[5]),(R[44],R[44].conclusions[5])] at found
  simp only [List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl|rfl
  all_goals have old (n : Nat) := congrArg (fun p : GFact FV PV E => p.args[n]?) eq2
  · refine ⟨⟨.initial,ρ,u,made⟩,?_⟩
    exact ⟨(Option.some.inj (old 1)).trans (Option.some.inj (col 1)),
      (Option.some.inj (old 0)).trans (Option.some.inj (col 0)),(Option.some.inj (old 2)).trans (Option.some.inj (col 3))⟩
  · refine ⟨⟨.reset,ρ,u,made⟩,?_⟩
    exact ⟨(Option.some.inj (old 1)).trans (Option.some.inj (col 1)),
      (Option.some.inj (old 0)).trans (Option.some.inj (col 0)),(Option.some.inj (old 2)).trans (Option.some.inj (col 3))⟩

end «5G_n2_handover».Amf
