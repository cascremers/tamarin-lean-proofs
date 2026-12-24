import Distribution.examples.wisec21_5G_handover.intra_5G.n2._5G_handover.HandoverN2CommandAgreement

namespace «5G_n2_handover».Amf
open Tamarin.Semantics GroundExecution Seaf Subscriber
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

def Basis.destination {ex} (e : Basis ex) := e.subst (match e.epoch with | .initial => tran | .reset => var "RAN_ID")
theorem sameDestination {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {a b : Basis ex}
    (seed : cls (a.subst key) = cls (b.subst key)) : cls a.destination = cls b.destination := by
  obtain ⟨k,σ,i,left⟩ := a
  obtain ⟨n,τ,j,right⟩ := b
  have eq := left.sameAllocation right valid clean seed
    (List.mem_map_of_mem (f := Fact.inst E σ) (List.mem_of_getElem? (atSlot k)))
    (List.mem_map_of_mem (f := Fact.inst E τ) (List.mem_of_getElem? (atSlot n)))
  have col := congrArg (fun g : GroundRuleInstance FV PV E => g.conclusions[7]?.bind (fun f => f.args[4]?)) eq
  cases k <;> cases n <;> exact Option.some.inj col

theorem servingTarget {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (f : Execution.Fired T ex i R[22] σ) (e : Basis ex) (radio : cls (msg σ "K_gNB") = cls e.radio) :
    cls (σ tran) = cls e.destination := by
  obtain ⟨ep,found,τ,j,_,prev,eq⟩ := f.origin valid R[22].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[16],R[16].conclusions[0])] at found
  obtain rfl := List.mem_singleton.mp found
  have col (n : Nat) := congrArg (fun p : GFact FV PV E => p.args[n]?) eq
  obtain ⟨ep,found,ρ,u,_,made,eq2⟩ := prev.origin valid R[16].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[8],R[8].conclusions[5]),(R[44],R[44].conclusions[5])] at found
  simp only [List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl|rfl
  all_goals
    have old (n : Nat) := congrArg (fun p : GFact FV PV E => p.args[n]?) eq2
    have seed := (fieldsK (fieldsK ((Option.some.inj (old 1)).trans ((Option.some.inj (col 1)).trans radio))).1).1
  · exact ((Option.some.inj (old 3)).trans (Option.some.inj (col 2))).symm.trans
      (sameDestination valid (a := ⟨.initial,ρ,u,made⟩) seed)
  · exact ((Option.some.inj (old 3)).trans (Option.some.inj (col 2))).symm.trans
      (sameDestination valid (a := ⟨.reset,ρ,u,made⟩) seed)

theorem forwardTarget {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (l : Mode) {i σ}
    (f : Execution.Fired T ex i l.forward σ) (e : Basis ex) (session : cls (σ src) = cls (e.subst sid)) :
    cls (σ tran) = cls e.destination := by
  obtain ⟨ep,found,τ,j,_,step,eq⟩ := f.origin valid (l.forward.premises[0]'(by cases l <;> decide)) (List.getElem_mem (h := by cases l <;> decide))
  have sources : ep ∈ [(R[8],R[8].conclusions[7]),(R[44],R[44].conclusions[7])] := by cases l <;> exact found
  simp only [List.mem_cons,List.not_mem_nil,or_false] at sources
  rcases sources with rfl|rfl
  all_goals have col (n : Nat) := congrArg (fun p : GFact FV PV E => p.args[n]?) eq
  · let b : Basis ex := ⟨.initial,τ,j,step⟩
    have s : cls (b.subst sid) = cls (σ src) := by cases l <;> exact Option.some.inj (col 5)
    have d : cls b.destination = cls (σ tran) := by cases l <;> exact Option.some.inj (col 4)
    exact d.symm.trans (sameDestination valid (sessionBasis valid (s.trans session)))
  · let b : Basis ex := ⟨.reset,τ,j,step⟩
    have s : cls (b.subst sid) = cls (σ src) := by cases l <;> exact Option.some.inj (col 5)
    have d : cls b.destination = cls (σ tran) := by cases l <;> exact Option.some.inj (col 4)
    exact d.symm.trans (sameDestination valid (sessionBasis valid (s.trans session)))

theorem ackFields {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (f : Execution.Fired T ex i R[20] σ) (e : Basis ex) (session : cls (σ src) = cls (e.subst sid)) :
    cls (σ cn) = cls (e.subst cn) ∧ cls (σ tran) = cls e.destination := by
  obtain ⟨ep,found,τ,j,_,made,eq⟩ := f.origin valid R[20].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[17],R[17].conclusions[0]),(R[18],R[18].conclusions[0])] at found
  simp only [List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl|rfl
  all_goals have col (n : Nat) := congrArg (fun p : GFact FV PV E => p.args[n]?) eq
  all_goals have s : cls (τ src) = cls (e.subst sid) := (Option.some.inj (col 7)).trans session
  all_goals first | obtain ⟨b,fields⟩ := coreStart valid .keep made | obtain ⟨b,fields⟩ := coreStart valid .change made
  all_goals
    have core := (Option.some.inj (col 0)).symm.trans (fields.owner.symm.trans (sameCore valid (sessionBasis valid (fields.session.trans s))))
    refine ⟨core,(Option.some.inj (col 5)).symm.trans ?_⟩
    first | exact forwardTarget valid .keep made e s | exact forwardTarget valid .change made e s

end «5G_n2_handover».Amf
