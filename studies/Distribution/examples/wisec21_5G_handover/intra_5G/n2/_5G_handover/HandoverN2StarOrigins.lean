import Distribution.examples.wisec21_5G_handover.intra_5G.n2._5G_handover.HandoverN2RadioKeys

namespace «5G_n2_handover».Amf
open Tamarin.Semantics GroundExecution Seaf Subscriber CausalPredecessor
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

abbrev tran := var "TRAN_ID"
abbrev star (σ : GSubst FV PV) := msg σ "K_gNB_star"
def Mode.salt {ex : Exe} (m : Mode) (e : Basis ex) := match m with | .keep => e.hop | .change => count
abbrev Mode.parent {ex : Exe} (m : Mode) (e : Basis ex) := kd (m.value e.base) (m.salt e)
abbrev Mode.starKey {ex : Exe} (m : Mode) (e : Basis ex) (ran : M) := kd (m.parent e) ran

theorem sameCore {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {a b : Basis ex}
    (seed : cls (a.subst key) = cls (b.subst key)) : cls (a.subst cn) = cls (b.subst cn) := by
  obtain ⟨k,σ,i,left⟩ := a
  obtain ⟨l,τ,j,right⟩ := b
  have eq := left.sameAllocation right valid clean seed
    (List.mem_map_of_mem (f := Fact.inst E σ) (List.mem_of_getElem? (atSlot k)))
    (List.mem_map_of_mem (f := Fact.inst E τ) (List.mem_of_getElem? (atSlot l)))
  have field := congrArg (fun g : GroundRuleInstance FV PV E => g.conclusions[0]?.bind fun f => f.args[1]?) eq
  cases k <;> cases l <;> exact Option.some.inj field

abbrev forwardParent (m : Mode) (σ : GSubst FV PV) : M :=
  match m with | .keep => kd (amf σ) (nh σ) | .change => kd (kd (amf σ) rekey) count

theorem coreParent {ex : Exe} {e : Basis ex} {σ} (fields : CoreFields e σ) (m : Mode) :
    cls (m.parent e) = cls (forwardParent m σ) := by
  cases m
  · exact kCong fields.amf fields.hop
  · exact kCong (kCong fields.amf rfl) rfl

private def views : List TermProjection :=
  [("St_2_CN",5),("St_3_CN",5),("St_4_CN",5),("St_5_CN",5),("St_6_CN",5),("St_6a_CN",6),("St_6b_CN",6),
   ("St_7_CN",6),("St_8_CN",6),("St_9_CN",6)].map fun (s,n) => ⟨s,false,[.arg 2,.arg 3,.arg n]⟩
private abbrev starts := [(R[17],R[17].conclusions[0]),(R[18],R[18].conclusions[0])]

theorem starAtFinish {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[43] σ) : ∃ (e : Basis ex) (m : Mode),
    cls (e.subst cn) = cls (σ cn) ∧ cls (e.subst supi) = cls (σ supi) ∧
    cls (m.starKey e (σ tran)) = cls (star σ) := by
  obtain ⟨b,n,owner,sub,base⟩ := finishBasis valid fire
  obtain ⟨ep,found,τ,j,_,step,eq⟩ := StateProvenance.originIn views starts (by decide +kernel) valid fire
    R[43].premises[0] (List.getElem_mem ..) (k := [cls (amf σ),cls (star σ),cls (σ tran)]) rfl
  have forward (m : Mode) (f : Execution.Fired T ex j m.forward τ) (a : cls (m.value (amf τ)) = cls (amf σ))
      (s : cls (kd (forwardParent m τ) (τ tran)) = cls (star σ)) (node : cls (τ tran) = cls (σ tran)) :
      ∃ (e : Basis ex) (m : Mode), cls (e.subst cn) = cls (σ cn) ∧ cls (e.subst supi) = cls (σ supi) ∧
        cls (m.starKey e (σ tran)) = cls (star σ) := by
    obtain ⟨e,fields⟩ := coreStart valid m f
    have same : cls (m.value e.base) = cls (n.value b.base) := by
      cases m
      · exact fields.amf.trans (a.trans base.symm)
      · exact (kCong fields.amf rfl).trans (a.trans base.symm)
    have parts := decode same
    exact ⟨e,m,(sameCore valid parts.2.1).trans owner,parts.2.2.trans sub,(kCong (coreParent fields m) node.symm).trans s⟩
  simp only [starts,List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl|rfl
  all_goals
    have h := Option.some.inj eq
    first | apply forward .keep step | apply forward .change step
    · exact (List.cons.inj h).1
    · exact (List.cons.inj (List.cons.inj h).2).1
    · exact (List.cons.inj (List.cons.inj (List.cons.inj h).2).2).1

theorem userHop {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[23] σ) : cls (nh σ) = cls (msg σ "K_gNB") := by
  obtain ⟨ep,mem,τ,j,_,_,eq⟩ := fire.origin valid R[23].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[8],R[8].conclusions[6]),(R[44],R[44].conclusions[6])] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  all_goals
    have col (n : Nat) := congrArg (fun f : GFact FV PV E => f.args[n]?) eq
    exact (Option.some.inj (col 6)).symm.trans (Option.some.inj (col 5))

end «5G_n2_handover».Amf
