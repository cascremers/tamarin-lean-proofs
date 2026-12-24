import Distribution.examples.wisec21_5G_handover.intra_5G.xn._5G_handover.HandoverXnPreparation

namespace «5G_xn_handover».KeySecurity
open Tamarin.Semantics GroundExecution Exposure
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

def Epoch.serving {ex} (e : Epoch ex) := e.subst (match e.kind with | .reset => target | _ => sran)
theorem ueSettings {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (l : Handover) {i σ}
    (used : Execution.Fired T ex i l.rule σ) : ∃ e : Epoch ex, cls e.kgnb = cls (msg σ "K_gNB") ∧
    cls e.serving = cls (σ sran) ∧ cls (count σ) = cls (lit "0") := by
  obtain ⟨ep,found,τ,u,_,made,eq⟩ := used.origin valid (l.rule.premises[0]'(by cases l <;> decide)) (List.getElem_mem (h := by cases l <;> decide))
  have sources : ep ∈ ueStarts := by cases l <;> exact found
  simp only [ueStarts,List.mem_cons,List.not_mem_nil,or_false] at sources
  rcases sources with rfl|rfl
  all_goals have col (i : Nat) := congrArg (fun p : GFact FV PV E => p.args[i]?) eq
  · refine ⟨⟨.initial,by decide,τ,u,made⟩,?_⟩
    cases l <;> exact ⟨Option.some.inj (col 5),Option.some.inj (col 8),(Option.some.inj (col 7)).symm⟩
  · refine ⟨⟨.reset,by decide,τ,u,made⟩,?_⟩
    cases l <;> exact ⟨Option.some.inj (col 5),Option.some.inj (col 8),(Option.some.inj (col 7)).symm⟩

theorem servingSettings {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (adm : T.IsAdmissibleTrace ex.trace) (θ : Valuation FV PV) (typed : θ.RespectsSorts T.sig)
    (l : Preparation) {i σ} (f : Execution.Fired T ex i l.rule σ) :
    ∃ e : Epoch ex, cls e.kgnb = cls (msg σ "K_gNB") ∧ cls e.serving = cls (σ sran) ∧
      cls (e.subst sid) = cls (σ sid) ∧ cls (count σ) = cls (lit "0") ∧ cls (l.mode.parent e) = cls (l.parent σ) := by
  obtain ⟨ep,found,τ,u,_,step,eq⟩ := f.origin valid (l.rule.premises[0]'(by cases l <;> decide)) (List.getElem_mem (h := by cases l <;> decide))
  have sources : ep ∈ [(R[7],R[7].conclusions[5]),(R[34],R[34].conclusions[5])] := by cases l <;> exact found
  simp only [List.mem_cons,List.not_mem_nil,or_false] at sources
  rcases sources with rfl|rfl
  all_goals have col (i : Nat) := congrArg (fun p : GFact FV PV E => p.args[i]?) eq
  · refine ⟨⟨.initial,by decide,τ,u,step⟩,?_⟩
    cases l <;> refine ⟨Option.some.inj (col 1),Option.some.inj (col 0),Option.some.inj (col 5),(Option.some.inj (col 4)).symm,?_⟩
    · exact Option.some.inj (col 1)
    · have act := (f.firingAt valid).action R[16].actions[2] (List.getElem_mem ..)
      have built := T.built_term (by intro h; contradiction) f.sorted (.var ⟨"NH",.msg⟩) rfl
      have neq := adm.2 T.restrictions[0] (List.getElem_mem ..) θ typed (msg σ "NH") built (lit "0") (.pub _) ((i+1 : Nat) : Rat) act
      exact False.elim (neq (Msg.cls_eq_iff.mp (show cls (msg σ "NH") = cls (lit "0") from (Option.some.inj (col 3)).symm)))
  · refine ⟨⟨.reset,by decide,τ,u,step⟩,?_⟩
    cases l <;> refine ⟨Option.some.inj (col 1),Option.some.inj (col 0),Option.some.inj (col 5),(Option.some.inj (col 4)).symm,?_⟩
    · exact Option.some.inj (col 1)
    · exact Option.some.inj (col 3)

private def counterModel : EquationModel FV PV Bits where
  fresh _ := clear
  pub p := fun _ => decide (p = "1".toUTF8)
  app f xs := (operation f).run xs
private theorem counterLaws : counterModel.Respects E := by
  intro e he σ
  change e ∈ [E[0],E[1],E[2],E[3],E[4]] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl
  all_goals first | rfl | funext p; exact (Bool.or_assoc ..).symm | funext p; exact Bool.or_comm ..

theorem sameMode {n r : M} (l m : Handover) (left : cls n = cls (lit "0")) (right : cls r = cls (lit "0"))
    (key : cls (l.counter n) = cls (m.counter r)) : l = m := by
  have move (d : Handover) {x y : M} (eq : cls x = cls y) : cls (d.counter x) = cls (d.counter y) := by
    cases d
    · exact eq
    · exact Msg.cls_eq_iff.mpr (EqE.cong "union" [] [lit "1"] (Msg.cls_eq_iff.mp eq))
  have same := (move l left).symm.trans (key.trans (move m right))
  have bit := congrFun (counterModel.sound counterLaws (Msg.cls_eq_iff.mp same)) []
  cases l <;> cases m <;> first | rfl | contradiction

theorem sameServing {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {a b : Epoch ex}
    (radio : cls a.kgnb = cls b.kgnb) : cls a.serving = cls b.serving := by
  obtain ⟨k,hk,σ,i,left⟩ := a
  obtain ⟨n,hn,τ,j,right⟩ := b
  have fresh (l : Issuer) (h : l ≠ .user) : Execution.freshSlot seed ∈ l.rule.premises := by
    cases l <;> first | contradiction | decide +kernel
  have eq := left.sameAllocation right valid clean (fieldsK (fieldsK radio).1).1
    (List.mem_map_of_mem (f := Fact.inst E σ) (fresh k hk))
    (List.mem_map_of_mem (f := Fact.inst E τ) (fresh n hn))
  have col := congrArg (fun g : GroundRuleInstance FV PV E => g.conclusions[5]?.bind (fun p => p.args[0]?)) eq
  cases k <;> cases n <;> first | contradiction | exact Option.some.inj col

end «5G_xn_handover».KeySecurity
