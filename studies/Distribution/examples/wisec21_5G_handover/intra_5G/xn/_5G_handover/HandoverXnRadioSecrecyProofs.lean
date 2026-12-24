import Distribution.examples.wisec21_5G_handover.intra_5G.xn._5G_handover.TraceTheory
import Distribution.examples.wisec21_5G_handover.intra_5G.xn._5G_handover.HandoverXnRadioKeys

namespace «5G_xn_handover»
open Tamarin.Semantics KeySecurity
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private theorem radioClaim {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {r : M} {t : Rat}
    (seen : ex.trace.actionOccursAt (row "Secret" [cls (tag "K_gNB" r)]) t) :
    ∃ (l : Handover), ∃ σ i, Execution.Fired T ex i l.rule σ ∧ t = ((i+1 : Nat) : Rat) ∧ cls (msg σ "K_gNB") = cls r := by
  obtain ⟨ep,mem,σ,i,fire,time,eq⟩ := Execution.fired_of_action valid seen
  change ep ∈ [(R[20],R[20].actions[9]),(R[21],R[21].actions[9]),(R[33],R[33].actions[2]),
    (R[33],R[33].actions[3]),(R[33],R[33].actions[4]),(R[33],R[33].actions[5])] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals have field := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) eq)
  · exact ⟨.horizontal,σ,i,fire,time,(tagParts (s := "K_gNB") (t := "K_gNB") field).2⟩
  · exact ⟨.vertical,σ,i,fire,time,(tagParts (s := "K_gNB") (t := "K_gNB") field).2⟩
  all_goals first
    | exact False.elim ((by decide : "K_AMF".toUTF8 ≠ "K_gNB".toUTF8) (tagParts (s := "K_AMF") (t := "K_gNB") field).1)
    | exact False.elim ((by decide : "K_SEAF".toUTF8 ≠ "K_gNB".toUTF8) (tagParts (s := "K_SEAF") (t := "K_gNB") field).1)
    | exact False.elim ((by decide : "K_gNB_star".toUTF8 ≠ "K_gNB".toUTF8) (tagParts (s := "K_gNB_star") (t := "K_gNB") field).1)
    | exact False.elim ((by decide : "SUPI".toUTF8 ≠ "K_gNB".toUTF8) (tagParts (s := "SUPI") (t := "K_gNB") field).1)

private theorem radioShape {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {p q r s : M} {t : Rat}
    (seen : ex.trace.actionOccursAt (row "KeyDerived" [cls (tag "K_gNB" r),cls p,cls q,cls s]) t) :
    cls q = cls (kd p s) ∧ cls r = cls (kd q countLimit) := by
  obtain ⟨ep,mem,σ,i,_,_,eq⟩ := Execution.fired_of_action valid seen
  change ep ∈ [(R[7],R[7].actions[3]),(R[7],R[7].actions[4]),(R[20],R[20].actions[1]),
    (R[21],R[21].actions[1]),(R[34],R[34].actions[4]),(R[34],R[34].actions[5])] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals have atField (n : Nat) := congrArg (fun f : GFact FV PV E => f.args[n]?) eq
  all_goals first
    | exact False.elim ((by decide : "K_AMF".toUTF8 ≠ "K_gNB".toUTF8) (tagParts (s := "K_AMF") (t := "K_gNB") (Option.some.inj (atField 0))).1)
    | exact False.elim ((by decide : "K_gNB_star".toUTF8 ≠ "K_gNB".toUTF8) (tagParts (s := "K_gNB_star") (t := "K_gNB") (Option.some.inj (atField 0))).1)
    | exact ⟨(Option.some.inj (atField 2)).symm.trans
        (kCong (a := σ seed) (b := σ supi) (Option.some.inj (atField 1)) (Option.some.inj (atField 3))),
        (tagParts (s := "K_gNB") (t := "K_gNB") (Option.some.inj (atField 0))).2.symm.trans
          (kCong (a := kd (σ seed) (σ supi)) (b := countLimit) (Option.some.inj (atField 2)) rfl)⟩

/-- An initial radio key can be learned after its own reveal, after disclosure
of its AMF key, or after both inputs to that AMF key have been disclosed. -/
theorem secret_k_gnb_proof : secret_k_gnb := by
  classical
  intro tr adm θ ht p hp q hq r hr s hs t u premise
  obtain ⟨ex,ok,rfl⟩ := adm.1
  obtain ⟨claim,derived⟩ := premise
  obtain ⟨l,σ,i,finish,rfl,keyEq⟩ := radioClaim ok (r := r) claim
  obtain ⟨epoch,owner,_,radio⟩ := radioBasis ok l finish
  obtain ⟨τ,j,created,user⟩ := handoverUser ok l finish
  obtain ⟨qShape,rShape⟩ := radioShape ok (p := p) (q := q) (r := r) (s := s) derived
  have rEq := radio.trans keyEq
  have qEq := (fieldsK (rEq.trans rShape)).1
  have inputs := fieldsK (qEq.trans qShape)
  have honest : ex.trace.actionOccursAt (row "Honest" [cls (σ supi)]) ((i+1 : Nat) : Rat) := by
    cases l <;> first | exact (finish.firingAt ok).action R[20].actions[7] (List.getElem_mem ..)
                      | exact (finish.firingAt ok).action R[21].actions[7] (List.getElem_mem ..)
  have disclosed (label : String) (x y : M) (eq : cls x = cls y)
      (rev : Rev ex (cls (epoch.subst supi)) label x) :
      ∃ X : M, InDomain T.sig .msg X ∧ ∃ v, ex.trace.actionOccursAt (row "Rev" [cls X,cls (tag label y)]) v ∧
        ex.trace.actionOccursAt (row "Honest" [cls X]) ((i+1 : Nat) : Rat) := by
    obtain ⟨v,event⟩ := rev
    have same : cls (tag label x) = cls (tag label y) := pairClassCong rfl eq
    rw [owner,same] at event
    exact ⟨σ supi,T.built_term (by intro h; contradiction) finish.sorted (.var supi) rfl,v,event,honest⟩
  by_cases direct : Rev ex (cls (epoch.subst supi)) "K_gNB" epoch.kgnb
  · exact Or.inr (Or.inl (disclosed _ _ _ rEq direct))
  by_cases amf : Rev ex (cls (epoch.subst supi)) "K_AMF" epoch.kamf
  · exact Or.inr (Or.inr (Or.inl (disclosed _ _ _ qEq amf)))
  have unknown (blocked : MissingInput epoch) : ¬ Known ex (cls r) :=
    rEq ▸ kdfUnknown ok (protectRadio ok epoch direct amf blocked)
  by_cases seedLeak : Rev ex (cls (epoch.subst supi)) "K_SEAF" (epoch.subst seed)
  · by_cases userLeak : Rev ex (cls (epoch.subst supi)) "SUPI" (epoch.subst supi)
    · exact Or.inr (Or.inr (Or.inr ⟨disclosed _ _ _ inputs.1 seedLeak,disclosed _ _ _ inputs.2 userLeak⟩))
    · exact Or.inl (unknown (blockSubscriber ok epoch created (user.trans owner.symm) userLeak))
  · exact Or.inl (unknown (blockSeed ok epoch seedLeak))

end «5G_xn_handover»
