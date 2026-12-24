import Distribution.examples.wisec21_5G_handover.intra_5G.n2._5G_handover.TraceTheory
import Distribution.examples.wisec21_5G_handover.intra_5G.n2._5G_handover.HandoverN2RadioKeys
import Distribution.examples.wisec21_5G_handover.intra_5G.n2._5G_handover.HandoverN2AmfSecrecyProofs

namespace «5G_n2_handover»
open Tamarin.Semantics Amf Seaf Subscriber
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

private theorem radioClaim {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {r : M} {t : Rat}
    (seen : ex.trace.actionOccursAt (row "Secret" [cls (tag "K_gNB" r)]) t) :
    ∃ (l : Mode), ∃ σ i, Execution.Fired T ex i l.user σ ∧ t = ((i+1 : Nat) : Rat) ∧ cls (msg σ "K_gNB") = cls r := by
  obtain ⟨ep,mem,σ,i,fire,time,eq⟩ := Execution.fired_of_action valid seen
  change ep ∈ [(R[23],R[23].actions[11]),(R[24],R[24].actions[12]),(R[43],R[43].actions[2]),
    (R[43],R[43].actions[3]),(R[43],R[43].actions[4]),(R[43],R[43].actions[5])] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals have field := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) eq)
  · exact ⟨.keep,σ,i,fire,time,(Amf.tagParts (s := "K_gNB") (t := "K_gNB") field).2⟩
  · exact ⟨.change,σ,i,fire,time,(Amf.tagParts (s := "K_gNB") (t := "K_gNB") field).2⟩
  all_goals first
    | exact False.elim ((by decide : "K_AMF".toUTF8 ≠ "K_gNB".toUTF8) (Amf.tagParts (s := "K_AMF") (t := "K_gNB") field).1)
    | exact False.elim ((by decide : "K_SEAF".toUTF8 ≠ "K_gNB".toUTF8) (Amf.tagParts (s := "K_SEAF") (t := "K_gNB") field).1)
    | exact False.elim ((by decide : "K_gNB_star".toUTF8 ≠ "K_gNB".toUTF8) (Amf.tagParts (s := "K_gNB_star") (t := "K_gNB") field).1)
    | exact False.elim ((by decide : "SUPI".toUTF8 ≠ "K_gNB".toUTF8) (Amf.tagParts (s := "SUPI") (t := "K_gNB") field).1)

private theorem radioShape {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {p q r s : M} {t : Rat}
    (seen : ex.trace.actionOccursAt (row "KeyDerived" [cls (tag "K_gNB" r),cls p,cls q,cls s]) t) :
    cls q = cls (kd p s) ∧ cls r = cls (kd q count) := by
  obtain ⟨ep,mem,σ,i,_,_,eq⟩ := Execution.fired_of_action valid seen
  change ep ∈ [(R[8],R[8].actions[4]),(R[8],R[8].actions[5]),(R[18],R[18].actions[2]),
    (R[23],R[23].actions[1]),(R[24],R[24].actions[1]),(R[24],R[24].actions[2]),
    (R[44],R[44].actions[4]),(R[44],R[44].actions[5])] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals have atField (n : Nat) := congrArg (fun f : GFact FV PV E => f.args[n]?) eq
  all_goals first
    | exact False.elim ((by decide : "K_AMF".toUTF8 ≠ "K_gNB".toUTF8) (Amf.tagParts (s := "K_AMF") (t := "K_gNB") (Option.some.inj (atField 0))).1)
    | exact False.elim ((by decide : "K_gNB_star".toUTF8 ≠ "K_gNB".toUTF8) (Amf.tagParts (s := "K_gNB_star") (t := "K_gNB") (Option.some.inj (atField 0))).1)
    | exact ⟨(Option.some.inj (atField 2)).symm.trans
        (kCong (a := σ key) (b := σ supi) (Option.some.inj (atField 1)) (Option.some.inj (atField 3))),
        (Amf.tagParts (s := "K_gNB") (t := "K_gNB") (Option.some.inj (atField 0))).2.symm.trans
          (kCong (a := kd (σ key) (σ supi)) (b := count) (Option.some.inj (atField 2)) rfl)⟩

theorem basisDerived {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (e : Basis ex) :
    ∃ t, ex.trace.actionOccursAt (row "KeyDerived"
      [cls (tag "K_AMF" e.base),cls (e.subst key),cls e.base,cls (e.subst supi)]) t := by
  rcases e with ⟨k,σ,i,start⟩
  cases k
  · exact ⟨_,(start.firingAt valid).action R[8].actions[4] (List.getElem_mem ..)⟩
  · exact ⟨_,(start.firingAt valid).action R[44].actions[4] (List.getElem_mem ..)⟩

/-- The UE begins handover with the radio key derived from its base AMF
credential. A disclosure of the AMF key carries the matching derivation event. -/
theorem secret_k_gnb_proof : secret_k_gnb := by
  classical
  intro tr adm θ ht p hp q hq r hr s hs t u premise
  obtain ⟨ex,ok,rfl⟩ := adm.1
  obtain ⟨claim,derived⟩ := premise
  obtain ⟨l,σ,i,finish,rfl,keyEq⟩ := radioClaim ok (r := r) claim
  obtain ⟨e,sub,_,_,rad,owner⟩ := userAtStart ok l finish
  obtain ⟨qShape,rShape⟩ := radioShape ok (p := p) (q := q) (r := r) (s := s) derived
  have rEq := rad.trans keyEq
  have qEq := (fieldsK (rEq.trans rShape)).1
  have parts := fieldsK (qEq.trans qShape)
  have userHonest : ex.trace.actionOccursAt (row "Honest" [cls (σ supi)]) ((i+1 : Nat) : Rat) := by
    cases l <;> first | exact (finish.firingAt ok).action R[23].actions[9] (List.getElem_mem ..)
                      | exact (finish.firingAt ok).action R[24].actions[10] (List.getElem_mem ..)
  have coreHonest : ex.trace.actionOccursAt (row "Honest" [cls (σ cn)]) ((i+1 : Nat) : Rat) := by
    cases l <;> first | exact (finish.firingAt ok).action R[23].actions[10] (List.getElem_mem ..)
                      | exact (finish.firingAt ok).action R[24].actions[11] (List.getElem_mem ..)
  have userBuilt := T.built_term (by intro h; contradiction) finish.sorted (.var supi) (by rfl)
  have coreBuilt := T.built_term (by intro h; contradiction) finish.sorted (.var cn) (by rfl)
  by_cases direct : Disclosure ex (cls (e.subst supi)) "K_gNB" e.radio
  · exact Or.inr (Or.inl (honestDisclosure userBuilt sub rEq userHonest direct))
  by_cases old : Disclosure ex (cls (e.subst supi)) "K_AMF" e.base
  · obtain ⟨k,action⟩ := basisDerived ok e
    have tagEq : cls (tag "K_AMF" e.base) = cls (tag "K_AMF" q) := pairClassCong rfl qEq
    rw [tagEq,parts.1,qEq,parts.2] at action
    exact Or.inr (Or.inr (Or.inl ⟨p,hp,q,hq,s,hs,k,action,Or.inl (honestDisclosure userBuilt sub qEq userHonest old)⟩))
  have unknown (blocked : Blocked .keep e) : ¬ Known ex (cls r) :=
    rEq ▸ kdfUnknown ok (protectRadio ok e direct (protectAmf ok e .keep old blocked))
  by_cases seedRev : Seaf.Rev ex (cls (e.subst cn)) (e.subst key)
  · have sr := honestDisclosure coreBuilt owner parts.1 coreHonest seedRev
    by_cases idRev : Released ex (e.subst supi)
    · exact Or.inr (Or.inr (Or.inr ⟨sr,Or.inl (honestDisclosure userBuilt sub parts.2 userHonest idRev)⟩))
    by_cases home : HomeCompromise ex (cls (e.subst supi))
    · apply Or.inr ∘ Or.inr ∘ Or.inr
      refine ⟨sr,Or.inr ?_⟩
      change HomeCompromise ex (cls s)
      rwa [← parts.2]
    exact Or.inl (unknown (blockSubscriber ok e idRev home))
  · exact Or.inl (unknown (blockSeed ok e seedRev))

end «5G_n2_handover»
