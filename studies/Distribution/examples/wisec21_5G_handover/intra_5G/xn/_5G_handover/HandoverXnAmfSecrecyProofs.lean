import Distribution.examples.wisec21_5G_handover.intra_5G.xn._5G_handover.TraceTheory
import Distribution.examples.wisec21_5G_handover.intra_5G.xn._5G_handover.HandoverXnAmfInvariant

namespace «5G_xn_handover»
open Tamarin.Semantics KeySecurity
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private theorem amfClaim {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {q : M} {t : Rat}
    (seen : ex.trace.actionOccursAt (row "Secret" [cls (tag "K_AMF" q)]) t) :
    ∃ σ i, Execution.Fired T ex i R[33] σ ∧ t = ((i+1 : Nat) : Rat) ∧ cls (msg σ "K_AMF") = cls q := by
  obtain ⟨ep,mem,σ,i,fire,time,eq⟩ := Execution.fired_of_action valid seen
  change ep ∈ [(R[20],R[20].actions[9]),(R[21],R[21].actions[9]),(R[33],R[33].actions[2]),
    (R[33],R[33].actions[3]),(R[33],R[33].actions[4]),(R[33],R[33].actions[5])] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals have field := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) eq)
  all_goals first
    | exact False.elim ((by decide : "K_gNB".toUTF8 ≠ "K_AMF".toUTF8) (tagParts (s := "K_gNB") (t := "K_AMF") field).1)
    | exact False.elim ((by decide : "K_SEAF".toUTF8 ≠ "K_AMF".toUTF8) (tagParts (s := "K_SEAF") (t := "K_AMF") field).1)
    | exact False.elim ((by decide : "K_gNB_star".toUTF8 ≠ "K_AMF".toUTF8) (tagParts (s := "K_gNB_star") (t := "K_AMF") field).1)
    | exact False.elim ((by decide : "SUPI".toUTF8 ≠ "K_AMF".toUTF8) (tagParts (s := "SUPI") (t := "K_AMF") field).1)
    | exact ⟨σ,i,fire,time,(tagParts (s := "K_AMF") (t := "K_AMF") field).2⟩

private theorem derivationShape {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {p q s : M} {t : Rat}
    (seen : ex.trace.actionOccursAt (row "KeyDerived" [cls (tag "K_AMF" q),cls p,cls q,cls s]) t) :
    cls q = cls (kd p s) := by
  obtain ⟨ep,mem,σ,i,_,_,eq⟩ := Execution.fired_of_action valid seen
  change ep ∈ [(R[7],R[7].actions[3]),(R[7],R[7].actions[4]),(R[20],R[20].actions[1]),
    (R[21],R[21].actions[1]),(R[34],R[34].actions[4]),(R[34],R[34].actions[5])] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals have atField (n : Nat) := congrArg (fun f : GFact FV PV E => f.args[n]?) eq
  all_goals first
    | exact False.elim ((by decide : "K_gNB".toUTF8 ≠ "K_AMF".toUTF8) (tagParts (s := "K_gNB") (t := "K_AMF") (Option.some.inj (atField 0))).1)
    | exact False.elim ((by decide : "K_gNB_star".toUTF8 ≠ "K_AMF".toUTF8) (tagParts (s := "K_gNB_star") (t := "K_AMF") (Option.some.inj (atField 0))).1)
    | exact (Option.some.inj (atField 2)).symm.trans
        (kCong (a := σ seed) (b := σ supi) (Option.some.inj (atField 1)) (Option.some.inj (atField 3)))

/-- The AMF key was disclosed directly or both inputs to its KDF were
disclosed for the subscriber recorded as honest at registration. -/
theorem secret_k_amf_proof : secret_k_amf := by
  classical
  intro tr adm θ ht p hp q hq s hs t u premise
  obtain ⟨ex,ok,rfl⟩ := adm.1
  obtain ⟨claim,derived⟩ := premise
  obtain ⟨σ,i,finish,rfl,keyEq⟩ := amfClaim ok (q := q) claim
  obtain ⟨epoch,owner,amf⟩ := amfEpoch ok finish
  obtain ⟨τ,j,created,user⟩ := userOrigin ok finish
  have qEq := amf.trans keyEq
  have inputs := fieldsK (qEq.trans (derivationShape ok (p := p) (q := q) (s := s) derived))
  have honest := (finish.firingAt ok).action R[33].actions[8] (List.getElem_mem ..)
  have disclosed (label : String) (x y : M) (eq : cls x = cls y)
      (rev : Rev ex (cls (epoch.subst supi)) label x) :
      ∃ X : M, InDomain T.sig .msg X ∧ ∃ v, ex.trace.actionOccursAt (row "Rev" [cls X,cls (tag label y)]) v ∧
        ex.trace.actionOccursAt (row "Honest" [cls X]) ((i+1 : Nat) : Rat) := by
    obtain ⟨v,event⟩ := rev
    have same : cls (tag label x) = cls (tag label y) := pairClassCong rfl eq
    rw [owner,same] at event
    exact ⟨σ supi,T.built_term (by intro h; contradiction) finish.sorted (.var supi) rfl,v,event,honest⟩
  by_cases direct : Rev ex (cls (epoch.subst supi)) "K_AMF" epoch.kamf
  · exact Or.inr (Or.inl (disclosed _ _ _ qEq direct))
  have unlearned (blocked : MissingInput epoch) : ¬ Known ex (cls q) := qEq ▸ amfUnknown ok epoch direct blocked
  by_cases seedLeak : Rev ex (cls (epoch.subst supi)) "K_SEAF" (epoch.subst seed)
  · by_cases userLeak : Rev ex (cls (epoch.subst supi)) "SUPI" (epoch.subst supi)
    · exact Or.inr (Or.inr ⟨disclosed _ _ _ inputs.1 seedLeak,disclosed _ _ _ inputs.2 userLeak⟩)
    · exact Or.inl (unlearned (blockSubscriber ok epoch created (user.trans owner.symm) userLeak))
  · exact Or.inl (unlearned (blockSeed ok epoch seedLeak))

end «5G_xn_handover»
