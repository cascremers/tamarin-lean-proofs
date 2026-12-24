import Distribution.examples.wisec21_5G_handover.intra_5G.n2._5G_handover.TraceTheory
import Distribution.examples.wisec21_5G_handover.intra_5G.n2._5G_handover.HandoverN2AmfInvariant

namespace «5G_n2_handover»
open Tamarin.Semantics Amf Seaf Subscriber
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

/-- Only the core network completing context release emits this secrecy claim. -/
private theorem amfEmitter {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {p : M} {t : Rat} (seen : ex.trace.actionOccursAt (row "Secret" [cls (tag "K_AMF" p)]) t) :
    ∃ σ i, Execution.Fired T ex i R[43] σ ∧ t = ((i+1 : Nat) : Rat) ∧ cls (amf σ) = cls p := by
  obtain ⟨ep,mem,σ,i,fired,time,eq⟩ := Execution.fired_of_action valid seen
  change ep ∈ [(R[23],R[23].actions[11]),(R[24],R[24].actions[12]),(R[43],R[43].actions[2]),
    (R[43],R[43].actions[3]),(R[43],R[43].actions[4]),(R[43],R[43].actions[5])] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals have field := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) eq)
  all_goals first
    | exact ⟨σ,i,fired,time,(Amf.tagParts (s := "K_AMF") (t := "K_AMF") field).2⟩
    | exact False.elim ((by decide : "K_gNB".toUTF8 ≠ "K_AMF".toUTF8) (Amf.tagParts (s := "K_gNB") (t := "K_AMF") field).1)
    | exact False.elim ((by decide : "K_SEAF".toUTF8 ≠ "K_AMF".toUTF8) (Amf.tagParts (s := "K_SEAF") (t := "K_AMF") field).1)
    | exact False.elim ((by decide : "SUPI".toUTF8 ≠ "K_AMF".toUTF8) (Amf.tagParts (s := "SUPI") (t := "K_AMF") field).1)
    | exact False.elim ((by decide : "K_gNB_star".toUTF8 ≠ "K_AMF".toUTF8) (Amf.tagParts (s := "K_gNB_star") (t := "K_AMF") field).1)

private theorem amfDerivation {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {p q r s : M} {t : Rat}
    (seen : ex.trace.actionOccursAt (row "KeyDerived" [cls (tag "K_AMF" q),cls p,cls r,cls s]) t) :
    ∃ (e : Basis ex) (m : Mode), cls (e.subst key) = cls p ∧ cls (m.value e.base) = cls q ∧
      cls e.base = cls r ∧ cls (e.subst supi) = cls s := by
  obtain ⟨ep,found,σ,i,fire,_,eq⟩ := Execution.fired_of_action valid seen
  change ep ∈ [(R[8],R[8].actions[4]),(R[8],R[8].actions[5]),(R[18],R[18].actions[2]),
    (R[23],R[23].actions[1]),(R[24],R[24].actions[1]),(R[24],R[24].actions[2]),
    (R[44],R[44].actions[4]),(R[44],R[44].actions[5])] at found
  simp only [List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals have col (n : Nat) := congrArg (fun f : GFact FV PV E => f.args[n]?) eq
  all_goals first
    | exact False.elim ((by decide : "K_gNB".toUTF8 ≠ "K_AMF".toUTF8) (Amf.tagParts (s := "K_gNB") (t := "K_AMF") (Option.some.inj (col 0))).1)
    | exact False.elim ((by decide : "K_gNB_star".toUTF8 ≠ "K_AMF".toUTF8) (Amf.tagParts (s := "K_gNB_star") (t := "K_AMF") (Option.some.inj (col 0))).1)
    | skip
  all_goals have amfEq := (Amf.tagParts (s := "K_AMF") (t := "K_AMF") (Option.some.inj (col 0))).2
  · exact ⟨⟨.initial,σ,i,fire⟩,.keep,Option.some.inj (col 1),amfEq,Option.some.inj (col 2),Option.some.inj (col 3)⟩
  · obtain ⟨e,base⟩ := coreStart valid .change fire
    exact ⟨e,.change,base.seed.trans (Option.some.inj (col 1)),(kCong base.amf rfl).trans amfEq,
      base.amf.trans (Option.some.inj (col 2)),base.subscriber.trans (Option.some.inj (col 3))⟩
  · obtain ⟨e,owner,seed,base,_⟩ := userAtStart valid .change fire
    exact ⟨e,.change,seed.trans (Option.some.inj (col 1)),(kCong base rfl).trans amfEq,
      base.trans (Option.some.inj (col 2)),owner.trans (Option.some.inj (col 3))⟩
  · exact ⟨⟨.reset,σ,i,fire⟩,.keep,Option.some.inj (col 1),amfEq,Option.some.inj (col 2),Option.some.inj (col 3)⟩

abbrev HonestRev (ex : Exe) (t : Rat) (label : String) (m : M) :=
  ∃ x : M, x.Built T.sig ∧ ∃ k, ex.trace.actionOccursAt (row "Rev" [cls x,cls (tag label m)]) k ∧
    ex.trace.actionOccursAt (row "Honest" [cls x]) t

theorem honestDisclosure {ex : Exe} {t : Rat} {owner : Q} {actor x y : M} {label}
    (built : actor.Built T.sig) (ownerEq : owner = cls actor) (same : cls x = cls y)
    (honest : ex.trace.actionOccursAt (row "Honest" [cls actor]) t) (disclosed : Disclosure ex owner label x) :
    HonestRev ex t label y := by
  obtain ⟨u,rev⟩ := disclosed
  have tagEq : cls (tag label x) = cls (tag label y) := pairClassCong rfl same
  rw [ownerEq,tagEq] at rev
  exact ⟨actor,built,u,rev,honest⟩

/-- The two AMF derivations consume the same subscriber and seed across
the radio and core-network views. Rekeying also permits a reveal of the parent. -/
theorem secret_k_amf_proof : secret_k_amf := by
  classical
  intro tr adm θ ht p hp q hq r hr s hs t u premise
  obtain ⟨ex,ok,rfl⟩ := adm.1
  obtain ⟨claim,derived⟩ := premise
  obtain ⟨σ,i,finish,rfl,keyEq⟩ := amfEmitter ok (p := q) claim
  obtain ⟨e,m,owner,sub,shape⟩ := finishBasis ok finish
  obtain ⟨b,n,pEq,qEq,rEq,sEq⟩ := amfDerivation ok (p := p) (q := q) (r := r) (s := s) derived
  have finalEq := shape.trans keyEq
  obtain ⟨rfl,seedEq,idEq⟩ := decode (finalEq.trans qEq.symm)
  have oldEq := (kCong seedEq idEq).trans rEq
  have userEq := idEq.trans sEq
  have seed := seedEq.trans pEq
  have userHonest := (finish.firingAt ok).action R[43].actions[8] (List.getElem_mem ..)
  have coreHonest := (finish.firingAt ok).action R[43].actions[9] (List.getElem_mem ..)
  have userBuilt := T.built_term (by intro h; contradiction) finish.sorted (.var supi) (by rfl)
  have coreBuilt := T.built_term (by intro h; contradiction) finish.sorted (.var cn) (by rfl)
  by_cases direct : Disclosure ex (cls (e.subst supi)) "K_AMF" (m.value e.base)
  · exact Or.inr (Or.inl (honestDisclosure userBuilt sub finalEq userHonest direct))
  by_cases old : Disclosure ex (cls (e.subst supi)) "K_AMF" e.base
  · exact Or.inr (Or.inr (Or.inl (honestDisclosure userBuilt sub oldEq userHonest old)))
  have unlearnedKey (blocked : Blocked .keep e) : ¬ Known ex (cls q) := by
    have parent : Shielded e .keep := protectAmf ok e .keep old blocked
    cases m
    · exact finalEq ▸ kdfUnknown ok parent
    · have safe : Shielded e .change := protectAmf ok e .change direct (blockRekey e parent)
      exact finalEq ▸ kdfUnknown ok safe
  by_cases seedRev : Seaf.Rev ex (cls (e.subst cn)) (e.subst key)
  · have sr := honestDisclosure coreBuilt owner seed coreHonest seedRev
    by_cases idRev : Released ex (e.subst supi)
    · exact Or.inr (Or.inr (Or.inr ⟨sr,Or.inl (honestDisclosure userBuilt sub userEq userHonest idRev)⟩))
    by_cases home : HomeCompromise ex (cls (e.subst supi))
    · apply Or.inr ∘ Or.inr ∘ Or.inr
      refine ⟨sr,Or.inr ?_⟩
      change HomeCompromise ex (cls s)
      rwa [← userEq]
    exact Or.inl (unlearnedKey (blockSubscriber ok e idRev home))
  · exact Or.inl (unlearnedKey (blockSeed ok e seedRev))

end «5G_n2_handover»
