import Distribution.examples.wisec21_5G_handover.intra_5G.n2._5G_handover.TraceTheory
import Distribution.examples.wisec21_5G_handover.intra_5G.n2._5G_handover.HandoverN2StarInvariant
import Distribution.examples.wisec21_5G_handover.intra_5G.n2._5G_handover.HandoverN2RadioSecrecyProofs

namespace «5G_n2_handover»
open Tamarin.Semantics Amf Seaf Subscriber
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

/-- Only the core network completing context release emits this secrecy claim. -/
private theorem starEmitter {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {p : M} {t : Rat} (seen : ex.trace.actionOccursAt (row "Secret" [cls (tag "K_gNB_star" p)]) t) :
    ∃ σ i, Execution.Fired T ex i R[43] σ ∧ t = ((i+1 : Nat) : Rat) ∧ cls (star σ) = cls p := by
  obtain ⟨ep,mem,σ,i,fired,time,eq⟩ := Execution.fired_of_action valid seen
  change ep ∈ [(R[23],R[23].actions[11]),(R[24],R[24].actions[12]),(R[43],R[43].actions[2]),
    (R[43],R[43].actions[3]),(R[43],R[43].actions[4]),(R[43],R[43].actions[5])] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals have field := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) eq)
  all_goals first
    | exact ⟨σ,i,fired,time,(Amf.tagParts (s := "K_gNB_star") (t := "K_gNB_star") field).2⟩
    | exact False.elim ((by decide : "K_gNB".toUTF8 ≠ "K_gNB_star".toUTF8) (Amf.tagParts (s := "K_gNB") (t := "K_gNB_star") field).1)
    | exact False.elim ((by decide : "K_SEAF".toUTF8 ≠ "K_gNB_star".toUTF8) (Amf.tagParts (s := "K_SEAF") (t := "K_gNB_star") field).1)
    | exact False.elim ((by decide : "SUPI".toUTF8 ≠ "K_gNB_star".toUTF8) (Amf.tagParts (s := "SUPI") (t := "K_gNB_star") field).1)
    | exact False.elim ((by decide : "K_AMF".toUTF8 ≠ "K_gNB_star".toUTF8) (Amf.tagParts (s := "K_AMF") (t := "K_gNB_star") field).1)

private abbrev AmfEvent (ex : Exe) (q p b s : Q) :=
  ∃ k, ex.trace.actionOccursAt (row "KeyDerived" [q,p,b,s]) k
private theorem starDerivation {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {p q r s : M} {t : Rat}
    (seen : ex.trace.actionOccursAt (row "KeyDerived" [cls (tag "K_gNB_star" r),cls p,cls q,cls s]) t) :
    ∃ (e : Basis ex) (m : Mode) (node : M), cls (e.subst key) = cls p ∧ cls (m.value e.base) = cls q ∧
      cls (e.subst supi) = cls s ∧ cls (m.starKey e node) = cls r ∧
      AmfEvent ex (cls (tag "K_AMF" q)) (cls p) (cls e.base) (cls s) := by
  obtain ⟨ep,found,σ,i,fire,_,eq⟩ := Execution.fired_of_action valid seen
  change ep ∈ [(R[8],R[8].actions[4]),(R[8],R[8].actions[5]),(R[18],R[18].actions[2]),
    (R[23],R[23].actions[1]),(R[24],R[24].actions[1]),(R[24],R[24].actions[2]),
    (R[44],R[44].actions[4]),(R[44],R[44].actions[5])] at found
  simp only [List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals have col (n : Nat) := congrArg (fun f : GFact FV PV E => f.args[n]?) eq
  all_goals first
    | exact False.elim ((by decide : "K_gNB".toUTF8 ≠ "K_gNB_star".toUTF8) (Amf.tagParts (s := "K_gNB") (t := "K_gNB_star") (Option.some.inj (col 0))).1)
    | exact False.elim ((by decide : "K_AMF".toUTF8 ≠ "K_gNB_star".toUTF8) (Amf.tagParts (s := "K_AMF") (t := "K_gNB_star") (Option.some.inj (col 0))).1)
    | skip
  all_goals have starEq := (Amf.tagParts (s := "K_gNB_star") (t := "K_gNB_star") (Option.some.inj (col 0))).2
  · obtain ⟨e,sub,seed,base,rad,_⟩ := userAtStart valid .keep fire
    have old := rad.trans (userHop valid fire).symm
    have pEq := seed.trans (Option.some.inj (col 1))
    have qEq := base.trans (Option.some.inj (col 2))
    have sEq := sub.trans (Option.some.inj (col 3))
    refine ⟨e,.keep,σ tran,pEq,qEq,sEq,(kCong (kCong base (kCong base old)) rfl).trans starEq,?_⟩
    obtain ⟨k,event⟩ := basisDerived valid e
    have tagEq : cls (tag "K_AMF" e.base) = cls (tag "K_AMF" q) := pairClassCong rfl qEq
    exact ⟨k,by rwa [← tagEq,← pEq,← sEq]⟩
  · obtain ⟨e,sub,seed,base,_⟩ := userAtStart valid .change fire
    have pEq : cls (σ key) = cls p := Option.some.inj (col 1)
    have qEq : cls (kd (amf σ) rekey) = cls q := Option.some.inj (col 2)
    have sEq : cls (σ supi) = cls s := Option.some.inj (col 3)
    refine ⟨e,.change,σ tran,seed.trans pEq,(kCong base rfl).trans qEq,sub.trans sEq,
      (kCong (kCong (kCong base rfl) rfl) rfl).trans starEq,?_⟩
    have event := (fire.firingAt valid).action R[24].actions[1] (List.getElem_mem ..)
    change ex.trace.actionOccursAt (row "KeyDerived" [cls (tag "K_AMF" (kd (amf σ) rekey)),cls (σ key),cls (amf σ),cls (σ supi)]) _ at event
    have tagEq : cls (tag "K_AMF" (kd (amf σ) rekey)) = cls (tag "K_AMF" q) := pairClassCong rfl qEq
    rw [tagEq,pEq,← base,sEq] at event
    exact ⟨_,event⟩

private theorem boundParent {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {r t : M} {u : Rat}
    (seen : ex.trace.actionOccursAt (row "Bind" [cls (tag "K_gNB_star" r),cls t]) u) : ∃ node : M, cls r = cls (kd t node) := by
  obtain ⟨ep,mem,σ,i,_,_,eq⟩ := Execution.fired_of_action valid seen
  change ep ∈ [(R[23],R[23].actions[2]),(R[24],R[24].actions[3])] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  all_goals
    have col (n : Nat) := congrArg (fun f : GFact FV PV E => f.args[n]?) eq
    exact ⟨σ tran,(Amf.tagParts (s := "K_gNB_star") (t := "K_gNB_star") (Option.some.inj (col 0))).2.symm.trans
      (kCong (Option.some.inj (col 1)) rfl)⟩

/-- The target radio key is protected through both handover branches. A
disclosure of the next-hop key or of its core-network channel is attributed to
an actor marked honest at completion. -/
theorem secret_k_gnb_star_proof : secret_k_gnb_star := by
  classical
  intro tr adm θ ht p hp q hq r hr s hs t hT u v premise
  obtain ⟨ex,ok,rfl⟩ := adm.1
  obtain ⟨claim,derived,bind⟩ := premise
  obtain ⟨σ,i,finish,rfl,keyEq⟩ := starEmitter ok (p := r) claim
  obtain ⟨e,m,owner,sub,shape⟩ := starAtFinish ok finish
  obtain ⟨b,n,node,pEq,qEq,sEq,rEq,k,event⟩ := starDerivation ok (p := p) (q := q) (r := r) (s := s) derived
  have finalEq := shape.trans keyEq
  have parents := (fieldsK (finalEq.trans rEq.symm)).1
  obtain ⟨rfl,seedEq,idEq⟩ := decode (fieldsK parents).1
  have baseEq := kCong seedEq idEq
  have newEq := (fieldsK parents).1.trans qEq
  have seed := seedEq.trans pEq
  have userEq := idEq.trans sEq
  obtain ⟨node',binding⟩ := boundParent ok (r := r) (t := t) bind
  have hopEq := (fieldsK (finalEq.trans binding)).1
  let time := ((i+1 : Nat) : Rat)
  have cnBuilt := T.built_term (by intro h; contradiction) finish.sorted (.var cn) (by rfl)
  have tranBuilt := T.built_term (by intro h; contradiction) finish.sorted (.var tran) (by rfl)
  have supiBuilt := T.built_term (by intro h; contradiction) finish.sorted (.var supi) (by rfl)
  have userHonest := (finish.firingAt ok).action R[43].actions[8] (List.getElem_mem ..)
  have coreHonest := (finish.firingAt ok).action R[43].actions[9] (List.getElem_mem ..)
  have ranHonest := (finish.firingAt ok).action R[43].actions[6] (List.getElem_mem ..)
  by_cases direct : Disclosure ex (cls (σ tran)) "K_gNB" (m.starKey e (σ tran))
  · exact Or.inr (Or.inl (honestDisclosure (tranBuilt) rfl finalEq ranHonest direct))
  have proofOfKey (leak : HonestRev ex time "K_AMF" q ∨ HonestRev ex time "K_AMF" b.base) :
      ∃ a : M, a.Built T.sig ∧ ∃ x : M, x.Built T.sig ∧ ∃ c : M, c.Built T.sig ∧ ∃ k,
        ex.trace.actionOccursAt (row "KeyDerived" [cls (tag "K_AMF" q),cls a,cls x,cls c]) k ∧
        (HonestRev ex time "K_AMF" q ∨ HonestRev ex time "K_AMF" x) := by
    have built : b.base.Built T.sig := T.built_term (by intro h; contradiction) b.made.sorted
      (.app "KDF" [.var key,.var supi]) (by decide +kernel)
    exact ⟨p,hp,b.base,built,s,hs,k,event,leak⟩
  by_cases amf : Disclosure ex (cls (e.subst supi)) "K_AMF" (m.value e.base)
  · exact Or.inr (Or.inr (Or.inl (proofOfKey (.inl (honestDisclosure (supiBuilt) sub newEq userHonest amf)))))
  by_cases old : Disclosure ex (cls (e.subst supi)) "K_AMF" e.base
  · exact Or.inr (Or.inr (Or.inl (proofOfKey (.inr (honestDisclosure (supiBuilt) sub baseEq userHonest old)))))
  by_cases hop : Disclosure ex (cls (e.subst cn)) "NH" (m.parent e)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (honestDisclosure (cnBuilt) owner hopEq coreHonest hop)))))
  by_cases channel : ChannelRelease ex (cls (e.subst cn))
  · obtain ⟨z,release⟩ := channel
    rw [owner] at release
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨σ cn,cnBuilt,z,release,coreHonest⟩))))
  have unknown (blocked : Blocked .keep e) : ¬ Known ex (cls r) := by
    have base : Shielded e .keep := protectAmf ok e .keep old blocked
    apply finalEq ▸ starUnknown ok e m finish direct hop channel
    cases m
    · exact base
    · exact protectAmf ok e .change amf (blockRekey e base)
  by_cases seedRev : Seaf.Rev ex (cls (e.subst cn)) (e.subst key)
  · have sr := honestDisclosure (cnBuilt) owner seed coreHonest seedRev
    by_cases idRev : Released ex (e.subst supi)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨sr,Or.inl (honestDisclosure (supiBuilt) sub userEq userHonest idRev)⟩)))
    by_cases home : HomeCompromise ex (cls (e.subst supi))
    · apply Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inl
      refine ⟨sr,Or.inr ?_⟩
      change HomeCompromise ex (cls s)
      rwa [← userEq]
    exact Or.inl (unknown (blockSubscriber ok e idRev home))
  · exact Or.inl (unknown (blockSeed ok e seedRev))

end «5G_n2_handover»
