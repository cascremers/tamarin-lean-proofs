import Distribution.examples.wisec21_5G_handover.intra_5G.xn._5G_handover.TraceTheory
import Distribution.examples.wisec21_5G_handover.intra_5G.xn._5G_handover.HandoverXnStarInvariant

namespace «5G_xn_handover»
open Tamarin.Semantics KeySecurity
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

/-- The UE emits the target-key claim when it accepts registration. -/
private theorem starEmitter {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {p : M} {t : Rat} (seen : ex.trace.actionOccursAt (row "Secret" [cls (tag "K_gNB_star" p)]) t) :
    ∃ σ i, Execution.Fired T ex i R[33] σ ∧ t = ((i+1 : Nat) : Rat) ∧ cls (star σ) = cls p := by
  obtain ⟨ep,mem,σ,i,fired,time,eq⟩ := Execution.fired_of_action valid seen
  change ep ∈ [(R[20],R[20].actions[9]),(R[21],R[21].actions[9]),(R[33],R[33].actions[2]),
    (R[33],R[33].actions[3]),(R[33],R[33].actions[4]),(R[33],R[33].actions[5])] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals have field := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) eq)
  all_goals first
    | exact ⟨σ,i,fired,time,(tagParts (s := "K_gNB_star") (t := "K_gNB_star") field).2⟩
    | exact False.elim ((by decide : "K_gNB".toUTF8 ≠ "K_gNB_star".toUTF8) (tagParts (s := "K_gNB") (t := "K_gNB_star") field).1)
    | exact False.elim ((by decide : "K_SEAF".toUTF8 ≠ "K_gNB_star".toUTF8) (tagParts (s := "K_SEAF") (t := "K_gNB_star") field).1)
    | exact False.elim ((by decide : "SUPI".toUTF8 ≠ "K_gNB_star".toUTF8) (tagParts (s := "SUPI") (t := "K_gNB_star") field).1)
    | exact False.elim ((by decide : "K_AMF".toUTF8 ≠ "K_gNB_star".toUTF8) (tagParts (s := "K_AMF") (t := "K_gNB_star") field).1)

private abbrev HonestRev (ex : Exe) (t : Rat) (label : String) (m : M) :=
  ∃ x : M, x.Built T.sig ∧ ∃ k, ex.trace.actionOccursAt (row "Rev" [cls x,cls (tag label m)]) k ∧
    ex.trace.actionOccursAt (row "Honest" [cls x]) t

private theorem honestDisclosure {ex : Exe} {t : Rat} {owner : Q} {actor x y : M} {label}
    (built : actor.Built T.sig) (ownerEq : owner = cls actor) (same : cls x = cls y)
    (honest : ex.trace.actionOccursAt (row "Honest" [cls actor]) t) (disclosed : Rev ex owner label x) :
    HonestRev ex t label y := by
  obtain ⟨u,rev⟩ := disclosed
  have tagEq : cls (tag label x) = cls (tag label y) := pairClassCong rfl same
  rw [ownerEq,tagEq] at rev
  exact ⟨actor,built,u,rev,honest⟩

private theorem derivation {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {p q r s : M} {u : Rat}
    (seen : ex.trace.actionOccursAt (row "KeyDerived" [cls (tag "K_gNB_star" r),cls p,cls q,cls s]) u) :
    ∃ (e : Epoch ex) (l : Handover) (n : M), cls (e.subst seed) = cls p ∧ cls e.kamf = cls q ∧
      cls (e.subst supi) = cls s ∧ cls (l.child e n) = cls r := by
  obtain ⟨ep,found,σ,i,fire,_,eq⟩ := Execution.fired_of_action valid seen
  change ep ∈ [(R[7],R[7].actions[3]),(R[7],R[7].actions[4]),(R[20],R[20].actions[1]),
    (R[21],R[21].actions[1]),(R[34],R[34].actions[4]),(R[34],R[34].actions[5])] at found
  simp only [List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals have col (n : Nat) := congrArg (fun f : GFact FV PV E => f.args[n]?) eq
  all_goals first
    | exact False.elim ((by decide : "K_AMF".toUTF8 ≠ "K_gNB_star".toUTF8) (tagParts (s := "K_AMF") (t := "K_gNB_star") (Option.some.inj (col 0))).1)
    | exact False.elim ((by decide : "K_gNB".toUTF8 ≠ "K_gNB_star".toUTF8) (tagParts (s := "K_gNB") (t := "K_gNB_star") (Option.some.inj (col 0))).1)
    | skip
  all_goals have key := (tagParts (s := "K_gNB_star") (t := "K_gNB_star") (Option.some.inj (col 0))).2
  · obtain ⟨e,sub,base,amf,parent⟩ := starStart valid .horizontal fire
    exact ⟨e,.horizontal,σ target,base.trans (Option.some.inj (col 1)),amf.trans (Option.some.inj (col 2)),
      sub.trans (Option.some.inj (col 3)),(kCong parent rfl).trans key⟩
  · obtain ⟨e,sub,base,amf,parent⟩ := starStart valid .vertical fire
    exact ⟨e,.vertical,σ target,base.trans (Option.some.inj (col 1)),amf.trans (Option.some.inj (col 2)),
      sub.trans (Option.some.inj (col 3)),(kCong parent rfl).trans key⟩

private theorem boundParent {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {r t : M} {u : Rat}
    (seen : ex.trace.actionOccursAt (row "Bind" [cls (tag "K_gNB_star" r),cls t]) u) : ∃ node : M, cls r = cls (kd t node) := by
  obtain ⟨ep,mem,σ,i,_,_,eq⟩ := Execution.fired_of_action valid seen
  change ep ∈ [(R[20],R[20].actions[2]),(R[21],R[21].actions[2])] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  all_goals
    have col (n : Nat) := congrArg (fun f : GFact FV PV E => f.args[n]?) eq
    exact ⟨σ target,(tagParts (s := "K_gNB_star") (t := "K_gNB_star") (Option.some.inj (col 0))).2.symm.trans
      (kCong (Option.some.inj (col 1)) rfl)⟩

/-- The Xn target key is secret until a listed credential is disclosed or
the channel carrying the request to the honest target is compromised. -/
theorem secret_k_gnb_star_proof : secret_k_gnb_star := by
  classical
  intro tr adm θ ht p hp q hq r hr s hs t hT u v premise
  obtain ⟨ex,ok,rfl⟩ := adm.1
  obtain ⟨claim,derived,bind⟩ := premise
  obtain ⟨σ,i,finish,rfl,keyEq⟩ := starEmitter ok (p := r) claim
  obtain ⟨e,m,owner,shape⟩ := starFinish ok finish
  obtain ⟨b,n,node,pEq,qEq,sEq,rEq⟩ := derivation ok (p := p) (q := q) (r := r) (s := s) derived
  have finalEq := shape.trans keyEq
  have parents := (fieldsK (finalEq.trans rEq.symm)).1
  have same := (fieldsK parents).1
  have amfEq := same.trans qEq
  have seedEq := (fieldsK same).1.trans pEq
  have userEq := (fieldsK same).2.trans sEq
  obtain ⟨node',binding⟩ := boundParent ok (r := r) (t := t) bind
  have hopEq := (fieldsK (finalEq.trans binding)).1
  obtain ⟨τ,j,created,user⟩ := userOrigin ok finish
  have userBuilt := T.built_term (by intro h; contradiction) finish.sorted (.var supi) rfl
  have ranBuilt := T.built_term (by intro h; contradiction) finish.sorted (.var target) rfl
  have userHonest := (finish.firingAt ok).action R[33].actions[8] (List.getElem_mem ..)
  have ranHonest := (finish.firingAt ok).action R[33].actions[6] (List.getElem_mem ..)
  by_cases direct : Rev ex (cls (σ target)) "K_gNB" (m.child e (σ target))
  · exact Or.inr (Or.inl (honestDisclosure ranBuilt rfl finalEq ranHonest direct))
  by_cases amf : Rev ex (cls (e.subst supi)) "K_AMF" e.kamf
  · exact Or.inr (Or.inr (Or.inl (honestDisclosure userBuilt owner amfEq userHonest amf)))
  by_cases hop : Rev ex (cls (e.subst supi)) m.label (m.parent e)
  · obtain ⟨actor,built,k,rev,honest⟩ := honestDisclosure userBuilt owner hopEq userHonest hop
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨actor,built,.pub m.label.toUTF8,.pub _,k,rev,honest⟩))))
  by_cases chan : ChannelRelease ex (cls (σ target))
  · obtain ⟨k,rev⟩ := chan
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨σ target,ranBuilt,k,rev,ranHonest⟩))))
  have unknown (blocked : MissingInput e) : ¬ Known ex (cls r) :=
    finalEq ▸ starUnknown ok e m finish direct hop chan amf blocked
  by_cases seedRev : Rev ex (cls (e.subst supi)) "K_SEAF" (e.subst seed)
  · by_cases idRev : Rev ex (cls (e.subst supi)) "SUPI" (e.subst supi)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨honestDisclosure userBuilt owner seedEq userHonest seedRev,
        honestDisclosure userBuilt owner userEq userHonest idRev⟩)))
    · exact Or.inl (unknown (blockSubscriber ok e created (user.trans owner.symm) idRev))
  · exact Or.inl (unknown (blockSeed ok e seedRev))

end «5G_xn_handover»
