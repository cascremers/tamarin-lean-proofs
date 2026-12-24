import Distribution.examples.wisec21_5G_handover.intra_5G.n2._5G_handover.TraceTheory
import Distribution.examples.wisec21_5G_handover.intra_5G.n2._5G_handover.HandoverN2TargetConfirmation
import Distribution.examples.wisec21_5G_handover.intra_5G.n2._5G_handover.HandoverN2TargetUniqueness

namespace «5G_n2_handover»
open Tamarin.Semantics Amf Seaf Subscriber Exposure ConstructorOccurrence
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

private abbrev targetUser := agreement "TRAN" "UE" "K_gNB_star"
private theorem ranCommit {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {a b k : M} {t : Rat}
    (seen : ex.trace.actionOccursAt (row "Commit" [cls a,cls b,cls (targetUser k)]) t) :
    ∃ σ i, Execution.Fired T ex i R[27] σ ∧ t = ((i+1 : Nat) : Rat) ∧ cls (σ tran) = cls a ∧
      cls (σ supi) = cls b ∧ cls (star σ) = cls k := by
  obtain ⟨ep,found,σ,i,fire,time,eq⟩ := Execution.fired_of_action valid seen
  change ep ∈ [(R[23],R[23].actions[4]),(R[23],R[23].actions[6]),(R[24],R[24].actions[5]),
    (R[24],R[24].actions[7]),(R[27],R[27].actions[0]),(R[39],R[39].actions[1])] at found
  simp only [List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals have col (n : Nat) := congrArg (fun f : GFact FV PV E => f.args[n]?) eq
  all_goals have last := Option.some.inj (col 2)
  all_goals first
    | exact False.elim ((by decide : "UE".toUTF8 ≠ "TRAN".toUTF8) (Amf.tagParts (s := "UE") (t := "TRAN") last).1)
    | exact False.elim ((by decide : "CN".toUTF8 ≠ "TRAN".toUTF8) (Amf.tagParts (s := "CN") (t := "TRAN") last).1)
    | exact ⟨σ,i,fire,time,Option.some.inj (col 0),Option.some.inj (col 1),
        (Amf.tagParts (s := "K_gNB_star") (t := "K_gNB_star") (Amf.tagParts (s := "UE") (t := "UE")
          (Amf.tagParts (s := "TRAN") (t := "TRAN") last).2).2).2⟩

private theorem builtTwo (f : String) (x y : M) (h : T.sig.hasSym f 2 = true)
    (hx : x.Built T.sig) (hy : y.Built T.sig) : Msg.Built T.sig (.app f [x,y]) := by
  apply Msg.Built.app _ _ h
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl <;> assumption

private theorem parentBuilt {ex : Exe} (e : Basis ex) (m : Mode) : (m.parent e).Built T.sig := by
  have base : e.base.Built T.sig := T.built_term (by intro h; contradiction) e.made.sorted (.app "KDF" [.var key,.var supi]) (by decide +kernel)
  have build {x y : M} := @builtTwo "KDF" x y (by decide +kernel)
  cases m
  · exact build base (build base (build base (.pub _)))
  · exact build (build base (.pub _)) (.pub _)

/-- The target authenticates the UE's encrypted confirmation. A request
carrying this key has a single linear delivery to the target, so two target
commitments for the same key occur at the same time. -/
theorem injectiveagreement_tran_ue_k_gnb_star_proof : injectiveagreement_tran_ue_k_gnb_star := by
  classical
  intro tr adm θ ht a ha b hb k hk t seen
  obtain ⟨ex,ok,rfl⟩ := adm.1
  obtain ⟨σ,i,f,rfl,node,user,keyEq⟩ := ranCommit ok (a := a) (b := b) (k := k) seen
  by_cases rev : Compromised ex ((i+1 : Nat) : Rat)
  · exact Or.inr rev
  have ranHonest := (f.firingAt ok).action R[27].actions[1] (List.getElem_mem ..)
  have userHonest := (f.firingAt ok).action R[27].actions[3] (List.getElem_mem ..)
  have coreHonest := (f.firingAt ok).action R[27].actions[4] (List.getElem_mem ..)
  have targetBuilt := T.built_term (by intro h; contradiction) f.sorted (.var tran) rfl
  have coreBuilt := T.built_term (by intro h; contradiction) f.sorted (.var cn) rfl
  have privateTarget := channelPrivate rev targetBuilt ranHonest
  obtain ⟨e,m,owner,sub,shape⟩ := targetBasis ok f privateTarget
  have safe : Shielded e m := shieldForAgreement ok e m rev (sub.symm ▸ userHonest) (owner.symm ▸ coreHonest)
  have direct : ¬ Disclosure ex (cls (σ tran)) "K_gNB" (m.starKey e (σ tran)) := by
    rintro ⟨u,release⟩
    have d := builtTwo "KDF" _ _ (by decide +kernel) (parentBuilt e m) targetBuilt
    exact rev ⟨σ tran,targetBuilt,tag "K_gNB" (m.starKey e (σ tran)),
      builtTwo "pair" _ _ (by decide +kernel) (.pub _) d,u,release,ranHonest⟩
  have hop : NextQuiet e m := by
    rintro ⟨u,release⟩
    rw [owner] at release
    exact rev ⟨σ cn,coreBuilt,tag "NH" (m.parent e),
      builtTwo "pair" _ _ (by decide +kernel) (.pub _) (parentBuilt e m),u,release,coreHonest⟩
  obtain ⟨j,event⟩ := confirmationAuthenticated ok f e m shape.symm
    (starProtected ok e m f direct hop (owner.symm ▸ channelPrivate rev coreBuilt coreHonest) safe)
  rw [sub.trans user,node,agreementCong "TRAN" "UE" "K_gNB_star" (shape.trans keyEq)] at event
  refine Or.inl ⟨_,event,?_⟩
  rintro ⟨a',_,b',_,v,again,ne⟩
  obtain ⟨τ,u,other,rfl,_,_,otherKey⟩ := ranCommit ok (a := a') (b := b') (k := k) again
  have time := oneTargetCommit ok e m (σ tran) privateTarget other f (otherKey.trans (shape.trans keyEq).symm) shape.symm
  exact ne (show ((u+1 : Nat) : Rat) = ((i+1 : Nat) : Rat) by rw [time])

end «5G_n2_handover»
