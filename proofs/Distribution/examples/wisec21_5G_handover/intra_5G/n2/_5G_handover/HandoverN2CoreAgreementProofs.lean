import Distribution.examples.wisec21_5G_handover.intra_5G.n2._5G_handover.TraceTheory
import Distribution.examples.wisec21_5G_handover.intra_5G.n2._5G_handover.HandoverN2RegistrationCipher

namespace «5G_n2_handover»
open Tamarin.Semantics Amf Seaf Subscriber
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

private theorem coreCommit {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {a b k : M} {t : Rat}
    (seen : ex.trace.actionOccursAt (row "Commit" [cls a,cls b,cls (coreAgreement k)]) t) :
    ∃ σ i, Execution.Fired T ex i R[39] σ ∧ t = ((i+1 : Nat) : Rat) ∧ cls (σ cn) = cls a ∧
      cls (σ supi) = cls b ∧ cls (amf σ) = cls k := by
  obtain ⟨ep,found,σ,i,fire,time,eq⟩ := Execution.fired_of_action valid seen
  change ep ∈ [(R[23],R[23].actions[4]),(R[23],R[23].actions[6]),(R[24],R[24].actions[5]),
    (R[24],R[24].actions[7]),(R[27],R[27].actions[0]),(R[39],R[39].actions[1])] at found
  simp only [List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals have col (n : Nat) := congrArg (fun f : GFact FV PV E => f.args[n]?) eq
  all_goals have last := Option.some.inj (col 2)
  all_goals first
    | exact False.elim ((by decide : "UE".toUTF8 ≠ "CN".toUTF8) (Amf.tagParts (s := "UE") (t := "CN") last).1)
    | exact False.elim ((by decide : "TRAN".toUTF8 ≠ "CN".toUTF8) (Amf.tagParts (s := "TRAN") (t := "CN") last).1)
    | exact ⟨σ,i,fire,time,Option.some.inj (col 0),Option.some.inj (col 1),
        (Amf.tagParts (s := "K_AMF") (t := "K_AMF") (Amf.tagParts (s := "UE") (t := "UE")
          (Amf.tagParts (s := "CN") (t := "CN") last).2).2).2⟩

abbrev Compromised (ex : Exe) (time : Rat) := ∃ x : M, x.Built T.sig ∧ ∃ data : M, data.Built T.sig ∧ ∃ u,
  ex.trace.actionOccursAt (row "Rev" [cls x,cls data]) u ∧ ex.trace.actionOccursAt (row "Honest" [cls x]) time

theorem shieldForAgreement {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (e : Basis ex)
    (m : Mode) {time : Rat} (quiet : ¬ Compromised ex time)
    (user : ex.trace.actionOccursAt (row "Honest" [cls (e.subst supi)]) time)
    (core : ex.trace.actionOccursAt (row "Honest" [cls (e.subst cn)]) time) : Shielded e m := by
  have ub := T.built_term (by intro h; contradiction) e.made.sorted (.var supi) rfl
  have cb := T.built_term (by intro h; contradiction) e.made.sorted (.var cn) rfl
  have blocked : Blocked .keep e := by
    apply blockSeed valid e
    rintro ⟨u,rev⟩
    exact quiet ⟨e.subst cn,cb,tag "K_SEAF" (e.subst key),T.built_term (by intro h; contradiction) e.made.sorted
      (.app "pair" [.pub "K_SEAF",.var key]) (by decide +kernel),u,rev,core⟩
  have silent (n : Mode) : Quiet n e := by
    rintro ⟨u,rev⟩
    have built : (tag "K_AMF" (n.value e.base)).Built T.sig := by
      cases n
      · exact T.built_term (by intro h; contradiction) e.made.sorted
          (.app "pair" [.pub "K_AMF",.app "KDF" [.var key,.var supi]]) (by decide +kernel)
      · exact T.built_term (by intro h; contradiction) e.made.sorted
          (.app "pair" [.pub "K_AMF",.app "KDF" [.app "KDF" [.var key,.var supi],.pub "0x01"]]) (by decide +kernel)
    exact quiet ⟨e.subst supi,ub,_,built,u,rev,user⟩
  have base : Shielded e .keep := protectAmf valid e .keep (silent .keep) blocked
  cases m
  · exact @base
  · intro j r σ step p h; exact protectAmf valid e .change (silent .change) (blockRekey e base) step p h

/-- A core registration commit authenticates a UE run under the same AMF
key. Linearity bounds commitments for that key across both branches. -/
theorem injectiveagreement_cn_ue_k_amf_proof : injectiveagreement_cn_ue_k_amf := by
  classical
  intro tr adm θ ht a ha b hb k hk t seen
  obtain ⟨ex,ok,rfl⟩ := adm.1
  obtain ⟨σ,i,finish,rfl,core,user,keyEq⟩ := coreCommit ok (a := a) (b := b) (k := k) seen
  by_cases rev : Compromised ex ((i+1 : Nat) : Rat)
  · exact Or.inr rev
  obtain ⟨e,m,owner,sub,_,value⟩ := coreBasis ok finish (.inl rfl)
  have userHonest := (finish.firingAt ok).action R[39].actions[4] (List.getElem_mem ..)
  have coreHonest := (finish.firingAt ok).action R[39].actions[5] (List.getElem_mem ..)
  have safe : Shielded e m := shieldForAgreement ok e m rev (sub.symm ▸ userHonest) (owner.symm ▸ coreHonest)
  obtain ⟨j,event⟩ := registrationAuthenticated ok finish e m value.symm safe
  rw [sub.trans user,owner.trans core,agreementCong "CN" "UE" "K_AMF" (value.trans keyEq)] at event
  refine Or.inl ⟨j,event,?_⟩
  rintro ⟨a',_,b',_,v,again,ne⟩
  obtain ⟨τ,u,other,rfl,_,_,otherKey⟩ := coreCommit ok (a := a') (b := b') (k := k) again
  have same := oneRegistration ok other finish (otherKey.trans keyEq.symm)
  exact ne (show ((u+1 : Nat) : Rat) = ((i+1 : Nat) : Rat) by rw [same])

end «5G_n2_handover»
