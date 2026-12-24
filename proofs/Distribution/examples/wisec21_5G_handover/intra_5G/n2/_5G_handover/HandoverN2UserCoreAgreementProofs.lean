import Distribution.examples.wisec21_5G_handover.intra_5G.n2._5G_handover.TraceTheory
import Distribution.examples.wisec21_5G_handover.intra_5G.n2._5G_handover.HandoverN2CommandAgreement

namespace «5G_n2_handover»
open Tamarin.Semantics Amf Seaf Subscriber
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

private abbrev userCore := agreement "UE" "CN" "K_AMF"
private theorem userCommit {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {a b k : M} {t : Rat}
    (seen : ex.trace.actionOccursAt (row "Commit" [cls a,cls b,cls (userCore k)]) t) :
    ∃ (l : Mode), ∃ σ i, Execution.Fired T ex i l.user σ ∧ t = ((i+1 : Nat) : Rat) ∧ cls (σ supi) = cls a ∧
      cls (σ cn) = cls b ∧ cls (l.value (amf σ)) = cls k := by
  obtain ⟨ep,found,σ,i,fire,time,eq⟩ := Execution.fired_of_action valid seen
  change ep ∈ [(R[23],R[23].actions[4]),(R[23],R[23].actions[6]),(R[24],R[24].actions[5]),
    (R[24],R[24].actions[7]),(R[27],R[27].actions[0]),(R[39],R[39].actions[1])] at found
  simp only [List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals have col (n : Nat) := congrArg (fun f : GFact FV PV E => f.args[n]?) eq
  all_goals have last := Option.some.inj (col 2)
  all_goals first
    | exact False.elim ((by decide : "TRAN".toUTF8 ≠ "UE".toUTF8) (Amf.tagParts (s := "TRAN") (t := "UE") last).1)
    | exact False.elim ((by decide : "CN".toUTF8 ≠ "UE".toUTF8) (Amf.tagParts (s := "CN") (t := "UE") last).1)
    | exact False.elim ((by decide : "TRAN".toUTF8 ≠ "CN".toUTF8) (Amf.tagParts (s := "TRAN") (t := "CN") (Amf.tagParts (s := "UE") (t := "UE") last).2).1)
    | skip
  all_goals have key := (Amf.tagParts (s := "K_AMF") (t := "K_AMF") (Amf.tagParts (s := "CN") (t := "CN")
    (Amf.tagParts (s := "UE") (t := "UE") last).2).2).2
  · exact ⟨.keep,σ,i,fire,time,Option.some.inj (col 0),Option.some.inj (col 1),key⟩
  · exact ⟨.change,σ,i,fire,time,Option.some.inj (col 0),Option.some.inj (col 1),key⟩

theorem modeCong (m : Mode) {a b : M} (h : cls a = cls b) : cls (m.value a) = cls (m.value b) := by
  cases m <;> first | exact h | exact kCong h rfl

/-- The UE authenticates the CN's forwarding branch on the AMF key. Each
subscription or reset permits one UE handover commitment for that epoch. -/
theorem injectiveagreement_ue_cn_k_amf_proof : injectiveagreement_ue_cn_k_amf := by
  classical
  intro tr adm θ ht a ha b hb k hk t seen
  obtain ⟨ex,ok,rfl⟩ := adm.1
  obtain ⟨m,σ,i,finish,rfl,user,core,keyEq⟩ := userCommit ok (a := a) (b := b) (k := k) seen
  obtain ⟨e,sub,seed,base,rad,owner⟩ := userAtStart ok m finish
  by_cases rev : Compromised ex ((i+1 : Nat) : Rat)
  · exact Or.inr rev
  obtain ⟨path⟩ := userCommand ok m finish e sub owner rad rev
  have event : ex.trace.actionOccursAt (row "Running" [cls (path.forwarder cn),cls (path.forwarder supi),
      cls (userCore (m.value (amf path.forwarder)))]) ((path.atStep+1 : Nat) : Rat) := by
    cases m
    · exact (path.start.firingAt ok).action R[17].actions[2] (List.getElem_mem ..)
    · exact (path.start.firingAt ok).action R[18].actions[3] (List.getElem_mem ..)
  have old := (modeCong m base).trans keyEq
  have new := (modeCong m path.value).trans old
  rw [path.core.trans (owner.trans core),path.user.trans (sub.trans user),agreementCong "UE" "CN" "K_AMF" new] at event
  refine Or.inl ⟨_,event,?_⟩
  rintro ⟨a',_,b',_,v,again,ne⟩
  obtain ⟨n,τ,j,other,rfl,_,_,otherKey⟩ := userCommit ok (a := a') (b := b') (k := k) again
  obtain ⟨z,_,otherSeed,otherBase,_,_⟩ := userAtStart ok n other
  have same := (decode (((modeCong n otherBase).trans otherKey).trans old.symm)).2.1
  have time := oneUserCommand ok n m other finish (otherSeed.symm.trans (same.trans seed))
  exact ne (show ((j+1 : Nat) : Rat) = ((i+1 : Nat) : Rat) by rw [time])

end «5G_n2_handover»
