import Distribution.examples.wisec21_5G_handover.intra_5G.n2._5G_handover.TraceTheory
import Distribution.examples.wisec21_5G_handover.intra_5G.n2._5G_handover.HandoverN2TargetExchange

namespace «5G_n2_handover»
open Tamarin.Semantics Amf Seaf Subscriber
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

abbrev userTarget := agreement "UE" "TRAN" "K_gNB_star"
def userParent (m : Mode) (σ : GSubst FV PV) := match m with
  | .keep => kd (amf σ) (kd (amf σ) (nh σ))
  | .change => kd (kd (amf σ) rekey) count
abbrev userChild (m : Mode) (σ : GSubst FV PV) := kd (userParent m σ) (σ tran)

theorem userParentShape {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ} (m : Mode)
    (user : Execution.Fired T ex i m.user σ) (e : Basis ex)
    (base : cls e.base = cls (amf σ)) (radio : cls e.radio = cls (msg σ "K_gNB")) :
    cls (m.parent e) = cls (userParent m σ) := by
  cases m
  · exact kCong base (kCong base (radio.trans (userHop valid user).symm))
  · exact kCong (kCong base rfl) rfl

theorem parentCong {ex : Exe} (m : Mode) {a b : Basis ex} (base : cls a.base = cls b.base) :
    cls (m.parent a) = cls (m.parent b) := by
  cases m
  · exact kCong base (kCong base (kCong base rfl))
  · exact kCong (kCong base rfl) rfl

private theorem targetCommit {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {a b k : M} {t : Rat}
    (seen : ex.trace.actionOccursAt (row "Commit" [cls a,cls b,cls (userTarget k)]) t) :
    ∃ (l : Mode), ∃ σ i, Execution.Fired T ex i l.user σ ∧ t = ((i+1 : Nat) : Rat) ∧ cls (σ supi) = cls a ∧
      cls (σ tran) = cls b ∧ cls (userChild l σ) = cls k := by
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
    | exact False.elim ((by decide : "CN".toUTF8 ≠ "TRAN".toUTF8) (Amf.tagParts (s := "CN") (t := "TRAN") (Amf.tagParts (s := "UE") (t := "UE") last).2).1)
    | skip
  all_goals have key := (Amf.tagParts (s := "K_gNB_star") (t := "K_gNB_star") (Amf.tagParts (s := "TRAN") (t := "TRAN")
    (Amf.tagParts (s := "UE") (t := "UE") last).2).2).2
  · exact ⟨.keep,σ,i,fire,time,Option.some.inj (col 0),Option.some.inj (col 1),key⟩
  · exact ⟨.change,σ,i,fire,time,Option.some.inj (col 0),Option.some.inj (col 1),key⟩

theorem channelPrivate {ex : Exe} {t : Rat} {x : M} (quiet : ¬ Compromised ex t)
    (built : x.Built T.sig) (honest : Honest ex t x) : ¬ ChannelRelease ex (cls x) := by
  rintro ⟨u,rev⟩
  exact quiet ⟨x,built,lit "secureChannel",.pub _,u,rev,honest⟩

/-- The authenticated serving command leads back to the target acknowledgment.
Its request fixes the target, subscriber and branch-specific parent of the key. -/
theorem injectiveagreement_ue_tran_k_gnb_star_proof : injectiveagreement_ue_tran_k_gnb_star := by
  classical
  intro tr adm θ ht a ha b hb k hk t seen
  obtain ⟨ex,ok,rfl⟩ := adm.1
  obtain ⟨m,σ,i,f,rfl,user,node,keyEq⟩ := targetCommit ok (a := a) (b := b) (k := k) seen
  obtain ⟨e,sub,seed,base,rad,core⟩ := userAtStart ok m f
  have shape := userParentShape ok m f e base rad
  have actual := (kCong shape rfl).trans keyEq
  by_cases rev : Compromised ex ((i+1 : Nat) : Rat)
  · exact Or.inr rev
  obtain ⟨path,δ,v,sent,old,nodeEq⟩ := userCommandSource ok m f e sub core rad rev
  have dest := nodeEq.symm.trans (servingTarget ok sent e old)
  obtain ⟨_,ch,_,th⟩ := userHonesty ok m f
  have coreBuilt := T.built_term (by intro h; contradiction) f.sorted (.var cn) rfl
  have ranBuilt := T.built_term (by intro h; contradiction) f.sorted (.var tran) rfl
  obtain ⟨τ,j,peer,who,id,kind⟩ := peerAtCommand ok path (core.symm ▸ channelPrivate rev coreBuilt ch)
  have atNode := who.trans dest.symm
  obtain ⟨l,ρ,_,sentReq,pdu,flag,parent⟩ := targetRequest ok peer (atNode.symm ▸ channelPrivate rev ranBuilt th)
  obtain rfl := flagMode (flag.trans kind)
  obtain ⟨z,fields⟩ := coreStart ok l sentReq
  have fixed := sessionBasis ok (fields.session.trans (pdu.trans id))
  have parentEq := parent.symm.trans ((coreParent fields l).symm.trans (parentCong l (kCong fixed (sameUser ok fixed))))
  have subscriber := (targetSubscriber ok e peer id.symm).symm.trans (sub.trans user)
  have event := (peer.firingAt ok).action R[19].actions[0] (List.getElem_mem ..)
  change ex.trace.actionOccursAt (row "Running" [cls (τ tran),cls (τ supi),cls (userTarget (kd (nh τ) (τ tran)))]) _ at event
  rw [atNode.trans node,subscriber,agreementCong "UE" "TRAN" "K_gNB_star" ((kCong parentEq atNode).trans actual)] at event
  refine Or.inl ⟨_,event,?_⟩
  rintro ⟨a',_,b',_,v,again,ne⟩
  obtain ⟨n,γ,u,other,rfl,_,_,otherKey⟩ := targetCommit ok (a := a') (b := b') (k := k) again
  obtain ⟨z,_,otherSeed,otherBase,otherRadio,_⟩ := userAtStart ok n other
  have rhs := (kCong (userParentShape ok n other z otherBase otherRadio) rfl).trans otherKey
  have same := (decode (fieldsK (fieldsK (rhs.trans actual.symm)).1).1).2.1
  have time := oneUserCommand ok n l other f (otherSeed.symm.trans (same.trans seed))
  exact ne (show ((u+1 : Nat) : Rat) = ((i+1 : Nat) : Rat) by rw [time])

end «5G_n2_handover»
