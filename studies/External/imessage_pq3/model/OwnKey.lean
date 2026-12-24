import External.imessage_pq3.model.SessionEvents
import TamarinDyLean.ProtocolProofs.FiringInduction

namespace iMessagePQ3.OwnKey
open Tamarin.Semantics SessionIndex SessionEvents
variable {tr : Trace FV PV E}
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

private abbrev M := Msg FV PV
noncomputable abbrev J (x : Q) := MsgE.applySym "Just" [x]
private noncomputable abbrev P (x : Q) := MsgE.applySym "pqpk" [x]
private abbrev pq (x : M) : M := .app "pqpk" [x]
private abbrev just (x : M) : M := .app "Just" [x]
private abbrev pickKey (a b : M) : M := .app "default" [a,b]
theorem justClass (x : M) : J (cls x) = cls (just x) := (Msg.cls_app "Just" [x]).symm
private theorem pqClass (x : M) : P (cls x) = cls (pq x) := (Msg.cls_app "pqpk" [x]).symm

def Recorded (tr : Trace FV PV E) (t : Rat) (id me peer pk : Q) :=
  ByTime tr t "KemKeyGen" [id,me,peer,J pk] ∨
    ∃ u, tr.actionOccursAt (row "KemPreKeyGen" [me,pk]) u ∧ u < t

private theorem widen {u t id me peer pk} (fromState : Recorded tr u id me peer pk) (lt : u < t) :
    Recorded tr t id me peer pk := by
  rcases fromState with gen | ⟨v,seen,before⟩
  · exact Or.inl (gen.earlier lt)
  · exact Or.inr ⟨v,seen,Std.lt_trans before lt⟩

private theorem fromPre {t r σ} (fire : FiringAt T tr t r σ) (p : Fact TheoryTerm) (hp : p ∈ r.premises)
    (hn : p.name = "KemPreKey") {id me peer sk : Q} (fields : (p.inst E σ).args = [me,sk]) :
    Recorded tr t id me peer (P sk) := by
  obtain ⟨ep,he,τ,u,lt,prior,eq⟩ := fire.origin p hp
  rw [hn] at he
  change ep ∈ [(R[2],R[2].conclusions[2])] at he
  obtain rfl := List.mem_singleton.mp he
  have data := (congrArg Fact.args eq).trans fields
  change [cls (τ ⟨"A",.pub⟩),cls (τ ⟨"kemPreKey",.fresh⟩)] = [me,sk] at data
  simp only [List.cons.injEq,and_true] at data
  obtain ⟨rfl,rfl⟩ := data
  rw [pqClass]
  exact Or.inr ⟨u,prior.action R[2].actions[3] (List.getElem_mem ..),lt⟩

private def Choices (sk pk : M) :=
  (cls sk = noneKey ∧ cls pk = noneKey) ∨ ∃ a : M, cls sk = cls (just a) ∧ cls pk = cls (just (pq a))

private theorem choices {t r σ} (fire : FiringAt T tr t r σ) (p : Fact TheoryTerm) (hp : p ∈ r.premises)
    (hn : p.name = "NewKemKey") {me peer : Q} {sk pk : M}
    (fields : (p.inst E σ).args = [me,peer,cls sk,cls pk]) : Choices sk pk := by
  obtain ⟨ep,he,τ,u,lt,prior,eq⟩ := fire.origin p hp
  rw [hn] at he
  change ep ∈ [(R[16],R[16].conclusions[0]),(R[17],R[17].conclusions[0])] at he
  have data := (congrArg Fact.args eq).trans fields
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · change [_,_,cls (just (τ ⟨"newKemSk",.fresh⟩)),cls (just (pq (τ ⟨"newKemSk",.fresh⟩)))] =
      [me,peer,cls sk,cls pk] at data
    simp only [List.cons.injEq,and_true] at data
    exact Or.inr ⟨_,data.2.2.1.symm,data.2.2.2.symm⟩
  · change [_,_,noneKey,noneKey] = [me,peer,cls sk,cls pk] at data
    simp only [List.cons.injEq,and_true] at data
    exact Or.inl ⟨data.2.2.1.symm,data.2.2.2.symm⟩

private theorem noneDefault {a : M} (h : cls a = noneKey) (b : M) : cls (pickKey a b) = cls b := by
  apply Msg.cls_eq_iff.mpr
  refine (EqE.cong "default" [] [b] (Msg.cls_eq_iff.mp h)).trans ?_
  exact EqE.inst (E := E) (e := ⟨.app "default" [.app "None" [],.var 0],.var 0⟩)
    (by decide +kernel) (fun _ => b)

private theorem someDefault {a x : M} (h : cls a = cls (just x)) (b : M) : cls (pickKey a b) = cls x := by
  apply Msg.cls_eq_iff.mpr
  refine (EqE.cong "default" [] [b] (Msg.cls_eq_iff.mp h)).trans ?_
  exact EqE.inst (E := E) (e := ⟨.app "default" [.app "Just" [.var 0],.var 1],.var 0⟩)
    (by decide +kernel) (fun i => if i = 0 then x else b)

/-- The selected public key is the public image of the selected private key. -/
theorem choicePublic {t r σ} (fire : FiringAt T tr t r σ) (p : Fact TheoryTerm) (hp : p ∈ r.premises)
    (hn : p.name = "NewKemKey") {me peer : Q} {sk pk : M} (old : M)
    (fields : (p.inst E σ).args = [me,peer,cls sk,cls pk]) :
    MsgE.applySym "pqpk" [cls (pickKey sk old)] = cls (pickKey pk (pq old)) := by
  rcases choices fire p hp hn fields with ⟨secret,publicKey⟩ | ⟨a,secret,publicKey⟩
  · rw [noneDefault secret,noneDefault publicKey]
    exact pqClass old
  · rw [someDefault secret,someDefault publicKey]
    exact pqClass a

/-- A ratcheting sender either retains its old KEM key or generates the
matching new secret and public key in the same choice. -/
private theorem update {t id me peer} (old sk pk : M)
    (kept : Recorded tr t id me peer (P (cls old))) (choice : Choices sk pk)
    (gen : tr.actionOccursAt (row "KemKeyGen" [id,me,peer,cls pk]) t) :
    Recorded tr t id me peer (P (cls (pickKey sk old))) ∧
    Recorded tr t id me peer (cls (pickKey pk (pq old))) := by
  rcases choice with ⟨s,p⟩ | ⟨a,s,p⟩
  · rw [noneDefault s,noneDefault p,← pqClass]
    exact ⟨kept,kept⟩
  · rw [someDefault s,someDefault p,pqClass]
    rw [p,← justClass] at gen
    exact ⟨Or.inl ⟨t,gen,Std.le_refl _⟩,Or.inl ⟨t,gen,Std.le_refl _⟩⟩

private abbrev fromState (t : Rat) (f : GFact FV PV E) :=
  Recorded tr t (atIndex f.args 0) (atIndex f.args 3) (atIndex f.args 6) (P (atIndex f.args 5))

private theorem state {t r σ} (fire : FiringAt T tr t r σ) (p : Fact TheoryTerm) (hp : p ∈ r.premises)
    (hn : p.name = "Session") : ∃ u, u < t ∧ fromState (tr := tr) u (p.inst E σ) := by
  apply fire.tracked_premise ["Session"] (fun u f => fromState (tr := tr) u f) _ p hp (by simp [hn])
  intro name hn ep he t σ current ih
  obtain rfl := List.mem_singleton.mp hn
  change ep ∈ [(R[12],R[12].conclusions[1]), (R[13],R[13].conclusions[1]), (R[14],R[14].conclusions[0]), (R[15],R[15].conclusions[0]), (R[18],R[18].conclusions[1]), (R[19],R[19].conclusions[1]), (R[20],R[20].conclusions[0]), (R[21],R[21].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fromPre (tr := tr) (id := cls (σ ⟨"id",.fresh⟩)) (me := cls (σ ⟨"Me",.pub⟩)) (peer := cls (σ ⟨"Them",.pub⟩)) (sk := cls (σ ⟨"kemSk",.fresh⟩)) current R[12].premises[2] (List.getElem_mem ..) rfl rfl
  · obtain ⟨u,lt,old⟩ := ih R[13].premises[2] (List.getElem_mem ..) (by decide +kernel)
    have kept := widen old lt
    exact kept
  · exact fromPre (tr := tr) (id := cls (σ ⟨"id",.fresh⟩)) (me := cls (σ ⟨"Me",.pub⟩)) (peer := cls (σ ⟨"Them",.pub⟩)) (sk := cls (σ ⟨"kemSk",.fresh⟩)) current R[14].premises[4] (List.getElem_mem ..) rfl rfl
  · obtain ⟨u,lt,old⟩ := ih R[15].premises[1] (List.getElem_mem ..) (by decide +kernel)
    have kept := widen old lt
    exact kept
  · obtain ⟨u,lt,old⟩ := ih R[18].premises[4] (List.getElem_mem ..) (by decide +kernel)
    have kept := widen old lt
    have result := update (σ ⟨"oldKemSk",.fresh⟩) (σ ⟨"maybeNewKemSk",.msg⟩) (σ ⟨"maybeMyNewKemPk",.msg⟩) kept
      (choices current R[18].premises[5] (List.getElem_mem ..) rfl rfl)
      (current.action R[18].actions[9] (List.getElem_mem ..))
    exact result.1
  · obtain ⟨u,lt,old⟩ := ih R[19].premises[3] (List.getElem_mem ..) (by decide +kernel)
    have kept := widen old lt
    have result := update (σ ⟨"oldKemSk",.fresh⟩) (σ ⟨"maybeNewKemSk",.msg⟩) (σ ⟨"maybeMyNewKemPk",.msg⟩) kept
      (choices current R[19].premises[4] (List.getElem_mem ..) rfl rfl)
      (current.action R[19].actions[9] (List.getElem_mem ..))
    exact result.1
  · obtain ⟨u,lt,old⟩ := ih R[20].premises[1] (List.getElem_mem ..) (by decide +kernel)
    have kept := widen old lt
    exact kept
  · obtain ⟨u,lt,old⟩ := ih R[21].premises[1] (List.getElem_mem ..) (by decide +kernel)
    have kept := widen old lt
    exact kept

theorem fromUse (valid : IsTrace T.sig T.protocolAndDeductionRules tr) {t ss keys}
    (session : tr.actionOccursAt (row "SessionInfo" ss) t) (used : tr.actionOccursAt (row "KeysUsed" keys) t) :
    Recorded tr t (atIndex ss 0) (atIndex ss 2) (atIndex ss 3) (atIndex keys 4) := by
  obtain ⟨ep,he,σ,current,rfl,rfl⟩ := together valid session used
  simp only [endpoints,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have recorded := fromPre (tr := tr) (id := cls (σ ⟨"id",.fresh⟩)) (me := cls (σ ⟨"Me",.pub⟩)) (peer := cls (σ ⟨"Them",.pub⟩)) (sk := cls (σ ⟨"kemSk",.fresh⟩)) current R[12].premises[2] (List.getElem_mem ..) rfl rfl
    rw [pqClass] at recorded
    exact recorded
  · obtain ⟨u,lt,old⟩ := state current R[13].premises[2] (List.getElem_mem ..) rfl
    have kept := widen old lt
    change Recorded tr _ _ _ _ (P (cls (σ ⟨"kemSk",.fresh⟩))) at kept
    rw [pqClass] at kept
    exact kept
  · have recorded := fromPre (tr := tr) (id := cls (σ ⟨"id",.fresh⟩)) (me := cls (σ ⟨"Me",.pub⟩)) (peer := cls (σ ⟨"Them",.pub⟩)) (sk := cls (σ ⟨"kemSk",.fresh⟩)) current R[14].premises[4] (List.getElem_mem ..) rfl rfl
    rw [pqClass] at recorded
    exact recorded
  · obtain ⟨u,lt,old⟩ := state current R[15].premises[1] (List.getElem_mem ..) rfl
    have kept := widen old lt
    change Recorded tr _ _ _ _ (P (cls (σ ⟨"kemSk",.fresh⟩))) at kept
    rw [pqClass] at kept
    exact kept
  · obtain ⟨u,lt,old⟩ := state current R[18].premises[4] (List.getElem_mem ..) rfl
    have kept := widen old lt
    have result := update (σ ⟨"oldKemSk",.fresh⟩) (σ ⟨"maybeNewKemSk",.msg⟩) (σ ⟨"maybeMyNewKemPk",.msg⟩) kept
      (choices current R[18].premises[5] (List.getElem_mem ..) rfl rfl)
      (current.action R[18].actions[9] (List.getElem_mem ..))
    exact result.2
  · obtain ⟨u,lt,old⟩ := state current R[19].premises[3] (List.getElem_mem ..) rfl
    have kept := widen old lt
    have result := update (σ ⟨"oldKemSk",.fresh⟩) (σ ⟨"maybeNewKemSk",.msg⟩) (σ ⟨"maybeMyNewKemPk",.msg⟩) kept
      (choices current R[19].premises[4] (List.getElem_mem ..) rfl rfl)
      (current.action R[19].actions[9] (List.getElem_mem ..))
    exact result.2
  · obtain ⟨u,lt,old⟩ := state current R[20].premises[1] (List.getElem_mem ..) rfl
    have kept := widen old lt
    change Recorded tr _ _ _ _ (P (cls (σ ⟨"kemSk",.fresh⟩))) at kept
    rw [pqClass] at kept
    exact kept
  · obtain ⟨u,lt,old⟩ := state current R[21].premises[1] (List.getElem_mem ..) rfl
    have kept := widen old lt
    change Recorded tr _ _ _ _ (P (cls (σ ⟨"kemSk",.fresh⟩))) at kept
    rw [pqClass] at kept
    exact kept

end iMessagePQ3.OwnKey
