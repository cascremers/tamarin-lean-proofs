import External.imessage_pq3.model.SessionIndex
import TamarinDyLean.ProtocolProofs.FiringInduction
import TamarinDyLean.ProtocolProofs.Coaction

namespace iMessagePQ3.Auto_SessionStart
open Tamarin.Semantics SessionIndex

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
private abbrev R := sourceTheory.rules
private abbrev Q := MsgE FV PV E
private abbrev row (name : String) (args : List Q) : GFact FV PV E := ⟨name,false,args⟩

private def Started (tr : Trace FV PV E) (t : Rat) (id me them pk : Q) : Prop :=
  ∃ u, u ≤ t ∧ tr.actionOccursAt (row "SessionStart" [pk]) u ∧
    tr.actionOccursAt (row "SessionInfo" [id,cls one,me,them]) u

private def stateOrigin (tr : Trace FV PV E) (t : Rat) (f : GFact FV PV E) : Prop :=
  let atArg := fun i => f.args[i]?.getD (cls one)
  Started tr t (atArg 0) (atArg 3) (atArg 6) (atArg 7)

private theorem sessionOrigin {tr : Trace FV PV E} {t r σ} (fire : FiringAt sourceTheory tr t r σ)
    (p : Fact TheoryTerm) (hp : p ∈ r.premises) (h : p.name = "Session") :
    ∃ u, u < t ∧ stateOrigin tr u (p.inst E σ) := by
  apply fire.tracked_premise ["Session"] (stateOrigin tr) _ p hp (by simp [h])
  intro name hn ep he t σ current ih
  obtain rfl := List.mem_singleton.mp hn
  change ep ∈ [(R[12],R[12].conclusions[1]), (R[13],R[13].conclusions[1]), (R[14],R[14].conclusions[0]), (R[15],R[15].conclusions[0]), (R[18],R[18].conclusions[1]), (R[19],R[19].conclusions[1]), (R[20],R[20].conclusions[0]), (R[21],R[21].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨t,Rat.le_refl,current.action R[12].actions[3] (List.getElem_mem ..),
      current.action R[12].actions[1] (List.getElem_mem ..)⟩
  · obtain ⟨u,lt,q,before,pk,info⟩ := ih R[13].premises[2] (List.getElem_mem ..) (by decide +kernel)
    exact ⟨q,Rat.le_trans before (Rat.le_of_lt lt),pk,info⟩
  · exact ⟨t,Rat.le_refl,current.action R[14].actions[9] (List.getElem_mem ..),
      current.action R[14].actions[7] (List.getElem_mem ..)⟩
  · obtain ⟨u,lt,q,before,pk,info⟩ := ih R[15].premises[1] (List.getElem_mem ..) (by decide +kernel)
    exact ⟨q,Rat.le_trans before (Rat.le_of_lt lt),pk,info⟩
  · obtain ⟨u,lt,q,before,pk,info⟩ := ih R[18].premises[4] (List.getElem_mem ..) (by decide +kernel)
    exact ⟨q,Rat.le_trans before (Rat.le_of_lt lt),pk,info⟩
  · obtain ⟨u,lt,q,before,pk,info⟩ := ih R[19].premises[3] (List.getElem_mem ..) (by decide +kernel)
    exact ⟨q,Rat.le_trans before (Rat.le_of_lt lt),pk,info⟩
  · obtain ⟨u,lt,q,before,pk,info⟩ := ih R[20].premises[1] (List.getElem_mem ..) (by decide +kernel)
    exact ⟨q,Rat.le_trans before (Rat.le_of_lt lt),pk,info⟩
  · obtain ⟨u,lt,q,before,pk,info⟩ := ih R[21].premises[1] (List.getElem_mem ..) (by decide +kernel)
    exact ⟨q,Rat.le_trans before (Rat.le_of_lt lt),pk,info⟩

/-- Every session observation has a first index no later than its timestamp. -/
theorem initialBy {tr : Trace FV PV E} (valid : IsTrace sourceTheory.sig sourceTheory.protocolAndDeductionRules tr)
    {i id idx me peer} (seen : tr.actionOccursAt (row "SessionInfo" [id,idx,me,peer]) i) :
    ∃ w m p, w ≤ i ∧ tr.actionOccursAt (row "SessionInfo" [id,cls one,m,p]) w := by
  obtain ⟨ep,he,σ,fire,same⟩ := sourceTheory.firing_of_action valid seen
  have field := congrArg (fun f : GFact FV PV E => f.args[0]?) same
  change ep ∈ [(R[12],R[12].actions[1]), (R[13],R[13].actions[1]), (R[14],R[14].actions[7]), (R[15],R[15].actions[5]), (R[18],R[18].actions[1]), (R[19],R[19].actions[1]), (R[20],R[20].actions[5]), (R[21],R[21].actions[6])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have info := fire.action R[12].actions[1] (List.getElem_mem ..)
    let w := i
    change tr.actionOccursAt (row "SessionInfo" [cls (σ ⟨"id",.fresh⟩),cls one,_,_]) w at info
    have eq : cls (σ ⟨"id",.fresh⟩) = id := Option.some.inj field
    exact ⟨w,_,_,Std.le_refl _,eq ▸ info⟩
  · obtain ⟨u,lt,w,bound,_,info⟩ := sessionOrigin fire R[13].premises[2] (List.getElem_mem ..) rfl
    change tr.actionOccursAt (row "SessionInfo" [cls (σ ⟨"id",.fresh⟩),cls one,_,_]) w at info
    have eq : cls (σ ⟨"id",.fresh⟩) = id := Option.some.inj field
    exact ⟨w,_,_,Std.le_trans bound (Std.le_of_lt lt),eq ▸ info⟩
  · have info := fire.action R[14].actions[7] (List.getElem_mem ..)
    let w := i
    change tr.actionOccursAt (row "SessionInfo" [cls (σ ⟨"id",.fresh⟩),cls one,_,_]) w at info
    have eq : cls (σ ⟨"id",.fresh⟩) = id := Option.some.inj field
    exact ⟨w,_,_,Std.le_refl _,eq ▸ info⟩
  · obtain ⟨u,lt,w,bound,_,info⟩ := sessionOrigin fire R[15].premises[1] (List.getElem_mem ..) rfl
    change tr.actionOccursAt (row "SessionInfo" [cls (σ ⟨"id",.fresh⟩),cls one,_,_]) w at info
    have eq : cls (σ ⟨"id",.fresh⟩) = id := Option.some.inj field
    exact ⟨w,_,_,Std.le_trans bound (Std.le_of_lt lt),eq ▸ info⟩
  · obtain ⟨u,lt,w,bound,_,info⟩ := sessionOrigin fire R[18].premises[4] (List.getElem_mem ..) rfl
    change tr.actionOccursAt (row "SessionInfo" [cls (σ ⟨"id",.fresh⟩),cls one,_,_]) w at info
    have eq : cls (σ ⟨"id",.fresh⟩) = id := Option.some.inj field
    exact ⟨w,_,_,Std.le_trans bound (Std.le_of_lt lt),eq ▸ info⟩
  · obtain ⟨u,lt,w,bound,_,info⟩ := sessionOrigin fire R[19].premises[3] (List.getElem_mem ..) rfl
    change tr.actionOccursAt (row "SessionInfo" [cls (σ ⟨"id",.fresh⟩),cls one,_,_]) w at info
    have eq : cls (σ ⟨"id",.fresh⟩) = id := Option.some.inj field
    exact ⟨w,_,_,Std.le_trans bound (Std.le_of_lt lt),eq ▸ info⟩
  · obtain ⟨u,lt,w,bound,_,info⟩ := sessionOrigin fire R[20].premises[1] (List.getElem_mem ..) rfl
    change tr.actionOccursAt (row "SessionInfo" [cls (σ ⟨"id",.fresh⟩),cls one,_,_]) w at info
    have eq : cls (σ ⟨"id",.fresh⟩) = id := Option.some.inj field
    exact ⟨w,_,_,Std.le_trans bound (Std.le_of_lt lt),eq ▸ info⟩
  · obtain ⟨u,lt,w,bound,_,info⟩ := sessionOrigin fire R[21].premises[1] (List.getElem_mem ..) rfl
    change tr.actionOccursAt (row "SessionInfo" [cls (σ ⟨"id",.fresh⟩),cls one,_,_]) w at info
    have eq : cls (σ ⟨"id",.fresh⟩) = id := Option.some.inj field
    exact ⟨w,_,_,Std.le_trans bound (Std.le_of_lt lt),eq ▸ info⟩

theorem proof : iMessagePQ3.Auto_SessionStart := by
  intro tr adm θ _ msg_id _ msg_li _ msg_me _ msg_them _ msg_theirIdPk _ msg_a _ msg_b _ msg_c _ msg_d _ msg_e _ msg_f _ msg_g _ msg_h _ msg_i _ msg_j _ msg_k _ time_t ⟨a,b⟩
  obtain ⟨ep,he,σ,current,same⟩ := iMessagePQ3.deep.firing_of_action adm.1 a
  change ep ∈ [(R[12],R[12].actions[1]), (R[13],R[13].actions[1]), (R[14],R[14].actions[7]), (R[15],R[15].actions[5]), (R[18],R[18].actions[1]), (R[19],R[19].actions[1]), (R[20],R[20].actions[5]), (R[21],R[21].actions[6])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have keys := current.identify_action "KeysUsed" rfl R[12].actions[9] rfl b
    have pk := current.action R[12].actions[3] (List.getElem_mem ..)
    have info := current.action R[12].actions[1] (List.getElem_mem ..)
    let q := time_t
    change tr.actionOccursAt (row "SessionStart" [cls (σ ⟨"theirIdPk",.msg⟩)]) q at pk
    change tr.actionOccursAt (row "SessionInfo" [cls (σ ⟨"id",.fresh⟩),cls one,cls (σ ⟨"Me",.pub⟩),cls (σ ⟨"Them",.pub⟩)]) q at info
    have h0 : cls (σ ⟨"id",.fresh⟩) = cls msg_id := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) same)
    have h1 : cls (σ ⟨"Me",.pub⟩) = cls msg_me := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[2]?) same)
    have h2 : cls (σ ⟨"Them",.pub⟩) = cls msg_them := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[3]?) same)
    have h3 : cls (σ ⟨"theirIdPk",.msg⟩) = cls msg_theirIdPk := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) keys)
    rw [h3] at pk
    rw [h0,h1,h2] at info
    exact ⟨q,pk,info⟩
  · have keys := current.identify_action "KeysUsed" rfl R[13].actions[5] rfl b
    obtain ⟨_,_,q,_,pk,info⟩ := sessionOrigin current R[13].premises[2] (List.getElem_mem ..) rfl
    change tr.actionOccursAt (row "SessionStart" [cls (σ ⟨"theirIdPk",.msg⟩)]) q at pk
    change tr.actionOccursAt (row "SessionInfo" [cls (σ ⟨"id",.fresh⟩),cls one,cls (σ ⟨"Me",.pub⟩),cls (σ ⟨"Them",.pub⟩)]) q at info
    have h0 : cls (σ ⟨"id",.fresh⟩) = cls msg_id := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) same)
    have h1 : cls (σ ⟨"Me",.pub⟩) = cls msg_me := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[2]?) same)
    have h2 : cls (σ ⟨"Them",.pub⟩) = cls msg_them := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[3]?) same)
    have h3 : cls (σ ⟨"theirIdPk",.msg⟩) = cls msg_theirIdPk := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) keys)
    rw [h3] at pk
    rw [h0,h1,h2] at info
    exact ⟨q,pk,info⟩
  · have keys := current.identify_action "KeysUsed" rfl R[14].actions[16] rfl b
    have pk := current.action R[14].actions[9] (List.getElem_mem ..)
    have info := current.action R[14].actions[7] (List.getElem_mem ..)
    let q := time_t
    change tr.actionOccursAt (row "SessionStart" [cls (σ ⟨"theirIdPk",.msg⟩)]) q at pk
    change tr.actionOccursAt (row "SessionInfo" [cls (σ ⟨"id",.fresh⟩),cls one,cls (σ ⟨"Me",.pub⟩),cls (σ ⟨"Them",.pub⟩)]) q at info
    have h0 : cls (σ ⟨"id",.fresh⟩) = cls msg_id := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) same)
    have h1 : cls (σ ⟨"Me",.pub⟩) = cls msg_me := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[2]?) same)
    have h2 : cls (σ ⟨"Them",.pub⟩) = cls msg_them := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[3]?) same)
    have h3 : cls (σ ⟨"theirIdPk",.msg⟩) = cls msg_theirIdPk := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) keys)
    rw [h3] at pk
    rw [h0,h1,h2] at info
    exact ⟨q,pk,info⟩
  · have keys := current.identify_action "KeysUsed" rfl R[15].actions[9] rfl b
    obtain ⟨_,_,q,_,pk,info⟩ := sessionOrigin current R[15].premises[1] (List.getElem_mem ..) rfl
    change tr.actionOccursAt (row "SessionStart" [cls (σ ⟨"theirIdPk",.msg⟩)]) q at pk
    change tr.actionOccursAt (row "SessionInfo" [cls (σ ⟨"id",.fresh⟩),cls one,cls (σ ⟨"Me",.pub⟩),cls (σ ⟨"Them",.pub⟩)]) q at info
    have h0 : cls (σ ⟨"id",.fresh⟩) = cls msg_id := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) same)
    have h1 : cls (σ ⟨"Me",.pub⟩) = cls msg_me := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[2]?) same)
    have h2 : cls (σ ⟨"Them",.pub⟩) = cls msg_them := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[3]?) same)
    have h3 : cls (σ ⟨"theirIdPk",.msg⟩) = cls msg_theirIdPk := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) keys)
    rw [h3] at pk
    rw [h0,h1,h2] at info
    exact ⟨q,pk,info⟩
  · have keys := current.identify_action "KeysUsed" rfl R[18].actions[7] rfl b
    obtain ⟨_,_,q,_,pk,info⟩ := sessionOrigin current R[18].premises[4] (List.getElem_mem ..) rfl
    change tr.actionOccursAt (row "SessionStart" [cls (σ ⟨"theirIdPk",.msg⟩)]) q at pk
    change tr.actionOccursAt (row "SessionInfo" [cls (σ ⟨"id",.fresh⟩),cls one,cls (σ ⟨"Me",.pub⟩),cls (σ ⟨"Them",.pub⟩)]) q at info
    have h0 : cls (σ ⟨"id",.fresh⟩) = cls msg_id := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) same)
    have h1 : cls (σ ⟨"Me",.pub⟩) = cls msg_me := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[2]?) same)
    have h2 : cls (σ ⟨"Them",.pub⟩) = cls msg_them := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[3]?) same)
    have h3 : cls (σ ⟨"theirIdPk",.msg⟩) = cls msg_theirIdPk := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) keys)
    rw [h3] at pk
    rw [h0,h1,h2] at info
    exact ⟨q,pk,info⟩
  · have keys := current.identify_action "KeysUsed" rfl R[19].actions[7] rfl b
    obtain ⟨_,_,q,_,pk,info⟩ := sessionOrigin current R[19].premises[3] (List.getElem_mem ..) rfl
    change tr.actionOccursAt (row "SessionStart" [cls (σ ⟨"theirIdPk",.msg⟩)]) q at pk
    change tr.actionOccursAt (row "SessionInfo" [cls (σ ⟨"id",.fresh⟩),cls one,cls (σ ⟨"Me",.pub⟩),cls (σ ⟨"Them",.pub⟩)]) q at info
    have h0 : cls (σ ⟨"id",.fresh⟩) = cls msg_id := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) same)
    have h1 : cls (σ ⟨"Me",.pub⟩) = cls msg_me := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[2]?) same)
    have h2 : cls (σ ⟨"Them",.pub⟩) = cls msg_them := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[3]?) same)
    have h3 : cls (σ ⟨"theirIdPk",.msg⟩) = cls msg_theirIdPk := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) keys)
    rw [h3] at pk
    rw [h0,h1,h2] at info
    exact ⟨q,pk,info⟩
  · have keys := current.identify_action "KeysUsed" rfl R[20].actions[12] rfl b
    obtain ⟨_,_,q,_,pk,info⟩ := sessionOrigin current R[20].premises[1] (List.getElem_mem ..) rfl
    change tr.actionOccursAt (row "SessionStart" [cls (σ ⟨"theirIdPk",.msg⟩)]) q at pk
    change tr.actionOccursAt (row "SessionInfo" [cls (σ ⟨"id",.fresh⟩),cls one,cls (σ ⟨"Me",.pub⟩),cls (σ ⟨"Them",.pub⟩)]) q at info
    have h0 : cls (σ ⟨"id",.fresh⟩) = cls msg_id := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) same)
    have h1 : cls (σ ⟨"Me",.pub⟩) = cls msg_me := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[2]?) same)
    have h2 : cls (σ ⟨"Them",.pub⟩) = cls msg_them := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[3]?) same)
    have h3 : cls (σ ⟨"theirIdPk",.msg⟩) = cls msg_theirIdPk := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) keys)
    rw [h3] at pk
    rw [h0,h1,h2] at info
    exact ⟨q,pk,info⟩
  · have keys := current.identify_action "KeysUsed" rfl R[21].actions[13] rfl b
    obtain ⟨_,_,q,_,pk,info⟩ := sessionOrigin current R[21].premises[1] (List.getElem_mem ..) rfl
    change tr.actionOccursAt (row "SessionStart" [cls (σ ⟨"theirIdPk",.msg⟩)]) q at pk
    change tr.actionOccursAt (row "SessionInfo" [cls (σ ⟨"id",.fresh⟩),cls one,cls (σ ⟨"Me",.pub⟩),cls (σ ⟨"Them",.pub⟩)]) q at info
    have h0 : cls (σ ⟨"id",.fresh⟩) = cls msg_id := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) same)
    have h1 : cls (σ ⟨"Me",.pub⟩) = cls msg_me := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[2]?) same)
    have h2 : cls (σ ⟨"Them",.pub⟩) = cls msg_them := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[3]?) same)
    have h3 : cls (σ ⟨"theirIdPk",.msg⟩) = cls msg_theirIdPk := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) keys)
    rw [h3] at pk
    rw [h0,h1,h2] at info
    exact ⟨q,pk,info⟩

#tamarin_check_axioms proof
end iMessagePQ3.Auto_SessionStart
