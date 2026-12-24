import External.imessage_pq3.model.SessionEvents
import External.imessage_pq3.model.Auto_SessionStart
import TamarinDyLean.ProtocolProofs.LinearInterval

namespace iMessagePQ3.IndexOrder
open Tamarin.Semantics SessionIndex SessionEvents
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
variable {tr : Trace FV PV E}
private theorem ok : TamarinDyLean.SigOK T.sig :=
  .of_fragment Replay.bytes_disjoint Replay.confluent (TamarinDyLean.parts_of_report Replay.fragment).1
noncomputable abbrev value := TamarinDyLean.counterValue ok
private abbrev states : IndexedBudget.Fields := [("Session",0)]
private abbrev events : IndexedBudget.Fields := [("SessionInfo",0)]
private noncomputable abbrev idx (f : GFact FV PV E) := value (atIndex f.args 1)
private abbrev selected (f : GFact FV PV E) (id : Q) := IndexedBudget.field states f = some id

private theorem base {i id n a b} (seen : tr.actionOccursAt (row "SessionInfo" [id,n,a,b]) i)
    (ep) (he : ep ∈ T.producers "Session") {σ} (fire : FiringAt T tr i ep.1 σ) :
    value n ≤ idx (ep.2.inst E σ) := by
  change ep ∈ [(R[12],R[12].conclusions[1]),(R[13],R[13].conclusions[1]),(R[14],R[14].conclusions[0]),(R[15],R[15].conclusions[0]),(R[18],R[18].conclusions[1]),(R[19],R[19].conclusions[1]),(R[20],R[20].conclusions[0]),(R[21],R[21].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have eq := fire.identify_action "SessionInfo" rfl R[12].actions[1] rfl seen
    exact Nat.le_of_eq (congrArg idx eq).symm
  · have eq := fire.identify_action "SessionInfo" rfl R[13].actions[1] rfl seen
    exact Nat.le_of_eq (congrArg idx eq).symm
  · have eq := fire.identify_action "SessionInfo" rfl R[14].actions[7] rfl seen
    exact Nat.le_of_eq (congrArg idx eq).symm
  · have eq := fire.identify_action "SessionInfo" rfl R[15].actions[5] rfl seen
    exact Nat.le_of_eq (congrArg idx eq).symm
  · have eq := fire.identify_action "SessionInfo" rfl R[18].actions[1] rfl seen
    exact Nat.le_of_eq (congrArg idx eq).symm
  · have eq := fire.identify_action "SessionInfo" rfl R[19].actions[1] rfl seen
    exact Nat.le_of_eq (congrArg idx eq).symm
  · have eq := fire.identify_action "SessionInfo" rfl R[20].actions[5] rfl seen
    exact Nat.le_of_eq (congrArg idx eq).symm
  · have eq := fire.identify_action "SessionInfo" rfl R[21].actions[6] rfl seen
    exact Nat.le_of_eq (congrArg idx eq).symm

private theorem grows {i u id n a b} (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    (seen : tr.actionOccursAt (row "SessionInfo" [id,n,a,b]) i) (lt : i < u)
    (ep) (he : ep ∈ T.producers "Session") {σ} (fire : FiringAt T tr u ep.1 σ) (key : selected (ep.2.inst E σ) id)
    (ih : ∀ p ∈ ep.1.premises, p.name = "Session" → p.persistent = false →
      selected (p.inst E σ) id → value n ≤ idx (p.inst E σ)) : value n < idx (ep.2.inst E σ) := by
  change ep ∈ [(R[12],R[12].conclusions[1]),(R[13],R[13].conclusions[1]),(R[14],R[14].conclusions[0]),(R[15],R[15].conclusions[0]),(R[18],R[18].conclusions[1]),(R[19],R[19].conclusions[1]),(R[20],R[20].conclusions[0]),(R[21],R[21].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have idEq : cls (σ ⟨"id",.fresh⟩) = id := Option.some.inj key
    have start := fire.action R[12].actions[1] (List.getElem_mem ..)
    change tr.actionOccursAt (row "SessionInfo" [cls (σ ⟨"id",.fresh⟩),cls one,_,_]) u at start
    obtain ⟨w,m,p,before,initial⟩ := Auto_SessionStart.initialBy valid seen
    have eq := Theory.time_of_fresh_consumption valid (by decide +kernel) id
      (fun _ inst act => consumes inst act) (fun _ inst act => consumes inst act) initial (idEq ▸ start)
    grind only
  · have prev := ih R[13].premises[2] (List.getElem_mem ..) rfl rfl key
    change value n ≤ value (cls (σ ⟨"i",.nat⟩)) at prev
    exact Nat.lt_of_lt_of_eq (Nat.lt_succ_of_le prev) (TamarinDyLean.counterValue_succ ok rfl (fire.sorted ⟨"i",.nat⟩)).symm
  · have idEq : cls (σ ⟨"id",.fresh⟩) = id := Option.some.inj key
    have start := fire.action R[14].actions[7] (List.getElem_mem ..)
    change tr.actionOccursAt (row "SessionInfo" [cls (σ ⟨"id",.fresh⟩),cls one,_,_]) u at start
    obtain ⟨w,m,p,before,initial⟩ := Auto_SessionStart.initialBy valid seen
    have eq := Theory.time_of_fresh_consumption valid (by decide +kernel) id
      (fun _ inst act => consumes inst act) (fun _ inst act => consumes inst act) initial (idEq ▸ start)
    grind only
  · have prev := ih R[15].premises[1] (List.getElem_mem ..) rfl rfl key
    change value n ≤ value (cls (σ ⟨"i",.nat⟩)) at prev
    exact Nat.lt_of_lt_of_eq (Nat.lt_succ_of_le prev) (TamarinDyLean.counterValue_succ ok rfl (fire.sorted ⟨"i",.nat⟩)).symm
  · have prev := ih R[18].premises[4] (List.getElem_mem ..) rfl rfl key
    change value n ≤ value (cls (σ ⟨"i",.nat⟩)) at prev
    exact Nat.lt_of_lt_of_eq (Nat.lt_succ_of_le prev) (TamarinDyLean.counterValue_succ ok rfl (fire.sorted ⟨"i",.nat⟩)).symm
  · have prev := ih R[19].premises[3] (List.getElem_mem ..) rfl rfl key
    change value n ≤ value (cls (σ ⟨"i",.nat⟩)) at prev
    exact Nat.lt_of_lt_of_eq (Nat.lt_succ_of_le prev) (TamarinDyLean.counterValue_succ ok rfl (fire.sorted ⟨"i",.nat⟩)).symm
  · have prev := ih R[20].premises[1] (List.getElem_mem ..) rfl rfl key
    change value n ≤ value (cls (σ ⟨"i",.nat⟩)) at prev
    exact Nat.lt_of_lt_of_eq (Nat.lt_succ_of_le prev) (TamarinDyLean.counterValue_succ ok rfl (fire.sorted ⟨"i",.nat⟩)).symm
  · have prev := ih R[21].premises[1] (List.getElem_mem ..) rfl rfl key
    change value n ≤ value (cls (σ ⟨"i",.nat⟩)) at prev
    exact Nat.lt_of_lt_of_eq (Nat.lt_succ_of_le prev) (TamarinDyLean.counterValue_succ ok rfl (fire.sorted ⟨"i",.nat⟩)).symm

/-- A local session increments its positive counter at every later observation. -/
theorem increasing (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    {i j id n m a b c d} (first : tr.actionOccursAt (row "SessionInfo" [id,n,a,b]) i)
    (last : tr.actionOccursAt (row "SessionInfo" [id,m,c,d]) j) (lt : i < j) : value n < value m := by
  obtain ⟨ep,he,σ,fire,eq⟩ := T.firing_of_action valid last
  have idEq := congrArg (fun f : GFact FV PV E => atIndex f.args 0) eq
  have countEq := congrArg idx eq
  have next (out : Fact TheoryTerm) (prod : (ep.1,out) ∈ T.producers "Session")
      (key : selected (out.inst E σ) id) := grows valid first lt _ prod fire key
    (fun p hp hn lin sel => fire.linearInterval states events id "Session" (fun f => value n ≤ idx f)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) first rfl
      (fun ep he _ f _ => base first ep he f)
      (fun ep he _ _ f iu _ key ih => Nat.le_of_lt (grows valid first iu ep he f key ih))
      lt (Std.le_refl _) p hp hn lin sel)
  change ep ∈ [(R[12],R[12].actions[1]),(R[13],R[13].actions[1]),(R[14],R[14].actions[7]),(R[15],R[15].actions[5]),(R[18],R[18].actions[1]),(R[19],R[19].actions[1]),(R[20],R[20].actions[5]),(R[21],R[21].actions[6])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply Nat.lt_of_lt_of_eq _ countEq
    exact next R[12].conclusions[1] (List.getElem_mem (l := T.producers "Session") (n := 0) (by decide)) (congrArg some idEq)
  · apply Nat.lt_of_lt_of_eq _ countEq
    exact next R[13].conclusions[1] (List.getElem_mem (l := T.producers "Session") (n := 1) (by decide)) (congrArg some idEq)
  · apply Nat.lt_of_lt_of_eq _ countEq
    exact next R[14].conclusions[0] (List.getElem_mem (l := T.producers "Session") (n := 2) (by decide)) (congrArg some idEq)
  · apply Nat.lt_of_lt_of_eq _ countEq
    exact next R[15].conclusions[0] (List.getElem_mem (l := T.producers "Session") (n := 3) (by decide)) (congrArg some idEq)
  · apply Nat.lt_of_lt_of_eq _ countEq
    exact next R[18].conclusions[1] (List.getElem_mem (l := T.producers "Session") (n := 4) (by decide)) (congrArg some idEq)
  · apply Nat.lt_of_lt_of_eq _ countEq
    exact next R[19].conclusions[1] (List.getElem_mem (l := T.producers "Session") (n := 5) (by decide)) (congrArg some idEq)
  · apply Nat.lt_of_lt_of_eq _ countEq
    exact next R[20].conclusions[0] (List.getElem_mem (l := T.producers "Session") (n := 6) (by decide)) (congrArg some idEq)
  · apply Nat.lt_of_lt_of_eq _ countEq
    exact next R[21].conclusions[0] (List.getElem_mem (l := T.producers "Session") (n := 7) (by decide)) (congrArg some idEq)

theorem unique (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    {i j id n a b c d} (first : tr.actionOccursAt (row "SessionInfo" [id,n,a,b]) i)
    (last : tr.actionOccursAt (row "SessionInfo" [id,n,c,d]) j) : i = j := by
  by_cases lt : i < j
  · exact (Nat.lt_irrefl _ (increasing valid first last lt)).elim
  by_cases gt : j < i
  · exact (Nat.lt_irrefl _ (increasing valid last first gt)).elim
  grind only

end iMessagePQ3.IndexOrder
