import TamarinDyLean.ProtocolProofs.Coaction
import TamarinDyLean.ProtocolProofs.LinearOrigin
import External.double_ratchet_clone_detection.double_ratchet.ThreadOrigin
import External.double_ratchet_clone_detection.double_ratchet.ReplaySetup
import TamarinDyLean.ProtocolProofs.ActionArguments
import TamarinDyLean.ProtocolProofs.FreeMessages

namespace double_ratchet.EpochOrigin
open Tamarin.Semantics ThreadOrigin
private abbrev T := double_ratchet.deep
private abbrev R := T.rules
private abbrev E := T.sig.equations
private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) E
private abbrev tag (s : String) := cls (.pub s.toUTF8)
private abbrev atField (f : GFact FV PV E) (i : Nat) := f.args[i]?.getD (tag "")
variable {tr : Trace FV PV E}

private theorem separate {a b : String} (ne : a ≠ b) : tag a ≠ tag b := by
  intro eq
  have ok : TamarinDyLean.SigOK T.sig :=
    .of_fragment Replay.bytes_disjoint Replay.confluent (TamarinDyLean.parts_of_report Replay.fragment).1
  have v := ok.respects TamarinDyLean.inj_id eq
  change TamarinDyLean.vl T.sig id (.pub a.toUTF8) = TamarinDyLean.vl T.sig id (.pub b.toUTF8) at v
  rw [TamarinDyLean.vl_pub,TamarinDyLean.vl_pub] at v
  exact ne (String.toByteArray_inj.mp (TamarinDyLean.pvOf_inj v))

private def Early (s : Q) :=
  s = tag "INIT_INITIALIZER" ∨ s = tag "INIT_RESPONDER" ∨ s = tag "INITIALIZATION_STARTED"

private theorem active {s : String} (a : s ≠ "INIT_INITIALIZER") (b : s ≠ "INIT_RESPONDER")
    (c : s ≠ "INITIALIZATION_STARTED") : ¬ Early (tag s) := by
  rintro (eq | eq | eq)
  · exact separate a eq
  · exact separate b eq
  · exact separate c eq

abbrev monitored : IndexedBudget.Fields := [("Initialized",0),("StartInitialize",0),("DetectClone",0),
  ("StartChain",0),("TotalStateLoss",0),("CloneUserThread",1)]
private abbrev states : IndexedBudget.Fields := [("UserState",0)]
abbrev Gap (tr : Trace FV PV E) (th : Q) (j t : Rat) := LinearHistory.Gap tr monitored th j t

private def Through (tr : Trace FV PV E) (th : Q) (j t : Rat) :=
  ∀ {f k}, tr.actionOccursAt f k → IndexedBudget.field monitored f = some th → j < k → k ≤ t → False

private def History (tr : Trace FV PV E) (t : Rat) (thread user peer epoch : Q) :=
  ∃ u, u ≤ t ∧ ((tr.actionOccursAt (row "Initialized" [thread,user,peer,epoch]) u ∧ Through tr thread u t) ∨
    tr.actionOccursAt (row "CloneUser" [user,peer]) u)

private def Stored (tr : Trace FV PV E) (t : Rat) (f : GFact FV PV E) :=
  Early (atField f 3) ∨ History tr t (atField f 0) (atField f 1) (atField f 2) (atField f 9)

private theorem connect {u t th j} (prev : Through tr th j u) (gap : Gap tr th u t) : Gap tr th j t := by
  intro f k obs sel jk kt
  by_cases ku : k ≤ u
  · exact prev obs sel jk ku
  · exact gap obs sel (by grind) kt

private theorem quiet {t r σ} (fire : FiringAt T tr t r σ)
    (check : r.actions.all (fun a => (monitored.lookup a.name).isNone) = true) {th : Q} {f}
    (obs : tr.actionOccursAt f t) (sel : IndexedBudget.field monitored f = some th) : False := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (fire.actionsAt obs)
  have miss := Option.isNone_iff_eq_none.mp (List.all_eq_true.mp check p hp)
  change (monitored.lookup p.name).bind _ = some th at sel
  rw [miss] at sel
  contradiction

private theorem inheritEpoch {u t th a b e state r σ} (lt : u < t) (active : ¬ Early state)
    (prev : Early state ∨ History tr u th a b e) (gap : Gap tr th u t)
    (fire : FiringAt T tr t r σ) (check : r.actions.all (fun f => (monitored.lookup f.name).isNone) = true) :
    History tr t th a b e := by
  obtain ⟨j,le,⟨obs,since⟩ | cloned⟩ := prev.resolve_left active
  · refine ⟨j,Std.le_trans le (Std.le_of_lt lt),Or.inl ⟨obs,?_⟩⟩
    intro f k seen sel jk kt
    by_cases before : k < t
    · exact connect since gap seen sel jk before
    · have ktEq : k = t := by grind
      exact quiet fire check (ktEq ▸ seen) sel
  · exact ⟨j,Std.le_trans le (Std.le_of_lt lt),Or.inr cloned⟩

private def Prior (tr : Trace FV PV E) (t : Rat) (f : GFact FV PV E) :=
  ∃ u, u < t ∧ Stored tr u f ∧ Gap tr (atField f 0) u t

private theorem state {t r σ} (fire : FiringAt T tr t r σ) (p : Fact TheoryTerm)
    (hp : p ∈ r.premises) (hn : p.name = "UserState") (lin : p.persistent = false)
    (sel : IndexedBudget.field states (p.inst E σ) = some (atField (p.inst E σ) 0)) :
    Prior tr t (p.inst E σ) := by
  apply fire.inductEarlier (fun now rr ρ => ∀ q ∈ rr.premises, q.name = "UserState" → q.persistent = false →
    IndexedBudget.field states (q.inst E ρ) = some (atField (q.inst E ρ) 0) → Prior tr now (q.inst E ρ)) _ p hp hn lin sel
  intro now rr ρ here earlier q hq name linear selected
  obtain ⟨ep,he,σ,t,lt,current,eq,gap⟩ := here.lastTrackedOrigin states monitored _ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) q hq linear selected
  refine ⟨t,lt,eq ▸ ?_,gap⟩
  have ih := earlier current lt
  rw [name] at he
  change ep ∈ [(R[2],R[2].conclusions[0]), (R[3],R[3].conclusions[0]), (R[4],R[4].conclusions[0]), (R[5],R[5].conclusions[0]), (R[6],R[6].conclusions[0]), (R[8],R[8].conclusions[0]), (R[10],R[10].conclusions[0]), (R[12],R[12].conclusions[0]), (R[14],R[14].conclusions[0]), (R[15],R[15].conclusions[0]), (R[16],R[16].conclusions[0]), (R[17],R[17].conclusions[0]), (R[18],R[18].conclusions[0]), (R[19],R[19].conclusions[0]), (R[20],R[20].conclusions[0]), (R[21],R[21].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨ep,he,ρ,_,_,_,eq⟩ := current.origin R[2].premises[0] (List.getElem_mem ..)
    change ep ∈ [(R[1],R[1].conclusions[0]),(R[1],R[1].conclusions[1])] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl
    · exact Or.inl (Or.inl (Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[2]?) eq)).symm)
    · exact Or.inl (Or.inr (Or.inl (Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[2]?) eq)).symm))
  · exact Or.inl (Or.inr (Or.inr rfl))
  · exact Or.inr ⟨t,Std.le_refl _,Or.inl ⟨current.action R[4].actions[1] (List.getElem_mem ..),by intro f k _ _ hk le; exact (Std.not_lt_of_ge le) hk⟩⟩
  · exact Or.inr ⟨t,Std.le_refl _,Or.inl ⟨current.action R[5].actions[0] (List.getElem_mem ..),by intro f k _ _ hk le; exact (Std.not_lt_of_ge le) hk⟩⟩
  · obtain ⟨u,lt,old,gap⟩ := ih R[6].premises[0] (List.getElem_mem ..) rfl rfl rfl
    exact Or.inr (inheritEpoch (state := tag "RECEIVING") lt (active (by decide) (by decide) (by decide)) old gap current (by decide +kernel))
  · obtain ⟨u,lt,old,gap⟩ := ih R[8].premises[0] (List.getElem_mem ..) rfl rfl rfl
    exact Or.inr (inheritEpoch (state := tag "RECEIVING") lt (active (by decide) (by decide) (by decide)) old gap current (by decide +kernel))
  · obtain ⟨u,lt,old,gap⟩ := ih R[10].premises[0] (List.getElem_mem ..) rfl rfl rfl
    exact Or.inr (inheritEpoch (state := tag "SENDING") lt (active (by decide) (by decide) (by decide)) old gap current (by decide +kernel))
  · obtain ⟨u,lt,old,gap⟩ := ih R[12].premises[0] (List.getElem_mem ..) rfl rfl rfl
    exact Or.inr (inheritEpoch (state := tag "SENDING") lt (active (by decide) (by decide) (by decide)) old gap current (by decide +kernel))
  · obtain ⟨u,lt,old,gap⟩ := ih R[14].premises[0] (List.getElem_mem ..) rfl rfl rfl
    exact Or.inr (inheritEpoch (state := tag "SENDING") lt (active (by decide) (by decide) (by decide)) old gap current (by decide +kernel))
  · obtain ⟨u,lt,old,gap⟩ := ih R[15].premises[0] (List.getElem_mem ..) rfl rfl rfl
    exact Or.inr (inheritEpoch (state := tag "RECEIVING") lt (active (by decide) (by decide) (by decide)) old gap current (by decide +kernel))
  · obtain ⟨u,lt,old,gap⟩ := ih R[16].premises[0] (List.getElem_mem ..) rfl rfl rfl
    exact Or.inr (inheritEpoch (state := tag "RECEIVING") lt (active (by decide) (by decide) (by decide)) old gap current (by decide +kernel))
  · obtain ⟨u,lt,old,gap⟩ := ih R[17].premises[0] (List.getElem_mem ..) rfl rfl rfl
    exact Or.inr (inheritEpoch (state := tag "RECEIVING") lt (active (by decide) (by decide) (by decide)) old gap current (by decide +kernel))
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inl rfl)
  · exact Or.inr ⟨t,Std.le_refl _,Or.inr (current.action R[21].actions[1] (List.getElem_mem ..))⟩

private theorem before {u t th a b e s} (lt : u < t) (h : ¬ Early s)
    (hist : Early s ∨ History tr u th a b e) (gap : Gap tr th u t) :
    (∃ j, (j = t ∨ j < t) ∧ tr.actionOccursAt (row "Initialized" [th,a,b,e]) j ∧ Gap tr th j t) ∨
    ∃ j, j < t ∧ tr.actionOccursAt (row "CloneUser" [a,b]) j := by
  obtain ⟨j,le,obs | copy⟩ := hist.resolve_left h
  · exact Or.inl ⟨j,Or.inr (Std.lt_of_le_of_lt le lt),obs.1,connect obs.2 gap⟩
  · exact Or.inr ⟨j,Std.lt_of_le_of_lt le lt,copy⟩

theorem latest (adm : T.IsAdmissibleTrace tr) (θ : Valuation FV PV) (sorted : θ.RespectsSorts T.sig)
    {t th a b e s n} (seen : tr.actionOccursAt (row "ChainStep" [th,a,b,e,s,n]) t) :
    (∃ j, (j = t ∨ j < t) ∧ tr.actionOccursAt (row "Initialized" [th,a,b,e]) j ∧ Gap tr th j t) ∨
    ∃ j, j < t ∧ tr.actionOccursAt (row "CloneUser" [a,b]) j := by
  obtain ⟨ep,he,σ,current,eq⟩ := T.firing_of_action adm.1 seen
  have fields := congrArg Fact.args eq
  let f := ep.2.inst E σ
  have h : (∃ j, (j = t ∨ j < t) ∧ tr.actionOccursAt (row "Initialized" (f.args.take 4)) j ∧ Gap tr (f.args[0]?.getD (tag "")) j t) ∨
      ∃ j, j < t ∧ tr.actionOccursAt (row "CloneUser" ((f.args.drop 1).take 2)) j := by
    dsimp only [f]
    change ep ∈ [(R[5],R[5].actions[1]), (R[6],R[6].actions[4]), (R[8],R[8].actions[4]), (R[10],R[10].actions[2]), (R[12],R[12].actions[2]), (R[14],R[14].actions[2]), (R[15],R[15].actions[3]), (R[16],R[16].actions[1]), (R[17],R[17].actions[1]), (R[18],R[18].actions[1]), (R[19],R[19].actions[1])] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨t,Or.inl rfl,current.action R[5].actions[0] (List.getElem_mem ..),by intro f k _ _ hk kt; exact (Std.not_lt_of_ge (Std.le_of_lt hk)) kt⟩
    · obtain ⟨u,lt,old,gap⟩ := state current R[6].premises[0] (List.getElem_mem ..) rfl rfl rfl
      exact before (s := tag "RECEIVING") lt (active (by decide) (by decide) (by decide)) old gap
    · obtain ⟨u,lt,old,gap⟩ := state current R[8].premises[0] (List.getElem_mem ..) rfl rfl rfl
      exact before (s := tag "RECEIVING") lt (active (by decide) (by decide) (by decide)) old gap
    · obtain ⟨u,lt,old,gap⟩ := state current R[10].premises[0] (List.getElem_mem ..) rfl rfl rfl
      exact before (s := tag "SENDING") lt (active (by decide) (by decide) (by decide)) old gap
    · obtain ⟨u,lt,old,gap⟩ := state current R[12].premises[0] (List.getElem_mem ..) rfl rfl rfl
      exact before (s := tag "SENDING") lt (active (by decide) (by decide) (by decide)) old gap
    · obtain ⟨u,lt,old,gap⟩ := state current R[14].premises[0] (List.getElem_mem ..) rfl rfl rfl
      exact before (s := tag "SENDING") lt (active (by decide) (by decide) (by decide)) old gap
    · obtain ⟨u,lt,old,gap⟩ := state current R[15].premises[0] (List.getElem_mem ..) rfl rfl rfl
      exact before (s := tag "RECEIVING") lt (active (by decide) (by decide) (by decide)) old gap
    · obtain ⟨u,lt,old,gap⟩ := state current R[16].premises[0] (List.getElem_mem ..) rfl rfl rfl
      exact before (s := tag "RECEIVING") lt (active (by decide) (by decide) (by decide)) old gap
    · obtain ⟨u,lt,old,gap⟩ := state current R[17].premises[0] (List.getElem_mem ..) rfl rfl rfl
      exact before (s := tag "RECEIVING") lt (active (by decide) (by decide) (by decide)) old gap
    · obtain ⟨u,lt,old,gap⟩ := state current R[18].premises[0] (List.getElem_mem ..) rfl rfl rfl
      let stateValue := σ ⟨"state",.msg⟩
      have neq := adm.2 double_ratchet.inequality.deep
        (List.getElem_mem (l := T.restrictions) (n := 5) (by decide)) θ sorted stateValue (current.sorted ⟨"state",.msg⟩)
      have guard : ¬ Early (cls stateValue) := by
        rintro (same | same | same)
        · exact neq (.pub "INIT_INITIALIZER".toUTF8) (.pub _) t (current.action R[18].actions[7] (List.getElem_mem ..)) (Msg.cls_eq_iff.mp same)
        · exact neq (.pub "INIT_RESPONDER".toUTF8) (.pub _) t (current.action R[18].actions[6] (List.getElem_mem ..)) (Msg.cls_eq_iff.mp same)
        · exact neq (.pub "INITIALIZATION_STARTED".toUTF8) (.pub _) t (current.action R[18].actions[8] (List.getElem_mem ..)) (Msg.cls_eq_iff.mp same)
      exact before lt guard old gap
    · obtain ⟨u,lt,old,gap⟩ := state current R[19].premises[0] (List.getElem_mem ..) rfl rfl rfl
      let stateValue := σ ⟨"state",.msg⟩
      have neq := adm.2 double_ratchet.inequality.deep
        (List.getElem_mem (l := T.restrictions) (n := 5) (by decide)) θ sorted stateValue (current.sorted ⟨"state",.msg⟩)
      have guard : ¬ Early (cls stateValue) := by
        rintro (same | same | same)
        · exact neq (.pub "INIT_INITIALIZER".toUTF8) (.pub _) t (current.action R[19].actions[8] (List.getElem_mem ..)) (Msg.cls_eq_iff.mp same)
        · exact neq (.pub "INIT_RESPONDER".toUTF8) (.pub _) t (current.action R[19].actions[7] (List.getElem_mem ..)) (Msg.cls_eq_iff.mp same)
        · exact neq (.pub "INITIALIZATION_STARTED".toUTF8) (.pub _) t (current.action R[19].actions[9] (List.getElem_mem ..)) (Msg.cls_eq_iff.mp same)
      exact before lt guard old gap
  dsimp only [f] at h
  rw [fields] at h
  exact h

theorem chain (adm : T.IsAdmissibleTrace tr) (θ : Valuation FV PV) (sorted : θ.RespectsSorts T.sig)
    {t th a b e s n} (seen : tr.actionOccursAt (row "ChainStep" [th,a,b,e,s,n]) t) :
    (∃ j, (j = t ∨ j < t) ∧ tr.actionOccursAt (row "Initialized" [th,a,b,e]) j) ∨
    ∃ j, j < t ∧ tr.actionOccursAt (row "CloneUser" [a,b]) j := by
  rcases latest adm θ sorted seen with ⟨j,order,init,_⟩ | cloned
  · exact Or.inl ⟨j,order,init⟩
  · exact Or.inr cloned

private theorem startedWriter {t σ ep} (he : ep ∈ T.producers "UserState")
    (fire : FiringAt T tr t ep.1 σ) (stateEq : atField (ep.2.inst E σ) 3 = tag "INITIALIZATION_STARTED") :
    let f := ep.2.inst E σ
    tr.actionOccursAt (row "StartInitialize" [atField f 0,atField f 1,atField f 2,atField f 9]) t ∨
    tr.actionOccursAt (row "CloneUser" [atField f 1,atField f 2]) t := by
  change ep ∈ [(R[2],R[2].conclusions[0]), (R[3],R[3].conclusions[0]), (R[4],R[4].conclusions[0]), (R[5],R[5].conclusions[0]), (R[6],R[6].conclusions[0]), (R[8],R[8].conclusions[0]), (R[10],R[10].conclusions[0]), (R[12],R[12].conclusions[0]), (R[14],R[14].conclusions[0]), (R[15],R[15].conclusions[0]), (R[16],R[16].conclusions[0]), (R[17],R[17].conclusions[0]), (R[18],R[18].conclusions[0]), (R[19],R[19].conclusions[0]), (R[20],R[20].conclusions[0]), (R[21],R[21].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨ep,he,ρ,_,_,_,eq⟩ := fire.origin R[2].premises[0] (List.getElem_mem ..)
    change ep ∈ [(R[1],R[1].conclusions[0]),(R[1],R[1].conclusions[1])] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl
    · have value := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[2]?) eq)
      exact False.elim (separate (a := "INIT_INITIALIZER") (b := "INITIALIZATION_STARTED") (by decide) (value.trans stateEq))
    · have value := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[2]?) eq)
      exact False.elim (separate (a := "INIT_RESPONDER") (b := "INITIALIZATION_STARTED") (by decide) (value.trans stateEq))
  · exact Or.inl (fire.action R[3].actions[1] (List.getElem_mem ..))
  · exact False.elim (separate (a := "SENDING") (b := "INITIALIZATION_STARTED") (by decide) stateEq)
  · exact False.elim (separate (a := "RECEIVING") (b := "INITIALIZATION_STARTED") (by decide) stateEq)
  · exact False.elim (separate (a := "SENDING") (b := "INITIALIZATION_STARTED") (by decide) stateEq)
  · exact False.elim (separate (a := "RECEIVING") (b := "INITIALIZATION_STARTED") (by decide) stateEq)
  · exact False.elim (separate (a := "SENDING") (b := "INITIALIZATION_STARTED") (by decide) stateEq)
  · exact False.elim (separate (a := "SENDING") (b := "INITIALIZATION_STARTED") (by decide) stateEq)
  · exact False.elim (separate (a := "RECEIVING") (b := "INITIALIZATION_STARTED") (by decide) stateEq)
  · exact False.elim (separate (a := "RECEIVING") (b := "INITIALIZATION_STARTED") (by decide) stateEq)
  · exact False.elim (separate (a := "RECEIVING") (b := "INITIALIZATION_STARTED") (by decide) stateEq)
  · exact False.elim (separate (a := "RECEIVING") (b := "INITIALIZATION_STARTED") (by decide) stateEq)
  · exact False.elim (separate (a := "INIT_INITIALIZER") (b := "INITIALIZATION_STARTED") (by decide) stateEq)
  · exact False.elim (separate (a := "INIT_INITIALIZER") (b := "INITIALIZATION_STARTED") (by decide) stateEq)
  · exact False.elim (separate (a := "INIT_INITIALIZER") (b := "INITIALIZATION_STARTED") (by decide) stateEq)
  · exact Or.inr (fire.action R[21].actions[1] (List.getElem_mem ..))

theorem startBeforeInit (adm : T.IsAdmissibleTrace tr) {th a b e t}
    (seen : tr.actionOccursAt (row "Initialized" [th,a,b,e]) t) :
    (∃ j, j ≤ t ∧ tr.actionOccursAt (row "StartInitialize" [th,a,b,e]) j ∧ Gap tr th j t) ∨
    ∃ j, j < t ∧ tr.actionOccursAt (row "CloneUser" [a,b]) j := by
  obtain ⟨ep,he,σ,fire,eq⟩ := T.firing_of_action adm.1 seen
  have fields := congrArg Fact.args eq
  let f := ep.2.inst E σ
  have h : (∃ j, j ≤ t ∧ tr.actionOccursAt (row "StartInitialize" f.args) j ∧ Gap tr (f.args[0]?.getD (tag "")) j t) ∨
      ∃ j, j < t ∧ tr.actionOccursAt (row "CloneUser" ((f.args.drop 1).take 2)) j := by
    change ep ∈ [(R[4],R[4].actions[1]),(R[5],R[5].actions[0])] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    dsimp only [f]
    rcases he with rfl | rfl
    · exact Or.inl ⟨t,Std.le_refl _,fire.action R[4].actions[0] (List.getElem_mem ..),
        by intro f k _ _ hk kt; exact (Std.not_lt_of_ge (Std.le_of_lt hk)) kt⟩
    · obtain ⟨prior,member,ρ,u,lt,previous,eq,gap⟩ := fire.lastTrackedOrigin states monitored
        (atField (R[5].premises[0].inst E σ) 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        R[5].premises[0] (List.getElem_mem ..) rfl rfl
      have tagEq : atField (prior.2.inst E ρ) 3 = tag "INITIALIZATION_STARTED" := eq ▸ rfl
      have start := startedWriter member previous tagEq
      dsimp only at start
      rw [eq] at start
      rcases start with obs | copy
      · exact Or.inl ⟨u,Std.le_of_lt lt,obs,gap⟩
      · exact Or.inr ⟨u,lt,copy⟩
  dsimp only [f] at h
  rw [fields] at h
  exact h

theorem coinitialized {tr : Trace FV PV E} (adm : T.IsAdmissibleTrace tr) {th a b e e' t}
    (init : tr.actionOccursAt (row "Initialized" [th,a,b,e]) t)
    (start : tr.actionOccursAt (row "StartInitialize" [th,a,b,e']) t) : e = e' := by
  obtain ⟨ep,he,σ,fire,eq⟩ := T.firing_of_action adm.1 init
  change ep ∈ [(R[4],R[4].actions[1]),(R[5],R[5].actions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · have other := fire.identify_action "StartInitialize" rfl R[4].actions[0] (by decide +kernel) start
    have first := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[3]?) eq)
    have second := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[3]?) other)
    exact first.symm.trans second
  · obtain ⟨p,hp,same⟩ := List.mem_map.mp (fire.actionsAt start)
    have allFalse : R[5].actions.all (·.name != "StartInitialize") = true := by decide +kernel
    exact False.elim (bne_iff_ne.mp (List.all_eq_true.mp allFalse p hp) (congrArg Fact.name same))

end double_ratchet.EpochOrigin
