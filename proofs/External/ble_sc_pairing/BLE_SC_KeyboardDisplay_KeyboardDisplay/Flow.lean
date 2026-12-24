import External.ble_sc_pairing.BLE_SC_KeyboardDisplay_KeyboardDisplay.Channel

/-! Following values between the steps of a run. A produced fact fills a premise with the same
columns; every state of a run descends from the run's first step; the restrictions `Eq` and
`Neq` hold; and the user never pairs the initiator device with itself. -/

namespace BLE_SC_JW_NC_PE_OOB.Flow
open Tamarin.Semantics Basics Runs

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

/-- A column of a produced fact equals the column of the premise that it fills. -/
theorem link {a b : Fact TheoryTerm} {τ σ : GSubst FV PV} (e : a.inst E τ = b.inst E σ) (k : Nat)
    {s t : TheoryTerm} (hs : a.args[k]? = some s) (ht : b.args[k]? = some t) :
    cls (s.inst τ) = cls (t.inst σ) :=
  colEq e (argOf hs τ) (argOf ht σ)

theorem crossOne : ∀ n (h : n < rules.length),
    crossW (initLow 1) rules[n].premises rules[n].conclusions = 1 → n = 17 := by
  decide +kernel

section
variable {ex : Exe} (adm : T.IsAdmissibleTrace ex.trace) (valid : ex.Valid T.sig T.protocolAndDeductionRules)

include valid in
/-- A state of a run exists only after a source step of the run fired. -/
theorem sourceExists (names : List String) (k : Nat) (isSrc : Rule → Bool)
    (check : rules.all (constantCheck names k isSrc) = true)
    {i : Nat} {r : Rule} {σ : GSubst FV PV} (fire : Fired ex i r σ) (p : Fact TheoryTerm) (hp : p ∈ r.premises)
    (hn : names.contains p.name = true) : ∃ j r' σ', r' ∈ rules ∧ isSrc r' = true ∧ Fired ex j r' σ' := by
  let property (g : GFact FV PV E) : Prop :=
    names.contains g.name = true → ∃ j r' σ', r' ∈ rules ∧ isSrc r' = true ∧ Fired ex j r' σ'
  have step : ∀ {i r σ}, Fired ex i r σ → r ∈ rules → (∀ p ∈ r.premises, property (p.inst E σ)) →
      ∀ p ∈ r.conclusions ++ r.actions, property (p.inst E σ) := by
    intro i r σ fire hr pre f hf hfn
    have ok := List.all_eq_true.mp check r hr
    simp only [constantCheck,Bool.or_eq_true] at ok
    rcases ok with ((vac | blk) | src) | copy
    · exact (Network.neverFires valid fire vac).elim
    · exact (Columns.neverFires valid fire blk).elim
    · exact ⟨i,r,σ,hr,src,fire⟩
    · have h := List.all_eq_true.mp copy f hf
      simp only [Bool.or_eq_true,Bool.not_eq_true',Bool.and_eq_true] at h
      rcases h with h | ⟨_,h⟩
      · simp [Fact.inst] at hfn; simp [hfn] at h
      · obtain ⟨q,hq,h⟩ := List.any_eq_true.mp h
        simp only [Bool.and_eq_true,beq_iff_eq] at h
        exact pre q hq h.1
  exact fire.premise_invariant valid property step p hp hn

include valid in
/-- A state of the initiator's run exists only after the initiator device was set up. -/
theorem initAnchor {i : Nat} {r : Rule} {σ : GSubst FV PV} (fire : Fired ex i r σ) (p : Fact TheoryTerm)
    (hp : p ∈ r.premises) (hn : initStates.contains p.name = true) : ∃ j ρ, Fired ex j R[4] ρ := by
  obtain ⟨_,_,_,_,src,f⟩ := sourceExists valid initStates 0 _ initCol0Check fire p hp hn
  obtain ⟨_,scan⟩ := scanOf valid f (beq_iff_eq.mp src)
  obtain ⟨j,ρ,f4,_⟩ := initDevice valid scan R[12].premises[1] (List.getElem_mem ..) rfl rfl
  exact ⟨j,ρ,f4⟩

include valid in
/-- A state of the initiator after the response exists only after the response was taken. -/
theorem pairedAnchor {i : Nat} {r : Rule} {σ : GSubst FV PV} (fire : Fired ex i r σ) (p : Fact TheoryTerm)
    (hp : p ∈ r.premises) (hn : initPaired.contains p.name = true) : ∃ j ρ, Fired ex j R[17] ρ := by
  obtain ⟨k,r',σ',hr,src,f⟩ := sourceExists valid initPaired 6 _ initCol6Check fire p hp hn
  obtain ⟨n,hn,rfl⟩ := List.getElem_of_mem hr
  obtain rfl := crossOne n hn (beq_iff_eq.mp src)
  exact ⟨k,σ',f⟩

include valid in
/-- A state of the responder's run exists only after the response. -/
theorem respAnchor {i : Nat} {r : Rule} {σ : GSubst FV PV} (fire : Fired ex i r σ) (p : Fact TheoryTerm)
    (hp : p ∈ r.premises) (hn : respStates.contains p.name = true) : ∃ j ρ, Fired ex j R[14] ρ := by
  obtain ⟨_,_,_,_,src,f⟩ := sourceExists valid respStates 0 _ respCol0Check fire p hp hn
  obtain ⟨act,hact,hname⟩ := srcAction (beq_iff_eq.mp src)
  have seen := (f.firingAt valid).action act hact
  obtain ⟨ep,mem,ρ,j,g,_,_⟩ := Execution.fired_of_action valid seen
  change ep ∈ T.emitters act.name at mem
  rw [hname] at mem
  change ep ∈ [(R[14],R[14].actions[0]),(R[16],R[16].actions[0])] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · exact ⟨j,ρ,g⟩
  · exact (Columns.neverFires valid g (by decide)).elim

include adm valid in
/-- An `Eq` action of a step holds. -/
theorem checked {i : Nat} {r : Rule} {σ : GSubst FV PV} (fire : Fired ex i r σ)
    (action : Fact TheoryTerm) (mem : action ∈ r.actions) (x y : TheoryTerm)
    (hx : x.declared T.sig = true) (hy : y.declared T.sig = true)
    (shape : action = ⟨"Eq",false,[x,y]⟩) : cls (x.inst σ) = cls (y.inst σ) := by
  have eq := adm.2 Equality.deep (List.getElem_mem (l := T.restrictions) (n := 10) (by decide)) θ0 θ0sorted
  have seen := (fire.firingAt valid).action action mem
  rw [shape] at seen
  exact Msg.cls_eq_iff.mpr (eq _ (built σ fire.sorted x hx) _ (built σ fire.sorted y hy) _ seen)

include adm valid in
/-- The user never pairs the initiator device with itself. -/
theorem pairingApart {j : Nat} {ρ : GSubst FV PV} (f4 : Fired ex j R[4] ρ) {i : Nat} {r : Rule}
    {σ : GSubst FV PV} (fire : Fired ex i r σ) (p : Fact TheoryTerm) (hp : p ∈ r.premises)
    (hn : p.name = "Pairing") {a b : TheoryTerm} (ha : p.args[0]? = some a) (hb : p.args[1]? = some b)
    (h1 : cls (a.inst σ) = cls (pv ρ "D")) (h2 : cls (b.inst σ) = cls (pv ρ "D")) : False := by
  obtain ⟨d,hd,τ,_,_,f,e⟩ := fire.origin valid p hp
  rw [hn] at hd
  change d ∈ [(R[13],R[13].conclusions[0]),(R[14],R[14].conclusions[0]),(R[15],R[15].conclusions[0]),
    (R[16],R[16].conclusions[0])] at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · have c0 := link e 0 (s := .var ⟨"InitD",.msg⟩) rfl ha
    have c1 := link e 1 (s := .var ⟨"ResD",.msg⟩) rfl hb
    obtain ⟨d',hd',π,_,_,f12,e'⟩ := f.origin valid R[13].premises[0] (List.getElem_mem ..)
    change d' ∈ [(R[12],R[12].conclusions[0])] at hd'
    obtain rfl := List.mem_singleton.mp hd'
    have s0 := link e' 0 (s := .var ⟨"InitD",.msg⟩) (t := .var ⟨"InitD",.msg⟩) rfl rfl
    have s5 := link e' 5 (s := .var ⟨"ResD",.msg⟩) (t := .var ⟨"ResD",.msg⟩) rfl rfl
    have seen := (f12.firingAt valid).action R[12].actions[1] (List.getElem_mem ..)
    change ex.trace.actionOccursAt (row "Neq" [cls (v π "InitD"),cls (v π "ResD")]) _ at seen
    have same : cls (v π "ResD") = cls (v π "InitD") :=
      s5.trans (c1.trans (h2.trans (h1.symm.trans (c0.symm.trans s0.symm))))
    rw [same] at seen
    exact adm.2 Inequality.deep (List.getElem_mem (l := T.restrictions) (n := 11) (by decide)) θ0 θ0sorted
      _ (built π f12.sorted (.var ⟨"InitD",.msg⟩) rfl) _ seen
  · have c1 := link e 1 (s := .var ⟨"ResD",.msg⟩) rfl hb
    obtain ⟨_,τ',f5,e5⟩ := resDevice valid f R[14].premises[1] (List.getElem_mem ..) rfl rfl
    have d0 := link e5 0 (s := .var ⟨"D",.pub⟩) (t := .var ⟨"ResD",.msg⟩) rfl rfl
    exact namesDiffer adm valid f4 f5 (h2.symm.trans (c1.symm.trans d0.symm))
  · exact Columns.neverFires valid f (by decide)
  · exact Columns.neverFires valid f (by decide)

end

end BLE_SC_JW_NC_PE_OOB.Flow
