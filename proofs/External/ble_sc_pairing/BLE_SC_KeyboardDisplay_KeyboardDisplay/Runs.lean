import External.ble_sc_pairing.BLE_SC_KeyboardDisplay_KeyboardDisplay.Columns
import TamarinDyLean.ProtocolProofs.GroundBindings

/-! The two devices and their runs. There is one initiator device and one responder device,
with different names. Each device runs one session: the restrictions allow one scan and one
response, and every state fact of a run descends from that step. A step that leaves a set of
earlier states therefore happens at most once. -/

namespace BLE_SC_JW_NC_PE_OOB.Runs
open Tamarin.Semantics Basics GroundExecution

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def θ0 : Valuation FV PV := ⟨({} : GroundBindings T.sig).subst,fun _ => 0⟩
theorem θ0sorted : θ0.RespectsSorts T.sig := ({} : GroundBindings T.sig).sorted

abbrev Fired (ex : Exe) (i : Nat) (r : Rule) (σ : GSubst FV PV) := Execution.Fired T ex i r σ

theorem timeEq {i j : Nat} (h : ((i+1 : Nat) : Rat) = ((j+1 : Nat) : Rat)) : i = j := by
  have : i + 1 = j + 1 := by exact_mod_cast h
  omega

theorem sameStep {ex : Exe} {i : Nat} {r r' : Rule} {σ σ' : GSubst FV PV} (a : Fired ex i r σ)
    (b : Fired ex i r' σ') : r.inst E σ = r'.inst E σ' :=
  a.same.symm.trans b.same

/-- Two firings at one index instantiate their conclusions alike. -/
theorem sameConclusion {ex : Exe} {i : Nat} {r r' : Rule} {σ σ' : GSubst FV PV} (a : Fired ex i r σ)
    (b : Fired ex i r' σ') (k : Nat) :
    (r.conclusions.map (Fact.inst E σ))[k]? = (r'.conclusions.map (Fact.inst E σ'))[k]? :=
  congrArg (fun g : GroundRuleInstance FV PV E => g.conclusions[k]?) (sameStep a b)

theorem sameActions {ex : Exe} {i : Nat} {r r' : Rule} {σ σ' : GSubst FV PV} (a : Fired ex i r σ)
    (b : Fired ex i r' σ') : r.actions.map (Fact.inst E σ) = r'.actions.map (Fact.inst E σ') :=
  congrArg (fun g : GroundRuleInstance FV PV E => g.actions) (sameStep a b)

theorem sameConclusionAt {ex : Exe} {i : Nat} {r r' : Rule} {σ σ' : GSubst FV PV} (a : Fired ex i r σ)
    (b : Fired ex i r' σ') (k : Nat) (hk : k < r.conclusions.length) (hk' : k < r'.conclusions.length) :
    r.conclusions[k].inst E σ = r'.conclusions[k].inst E σ' := by
  have := sameConclusion a b k
  simp only [List.getElem?_map,List.getElem?_eq_getElem hk,List.getElem?_eq_getElem hk',Option.map_some,
    Option.some.injEq] at this
  exact this

/-- Rules whose action names differ never fire at one index. -/
theorem apart {ex : Exe} {i : Nat} {r r' : Rule} {σ σ' : GSubst FV PV} (a : Fired ex i r σ)
    (b : Fired ex i r' σ') (names : r.actions.map (·.name) ≠ r'.actions.map (·.name)) : False := by
  apply names
  have := congrArg (List.map (fun f : GFact FV PV E => f.name)) (sameActions a b)
  simpa [List.map_map,Function.comp_def,Fact.inst] using this

section Devices
variable {ex : Exe} (adm : T.IsAdmissibleTrace ex.trace) (valid : ex.Valid T.sig T.protocolAndDeductionRules)

include adm valid in
theorem initOnce {i j : Nat} {σ σ' : GSubst FV PV} (a : Fired ex i R[4] σ) (b : Fired ex j R[4] σ') : i = j := by
  have once := adm.2 OnlyoneInit.deep (List.getElem_mem (l := T.restrictions) (n := 0) (by decide)) θ0 θ0sorted
  exact timeEq (once _ _ ⟨(a.firingAt valid).action R[4].actions[1] (List.getElem_mem ..),
    (b.firingAt valid).action R[4].actions[1] (List.getElem_mem ..)⟩)

include adm valid in
theorem resOnce {i j : Nat} {σ σ' : GSubst FV PV} (a : Fired ex i R[5] σ) (b : Fired ex j R[5] σ') : i = j := by
  have once := adm.2 OnlyoneRes.deep (List.getElem_mem (l := T.restrictions) (n := 1) (by decide)) θ0 θ0sorted
  exact timeEq (once _ _ ⟨(a.firingAt valid).action R[5].actions[1] (List.getElem_mem ..),
    (b.firingAt valid).action R[5].actions[1] (List.getElem_mem ..)⟩)

include adm valid in
/-- The two devices have different names. -/
theorem namesDiffer {i j : Nat} {σ σ' : GSubst FV PV} (a : Fired ex i R[4] σ) (b : Fired ex j R[5] σ') :
    cls (pv σ "D") ≠ cls (pv σ' "D") := by
  intro same
  have once := adm.2 unique.deep (List.getElem_mem (l := T.restrictions) (n := 12) (by decide)) θ0 θ0sorted
  have h1 := (a.firingAt valid).action R[4].actions[0] (List.getElem_mem ..)
  have h2 := (b.firingAt valid).action R[5].actions[0] (List.getElem_mem ..)
  change ex.trace.actionOccursAt (row "Unique" [cls (pv σ "D")]) _ at h1
  change ex.trace.actionOccursAt (row "Unique" [cls (pv σ' "D")]) _ at h2
  rw [← same] at h2
  obtain rfl := timeEq (once (pv σ "D") (built σ a.sorted (.var ⟨"D",.pub⟩) rfl) _ _ ⟨h1,h2⟩)
  exact apart a b (by decide)

include valid in
/-- A device fact comes from a device's setup rule. -/
theorem deviceOrigin {i : Nat} {r : Rule} {σ : GSubst FV PV} (fire : Fired ex i r σ) (p : Fact TheoryTerm)
    (hp : p ∈ r.premises) (name : p.name = "Device") :
    (∃ j ρ, Fired ex j R[4] ρ ∧ R[4].conclusions[0].inst E ρ = p.inst E σ) ∨
    (∃ j ρ, Fired ex j R[5] ρ ∧ R[5].conclusions[0].inst E ρ = p.inst E σ) := by
  obtain ⟨ep,mem,ρ,j,_,origin,eq⟩ := fire.origin valid p hp
  rw [name] at mem
  change ep ∈ [(R[4],R[4].conclusions[0]),(R[5],R[5].conclusions[0])] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · exact .inl ⟨j,ρ,origin,eq⟩
  · exact .inr ⟨j,ρ,origin,eq⟩

theorem argOf {p : Fact TheoryTerm} {k : Nat} {t : TheoryTerm} (h : p.args[k]? = some t) (σ : GSubst FV PV) :
    (p.inst E σ).args[k]? = some (cls (t.inst σ)) := by
  rw [Columns.argInst,h]; rfl

include valid in
/-- A device fact of the initiator role comes from the initiator's setup. -/
theorem initDevice {i : Nat} {r : Rule} {σ : GSubst FV PV} (fire : Fired ex i r σ) (p : Fact TheoryTerm)
    (hp : p ∈ r.premises) (name : p.name = "Device") (role : p.args[6]? = some (.pub "Initiator")) :
    ∃ j ρ, Fired ex j R[4] ρ ∧ R[4].conclusions[0].inst E ρ = p.inst E σ := by
  rcases deviceOrigin valid fire p hp name with h | ⟨j,ρ,_,eq⟩
  · exact h
  · have := colEq eq (argOf (t := .pub "Responder") rfl ρ) (argOf role σ)
    exact absurd (litInj _ _ this) (by decide)

include valid in
theorem resDevice {i : Nat} {r : Rule} {σ : GSubst FV PV} (fire : Fired ex i r σ) (p : Fact TheoryTerm)
    (hp : p ∈ r.premises) (name : p.name = "Device") (role : p.args[6]? = some (.pub "Responder")) :
    ∃ j ρ, Fired ex j R[5] ρ ∧ R[5].conclusions[0].inst E ρ = p.inst E σ := by
  rcases deviceOrigin valid fire p hp name with ⟨j,ρ,_,eq⟩ | h
  · have := colEq eq (argOf (t := .pub "Initiator") rfl ρ) (argOf role σ)
    exact absurd (litInj _ _ this) (by decide)
  · exact h

include adm valid in
/-- Every scan belongs to the one initiator device, so there is at most one scan. -/
theorem scanOnce {i j : Nat} {σ σ' : GSubst FV PV} (a : Fired ex i R[12] σ) (b : Fired ex j R[12] σ') : i = j := by
  obtain ⟨k,ρ,fk,ek⟩ := initDevice valid a R[12].premises[1] (List.getElem_mem ..) rfl rfl
  obtain ⟨l,π,fl,el⟩ := initDevice valid b R[12].premises[1] (List.getElem_mem ..) rfl rfl
  obtain rfl := initOnce adm valid fk fl
  have device := sameConclusionAt fk fl 0 (by decide) (by decide)
  have same : cls (σ ⟨"InitD",.msg⟩) = cls (σ' ⟨"InitD",.msg⟩) :=
    (colEq ek (argOf (k := 0) (t := .var ⟨"D",.pub⟩) rfl ρ) (argOf (k := 0) (t := .var ⟨"InitD",.msg⟩) rfl σ)).symm.trans
      ((colEq device (argOf (k := 0) (t := .var ⟨"D",.pub⟩) rfl ρ) (argOf (k := 0) (t := .var ⟨"D",.pub⟩) rfl π)).trans
        (colEq el (argOf (k := 0) (t := .var ⟨"D",.pub⟩) rfl π) (argOf (k := 0) (t := .var ⟨"InitD",.msg⟩) rfl σ')))
  have once := adm.2 OneInitOneResD.deep (List.getElem_mem (l := T.restrictions) (n := 4) (by decide)) θ0 θ0sorted
  have h1 := (a.firingAt valid).action R[12].actions[0] (List.getElem_mem ..)
  have h2 := (b.firingAt valid).action R[12].actions[0] (List.getElem_mem ..)
  change ex.trace.actionOccursAt (row "OneInitOneResD" [cls (σ ⟨"InitD",.msg⟩),cls (σ ⟨"ResD",.msg⟩)]) _ at h1
  change ex.trace.actionOccursAt (row "OneInitOneResD" [cls (σ' ⟨"InitD",.msg⟩),cls (σ' ⟨"ResD",.msg⟩)]) _ at h2
  rw [← same] at h2
  exact timeEq (once (σ ⟨"InitD",.msg⟩) (built σ a.sorted (.var ⟨"InitD",.msg⟩) rfl) (σ ⟨"ResD",.msg⟩)
    (built σ a.sorted (.var ⟨"ResD",.msg⟩) rfl) (σ' ⟨"ResD",.msg⟩) (built σ' b.sorted (.var ⟨"ResD",.msg⟩) rfl)
    _ _ ⟨h1,h2⟩).1

include adm valid in
/-- There is at most one response; its out-of-band variant never fires. -/
theorem responseOnce {i j : Nat} {σ σ' : GSubst FV PV} (a : Fired ex i R[14] σ) (b : Fired ex j R[14] σ') : i = j := by
  have once := adm.2 ResDOnlyOneThread.deep (List.getElem_mem (l := T.restrictions) (n := 5) (by decide)) θ0 θ0sorted
  exact timeEq (once _ _ ⟨(a.firingAt valid).action R[14].actions[0] (List.getElem_mem ..),
    (b.firingAt valid).action R[14].actions[0] (List.getElem_mem ..)⟩)

end Devices

/-! Cuts through a run. The marked facts are a run's earlier linear states. Only the run's
first step creates them without consuming one, and the restrictions allow that step once. A
step that consumes a marked fact and produces none crosses the cut; it happens at most once. -/

section Cuts

def mark {α : Type} (low : List String) (f : Fact α) : Bool := !f.persistent && low.contains f.name

def crossW {α : Type} (low : List String) (premises conclusions : List (Fact α)) : Nat :=
  if premises.any (mark low) && !(conclusions.any (mark low)) then 1 else 0

def srcW {α : Type} (src : String) (actions : List (Fact α)) : Nat :=
  if actions.any (·.name == src) then 1 else 0

def balanced (low : List String) (src : String) (r : Rule) : Bool :=
  r.conclusions.countP (mark low) + crossW low r.premises r.conclusions ≤
    (r.premises.filter (!·.persistent)).countP (mark low) + srcW src r.actions

theorem markInst (low : List String) (σ : GSubst FV PV) : mark low ∘ Fact.inst E σ = mark low := rfl
theorem persistentInst (σ : GSubst FV PV) :
    (fun f : GFact FV PV E => !f.persistent) ∘ Fact.inst E σ = (fun f : Fact TheoryTerm => !f.persistent) := rfl
theorem nameInst (src : String) (σ : GSubst FV PV) :
    (fun f : GFact FV PV E => f.name == src) ∘ Fact.inst E σ = (fun f : Fact TheoryTerm => f.name == src) := rfl

theorem crossInst (low : List String) (r : Rule) (σ : GSubst FV PV) :
    crossW low (r.inst E σ).premises (r.inst E σ).conclusions = crossW low r.premises r.conclusions := by
  simp only [crossW,Rule.inst,List.any_map,markInst]

theorem srcInst (src : String) (r : Rule) (σ : GSubst FV PV) :
    srcW src (r.inst E σ).actions = srcW src r.actions := by
  simp only [srcW,Rule.inst,List.any_map,nameInst]

theorem balancedInst {low : List String} {src : String} {r : Rule} (h : balanced low src r = true)
    (σ : GSubst FV PV) :
    (r.inst E σ).conclusions.countP (mark low) + crossW low (r.inst E σ).premises (r.inst E σ).conclusions ≤
    ((r.inst E σ).premises.filter (!·.persistent)).countP (mark low) + srcW src (r.inst E σ).actions := by
  rw [crossInst,srcInst]
  simp only [Rule.inst,List.countP_map,markInst,List.filter_map,persistentInst]
  exact of_decide_eq_true h

variable {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)

include valid in
theorem stepFired {k : Nat} (hk : k < ex.seq.length) :
    ∃ r ∈ rules, ∃ σ, Fired ex k r σ := by
  obtain ⟨r,hr,σ,sorted,eq⟩ := followsSteps_instance valid.2.1 hk
  exact ⟨r,hr,σ,⟨sorted,hk,eq⟩⟩

include valid in
/-- Two crossing steps of a cut coincide. -/
theorem cutOnce (low : List String) (src : String) (check : rules.all (balanced low src) = true)
    (srcOnce : ∀ {i j r r' σ σ'}, r ∈ rules → r' ∈ rules → Fired ex i r σ → Fired ex j r' σ' →
      srcW src r.actions = 1 → srcW src r'.actions = 1 → i = j)
    {i j : Nat} {r r' : Rule} {σ σ' : GSubst FV PV} (a : Fired ex i r σ) (b : Fired ex j r' σ')
    (ca : crossW low r.premises r.conclusions = 1) (cb : crossW low r'.premises r'.conclusions = 1) : i = j := by
  let gw (f : GroundRuleInstance FV PV E → Nat) (step : GroundRuleInstance FV PV E × State FV PV E) := f step.1
  let cross := gw (fun g => crossW low g.premises g.conclusions)
  let source := gw (fun g => srcW src g.actions)
  have local_ (step) (hs : step ∈ ex.seq) :
      gw (fun g => g.conclusions.countP (mark low)) step + cross step ≤
      gw (fun g => (g.premises.filter (!·.persistent)).countP (mark low)) step + source step := by
    obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hs
    obtain ⟨r,hr,σ,f⟩ := stepFired valid hk
    simp only [gw,cross,source,f.same]
    exact balancedInst (List.all_eq_true.mp check r hr) σ
  have total := LinearBudget.sum_balance ex.seq _ _ _ _ local_
  have spent := ex.marked_consumption valid (mark low)
  have once : (ex.seq.map source).sum ≤ 1 := by
    apply LinearBudget.sum_bound_of_unique_index
    · intro step _
      simp only [source,gw,srcW]
      split <;> omega
    · intro k l hk hl pk pl
      obtain ⟨r,hr,σ,f⟩ := stepFired valid hk
      obtain ⟨r',hr',σ',f'⟩ := stepFired valid hl
      simp only [source,gw,f.same,f'.same,srcInst] at pk pl
      exact srcOnce hr hr' f f' (by unfold srcW at pk ⊢; split at pk <;> simp_all)
        (by unfold srcW at pl ⊢; split at pl <;> simp_all)
  have bound : (ex.seq.map cross).sum ≤ 1 := by
    simp only [gw] at total spent
    omega
  apply Execution.unique_index_of_sum_le_one cross bound a.within b.within
  · simp only [cross,gw,a.same,crossInst,ca]; omega
  · simp only [cross,gw,b.same,crossInst,cb]; omega

end Cuts

/-! The two runs. -/

def initRanks : List (String × Nat) :=
  [("State_Scaned",0),("InitDReqPairing",1),("InitDStartPairing",2),("InitDSentDH",3),("InitDDHKey",4),
   ("JW_State_Init_Sent_Nonce",5),("NC_State_Init_Sent_Nonce",5),("PE_InitDDisplayed1",5),
   ("PE_InitDWaitInput1",5),("State_InitD_InjectSecret",5),
   ("JW_State_Init_Checked",6),("NC_State_Init_Displayed",6),("PE_InitDInjectSecret",6),("OOB_InitDSentNonce",6),
   ("NC_State_Init_ReDisplayed",7),("PE_InitDSentCommitment",7),("PE_InitDSentNonce",8),("State_InitDChecked1",9),
   ("PE_InitDWaitInput2",10),("State_Init_OK",11),("InitDSentEa",12),("State_InitDAuthSta2_End",13),
   ("State_InitDDistributedBoth",14)]

def respRanks : List (String × Nat) :=
  [("ResDStartPairing",0),("ResDDHKey",1),
   ("JW_State_Res_Sent_Commitment",2),("NC_State_Res_Sent_Commitment",2),("PE_ResDDisplayed1",2),
   ("PE_ResDWaitInput1",2),("State_ResD_InjectSecret",2),
   ("JW_State_Res_Checked",3),("NC_State_Res_Displayed",3),("PE_ResDInjectSecret",3),
   ("NC_State_Res_ReDisplayed",4),("PE_ResDSentCommitment",4),("State_ResDChecked1",5),("PE_ResDWaitInput2",6),
   ("State_Res_OK",7),("State_ResDAuthSta2_End",8),("State_ResDDistributed",9),("State_ResDDistributedBoth",10)]

def initLow (k : Nat) : List String := (initRanks.filter (·.2 ≤ k)).map (·.1)
def respLow (k : Nat) : List String := (respRanks.filter (·.2 ≤ k)).map (·.1)

theorem initBalanced : (List.range 15).all (fun k => rules.all (balanced (initLow k) "OneInitOneResD")) = true := by
  decide +kernel

theorem respBalanced : (List.range 11).all (fun k => rules.all (balanced (respLow k) "AFResDOnlyOneThread")) = true := by
  decide +kernel

section Runs
variable {ex : Exe} (adm : T.IsAdmissibleTrace ex.trace) (valid : ex.Valid T.sig T.protocolAndDeductionRules)

theorem srcAction {src : String} {acts : List (Fact TheoryTerm)} (h : srcW src acts = 1) :
    ∃ a ∈ acts, a.name = src := by
  unfold srcW at h
  split at h
  · rename_i hany
    obtain ⟨a,ha,hn⟩ := List.any_eq_true.mp hany
    exact ⟨a,ha,beq_iff_eq.mp hn⟩
  · contradiction

include valid in
theorem scanOf {i : Nat} {r : Rule} {σ : GSubst FV PV} (a : Fired ex i r σ)
    (h : srcW "OneInitOneResD" r.actions = 1) : ∃ ρ, Fired ex i R[12] ρ := by
  obtain ⟨act,hact,hn⟩ := srcAction h
  have seen := (a.firingAt valid).action act hact
  obtain ⟨ep,mem,ρ,j,f,time,_⟩ := Execution.fired_of_action valid seen
  change ep ∈ T.emitters act.name at mem
  rw [hn] at mem
  change ep ∈ [(R[12],R[12].actions[0])] at mem
  obtain rfl := List.mem_singleton.mp mem
  obtain rfl := timeEq time
  exact ⟨ρ,f⟩

include adm valid in
theorem initCut (k : Nat) (hk : k < 15) {i j : Nat} {r r' : Rule} {σ σ' : GSubst FV PV}
    (a : Fired ex i r σ) (b : Fired ex j r' σ')
    (ca : crossW (initLow k) r.premises r.conclusions = 1) (cb : crossW (initLow k) r'.premises r'.conclusions = 1) :
    i = j := by
  apply cutOnce valid (initLow k) "OneInitOneResD"
    (List.all_eq_true.mp initBalanced k (List.mem_range.mpr hk)) _ a b ca cb
  intro i j r r' σ σ' _ _ a b sa sb
  obtain ⟨_,fa⟩ := scanOf valid a sa
  obtain ⟨_,fb⟩ := scanOf valid b sb
  exact scanOnce adm valid fa fb

theorem threadArgs : rules.all (fun r => r.actions.all (fun a => a.name != "AFResDOnlyOneThread" ||
    (a.args.isEmpty && !a.persistent))) = true := by
  decide +kernel

theorem threadShape {r : Rule} (hr : r ∈ rules) {act : Fact TheoryTerm} (hact : act ∈ r.actions)
    (hn : act.name = "AFResDOnlyOneThread") (σ : GSubst FV PV) : act.inst E σ = row "AFResDOnlyOneThread" [] := by
  have := List.all_eq_true.mp (List.all_eq_true.mp threadArgs r hr) act hact
  rw [hn] at this
  simp only [bne_self_eq_false,Bool.false_or,Bool.and_eq_true,List.isEmpty_iff,Bool.not_eq_true'] at this
  rcases act with ⟨n,pers,args⟩
  simp only at hn this
  obtain ⟨rfl,rfl⟩ := this
  subst hn
  rfl

include adm valid in
theorem threadOnce {i j : Nat} {r r' : Rule} {σ σ' : GSubst FV PV} (hr : r ∈ rules) (hr' : r' ∈ rules)
    (a : Fired ex i r σ) (b : Fired ex j r' σ')
    (sa : srcW "AFResDOnlyOneThread" r.actions = 1) (sb : srcW "AFResDOnlyOneThread" r'.actions = 1) : i = j := by
  obtain ⟨act,hact,hn⟩ := srcAction sa
  obtain ⟨act',hact',hn'⟩ := srcAction sb
  have once := adm.2 ResDOnlyOneThread.deep (List.getElem_mem (l := T.restrictions) (n := 5) (by decide)) θ0 θ0sorted
  have h1 := (a.firingAt valid).action act hact
  have h2 := (b.firingAt valid).action act' hact'
  rw [threadShape hr hact hn] at h1
  rw [threadShape hr' hact' hn'] at h2
  exact timeEq (once _ _ ⟨h1,h2⟩)

include adm valid in
theorem respCut (k : Nat) (hk : k < 11) {i j : Nat} {r r' : Rule} {σ σ' : GSubst FV PV}
    (a : Fired ex i r σ) (b : Fired ex j r' σ')
    (ca : crossW (respLow k) r.premises r.conclusions = 1) (cb : crossW (respLow k) r'.premises r'.conclusions = 1) :
    i = j := by
  apply cutOnce valid (respLow k) "AFResDOnlyOneThread"
    (List.all_eq_true.mp respBalanced k (List.mem_range.mpr hk)) _ a b ca cb
  intro i j r r' σ σ' hr hr' a b sa sb
  exact threadOnce adm valid hr hr' a b sa sb

end Runs

/-! Columns that stay fixed along a run. -/

section Constancy

def copiesFrom (names : List String) (k : Nat) (r : Rule) : Bool :=
  (r.conclusions ++ r.actions).all (fun f => !names.contains f.name ||
    (f.args[k]?.isSome && r.premises.any (fun p => names.contains p.name && p.args[k]? == f.args[k]?)))

def constantCheck (names : List String) (k : Nat) (isSrc : Rule → Bool) (r : Rule) : Bool :=
  Network.vacuous r || Columns.blocked r || isSrc r || copiesFrom names k r

variable {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)

include valid in
theorem constant (names : List String) (k : Nat) (isSrc : Rule → Bool) (c : Q)
    (check : rules.all (constantCheck names k isSrc) = true)
    (srcVal : ∀ {i r σ}, r ∈ rules → isSrc r = true → Fired ex i r σ →
      ∀ f ∈ r.conclusions ++ r.actions, names.contains f.name = true → (f.inst E σ).args[k]? = some c)
    {i : Nat} {r : Rule} {σ : GSubst FV PV} (fire : Fired ex i r σ) (p : Fact TheoryTerm) (hp : p ∈ r.premises)
    (hn : names.contains p.name = true) : (p.inst E σ).args[k]? = some c := by
  let property (g : GFact FV PV E) : Prop := names.contains g.name = true → g.args[k]? = some c
  have step : ∀ {i r σ}, Fired ex i r σ → r ∈ rules → (∀ p ∈ r.premises, property (p.inst E σ)) →
      ∀ p ∈ r.conclusions ++ r.actions, property (p.inst E σ) := by
    intro i r σ fire hr pre f hf hfn
    have ok := List.all_eq_true.mp check r hr
    simp only [constantCheck,Bool.or_eq_true] at ok
    rcases ok with ((vac | blk) | src) | copy
    · exact (Network.neverFires valid fire vac).elim
    · exact (Columns.neverFires valid fire blk).elim
    · exact srcVal hr src fire f hf hfn
    · have h := List.all_eq_true.mp copy f hf
      simp only [Bool.or_eq_true,Bool.not_eq_true',Bool.and_eq_true] at h
      rcases h with h | ⟨some,h⟩
      · simp [Fact.inst] at hfn; simp [hfn] at h
      · obtain ⟨q,hq,h⟩ := List.any_eq_true.mp h
        simp only [Bool.and_eq_true,beq_iff_eq] at h
        have := pre q hq h.1
        rw [Columns.argInst] at this ⊢
        rw [← h.2]
        exact this
  exact fire.premise_invariant valid property step p hp hn

theorem outputAt {i : Nat} {r r' : Rule} {σ σ' : GSubst FV PV} (a : Fired ex i r σ) (b : Fired ex i r' σ')
    {f : Fact TheoryTerm} (hf : f ∈ r.conclusions ++ r.actions) :
    ∃ g ∈ r'.conclusions ++ r'.actions, g.inst E σ' = f.inst E σ := by
  have same := sameStep a b
  have mem : f.inst E σ ∈ (r.inst E σ).conclusions ++ (r.inst E σ).actions := by
    simp only [Rule.inst,← List.map_append]
    exact List.mem_map_of_mem hf
  rw [same] at mem
  simp only [Rule.inst,← List.map_append] at mem
  obtain ⟨g,hg,eq⟩ := List.mem_map.mp mem
  exact ⟨g,hg,eq⟩

/-- The source rule's outputs in the constant column hold the given variable. -/
theorem sourceValue {r : Rule} {names : List String} {k : Nat} {x : Var}
    (shape : (r.conclusions ++ r.actions).all (fun g => !names.contains g.name || g.args[k]? == some (.var x)) = true)
    {i : Nat} {r' : Rule} {σ ρ : GSubst FV PV} (a : Fired ex i r' σ) (b : Fired ex i r ρ)
    {f : Fact TheoryTerm} (hf : f ∈ r'.conclusions ++ r'.actions) (hn : names.contains f.name = true) :
    (f.inst E σ).args[k]? = some (cls (ρ x)) := by
  obtain ⟨g,hg,eq⟩ := outputAt a b hf
  have h := List.all_eq_true.mp shape g hg
  have gn : g.name = f.name := congrArg (fun f : GFact FV PV E => f.name) eq
  rw [gn,hn] at h
  simp only [Bool.not_true,Bool.false_or,beq_iff_eq] at h
  rw [← eq,argOf h]
  rfl

end Constancy

/-! The constant columns of the two runs. -/

def initStates : List String := initRanks.map (·.1)
def respStates : List String := respRanks.map (·.1)
def initPaired : List String := (initRanks.filter (2 ≤ ·.2)).map (·.1)

theorem initCol0Check : rules.all (constantCheck initStates 0 (fun r => srcW "OneInitOneResD" r.actions == 1)) = true := by
  decide +kernel
theorem initCol6Check : rules.all (constantCheck initPaired 6 (fun r => crossW (initLow 1) r.premises r.conclusions == 1)) = true := by
  decide +kernel
theorem respCol0Check : rules.all (constantCheck respStates 0 (fun r => srcW "AFResDOnlyOneThread" r.actions == 1)) = true := by
  decide +kernel
theorem respCol2Check : rules.all (constantCheck respStates 2 (fun r => srcW "AFResDOnlyOneThread" r.actions == 1)) = true := by
  decide +kernel

section Instances
variable {ex : Exe} (adm : T.IsAdmissibleTrace ex.trace) (valid : ex.Valid T.sig T.protocolAndDeductionRules)

include adm valid in
/-- The initiator's states name the initiator device. -/
theorem initCol0 {j : Nat} {ρ : GSubst FV PV} (f4 : Fired ex j R[4] ρ) {i : Nat} {r : Rule} {σ : GSubst FV PV}
    (fire : Fired ex i r σ) (p : Fact TheoryTerm) (hp : p ∈ r.premises) (hn : initStates.contains p.name = true) :
    (p.inst E σ).args[0]? = some (cls (pv ρ "D")) := by
  apply constant valid initStates 0 _ _ initCol0Check _ fire p hp hn
  intro i r σ _ src fire f hf hfn
  obtain ⟨π,scan⟩ := scanOf valid fire (beq_iff_eq.mp src)
  rw [sourceValue (r := R[12]) (x := ⟨"InitD",.msg⟩) (by decide +kernel) fire scan hf hfn]
  obtain ⟨k,τ,fk,ek⟩ := initDevice valid scan R[12].premises[1] (List.getElem_mem ..) rfl rfl
  obtain rfl := initOnce adm valid fk f4
  have device := sameConclusionAt fk f4 0 (by decide) (by decide)
  have := (colEq ek (argOf (k := 0) (t := .var ⟨"D",.pub⟩) rfl τ) (argOf (k := 0) (t := .var ⟨"InitD",.msg⟩) rfl π)).symm.trans
    (colEq device (argOf (k := 0) (t := .var ⟨"D",.pub⟩) rfl τ) (argOf (k := 0) (t := .var ⟨"D",.pub⟩) rfl ρ))
  exact congrArg some this

include adm valid in
/-- The initiator's states after the response record the responder's capability from it. -/
theorem initCol6 {j : Nat} {ρ : GSubst FV PV} (f17 : Fired ex j R[17] ρ) {i : Nat} {r : Rule} {σ : GSubst FV PV}
    (fire : Fired ex i r σ) (p : Fact TheoryTerm) (hp : p ∈ r.premises) (hn : initPaired.contains p.name = true) :
    (p.inst E σ).args[6]? = some (cls (v ρ "IOCapabilityR")) := by
  apply constant valid initPaired 6 _ _ initCol6Check _ fire p hp hn
  intro i r σ _ src fire f hf hfn
  obtain rfl := initCut adm valid 1 (by decide) fire f17 (beq_iff_eq.mp src) (by decide +kernel)
  exact sourceValue (r := R[17]) (by decide +kernel) fire f17 hf hfn

include adm valid in
theorem respCol0 {j : Nat} {ρ : GSubst FV PV} (f5 : Fired ex j R[5] ρ) {j' : Nat} {π : GSubst FV PV}
    (f14 : Fired ex j' R[14] π) (h14 : R[14] ∈ rules) {i : Nat} {r : Rule} {σ : GSubst FV PV}
    (fire : Fired ex i r σ) (p : Fact TheoryTerm) (hp : p ∈ r.premises) (hn : respStates.contains p.name = true) :
    (p.inst E σ).args[0]? = some (cls (pv ρ "D")) := by
  apply constant valid respStates 0 _ _ respCol0Check _ fire p hp hn
  intro i r σ hr src fire f hf hfn
  obtain rfl := threadOnce adm valid hr h14 fire f14 (beq_iff_eq.mp src) (by decide +kernel)
  rw [sourceValue (r := R[14]) (x := ⟨"ResD",.msg⟩) (by decide +kernel) fire f14 hf hfn]
  obtain ⟨k,τ,fk,ek⟩ := resDevice valid f14 R[14].premises[1] (List.getElem_mem ..) rfl rfl
  obtain rfl := resOnce adm valid fk f5
  have device := sameConclusionAt fk f5 0 (by decide) (by decide)
  have := (colEq ek (argOf (k := 0) (t := .var ⟨"D",.pub⟩) rfl τ) (argOf (k := 0) (t := .var ⟨"ResD",.msg⟩) rfl π)).symm.trans
    (colEq device (argOf (k := 0) (t := .var ⟨"D",.pub⟩) rfl τ) (argOf (k := 0) (t := .var ⟨"D",.pub⟩) rfl ρ))
  exact congrArg some this

include adm valid in
/-- The responder's states record the initiator's capability from the request. -/
theorem respCol2 {j : Nat} {ρ : GSubst FV PV} (f14 : Fired ex j R[14] ρ) (h14 : R[14] ∈ rules)
    {i : Nat} {r : Rule} {σ : GSubst FV PV}
    (fire : Fired ex i r σ) (p : Fact TheoryTerm) (hp : p ∈ r.premises) (hn : respStates.contains p.name = true) :
    (p.inst E σ).args[2]? = some (cls (v ρ "IOCapabilityI")) := by
  apply constant valid respStates 2 _ _ respCol2Check _ fire p hp hn
  intro i r σ hr src fire f hf hfn
  obtain rfl := threadOnce adm valid hr h14 fire f14 (beq_iff_eq.mp src) (by decide +kernel)
  exact sourceValue (r := R[14]) (by decide +kernel) fire f14 hf hfn

end Instances

/-! The shared key column holds the peer's public value raised to the own secret. -/

section Keys

def keyCopied (names : List String) (r : Rule) (f : Fact TheoryTerm) : Bool :=
  r.premises.any (fun q => names.contains q.name && q.args[9]? == f.args[9]? && q.args[10]? == f.args[10]? &&
    q.args[11]? == f.args[11]?)

def keyBuilt (f : Fact TheoryTerm) : Bool :=
  match f.args[9]?,f.args[10]? with
  | some s,some pk => f.args[11]? == some (.app "exp" [pk,s])
  | _,_ => false

def keyCheck (names : List String) (r : Rule) : Bool :=
  Network.vacuous r || Columns.blocked r ||
    (r.conclusions ++ r.actions).all (fun f => !names.contains f.name || keyCopied names r f || keyBuilt f)

def KeyHolds (names : List String) (g : GFact FV PV E) : Prop :=
  names.contains g.name = true → ∃ s pk : M, g.args[9]? = some (cls s) ∧ g.args[10]? = some (cls pk) ∧
    g.args[11]? = some (cls (.app "exp" [pk,s]))

def initKeyed : List String := (initRanks.filter (4 ≤ ·.2)).map (·.1)
def respKeyed : List String := (respRanks.filter (1 ≤ ·.2)).map (·.1)

theorem initKeyCheck : rules.all (keyCheck initKeyed) = true := by decide +kernel
theorem respKeyCheck : rules.all (keyCheck respKeyed) = true := by decide +kernel

variable {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)

include valid in
theorem keyStep (names : List String) (check : rules.all (keyCheck names) = true) {i : Nat} {r : Rule}
    {σ : GSubst FV PV} (fire : Fired ex i r σ) (hr : r ∈ rules) (pre : ∀ p ∈ r.premises, KeyHolds names (p.inst E σ)) :
    ∀ p ∈ r.conclusions ++ r.actions, KeyHolds names (p.inst E σ) := by
  intro f hf hfn
  have ok := List.all_eq_true.mp check r hr
  simp only [keyCheck,Bool.or_eq_true] at ok
  rcases ok with (vac | blk) | good
  · exact (Network.neverFires valid fire vac).elim
  · exact (Columns.neverFires valid fire blk).elim
  have h := List.all_eq_true.mp good f hf
  simp only [Bool.or_eq_true,Bool.not_eq_true'] at h
  rcases h with (h | copy) | built
  · simp [Fact.inst] at hfn; simp [hfn] at h
  · obtain ⟨q,hq,h⟩ := List.any_eq_true.mp copy
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨⟨⟨hn,h9⟩,h10⟩,h11⟩ := h
    obtain ⟨s,pk,a9,a10,a11⟩ := pre q hq hn
    rw [Columns.argInst,h9,← Columns.argInst] at a9
    rw [Columns.argInst,h10,← Columns.argInst] at a10
    rw [Columns.argInst,h11,← Columns.argInst] at a11
    exact ⟨s,pk,a9,a10,a11⟩
  · unfold keyBuilt at built
    split at built
    · rename_i s pk h9 h10
      exact ⟨s.inst σ,pk.inst σ,argOf h9 σ,argOf h10 σ,argOf (beq_iff_eq.mp built) σ⟩
    · contradiction

include valid in
theorem initKey {i : Nat} {r : Rule} {σ : GSubst FV PV} (fire : Fired ex i r σ) (p : Fact TheoryTerm)
    (hp : p ∈ r.premises) : KeyHolds initKeyed (p.inst E σ) :=
  fire.premise_invariant valid (KeyHolds initKeyed) (fun f hr pre => keyStep valid initKeyed initKeyCheck f hr pre) p hp

include valid in
theorem respKey {i : Nat} {r : Rule} {σ : GSubst FV PV} (fire : Fired ex i r σ) (p : Fact TheoryTerm)
    (hp : p ∈ r.premises) : KeyHolds respKeyed (p.inst E σ) :=
  fire.premise_invariant valid (KeyHolds respKeyed) (fun f hr pre => keyStep valid respKeyed respKeyCheck f hr pre) p hp

end Keys

end BLE_SC_JW_NC_PE_OOB.Runs
