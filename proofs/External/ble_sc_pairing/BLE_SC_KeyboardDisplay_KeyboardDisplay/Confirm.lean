import External.ble_sc_pairing.BLE_SC_KeyboardDisplay_KeyboardDisplay.Flow

/-! The initiator's confirmations in numeric comparison. The initiator shows two values and
needs two confirmations from the user. The user confirms a device only after taking a value
that this device showed. A count of these messages over the whole execution shows that some
user step took the initiator's second value, the one that is not a `g2` value. -/

namespace BLE_SC_JW_NC_PE_OOB.Confirm
open Tamarin.Semantics Basics Runs
open scoped Classical

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def tagT (a b c : String) : TheoryTerm := .app "pair" [.pub a,.app "pair" [.pub b,.pub c]]
abbrev tagCT := tagT "Confirm" "User" "Device"
abbrev tagDCT := tagT "DisplayConfirm" "Device" "User"
abbrev tagC : M := pair (lit "Confirm") (pair (lit "User") (lit "Device"))
abbrev tagDC : M := pair (lit "DisplayConfirm") (pair (lit "Device") (lit "User"))

theorem tagCInst (σ : GSubst FV PV) : tagCT.inst σ = tagC := rfl
theorem tagDCInst (σ : GSubst FV PV) : tagDCT.inst σ = tagDC := rfl

def chanNames : List String := ["Out_A","Auth","In_A"]

def G2 (x : Q) : Prop := ∃ a b c e : M, x = cls (.app "g2" [a,b,c,e])

/-- Confirmations to the device `d`, and its `g2` values for the user, in any channel stage. -/
noncomputable def Mk (d : Q) (g : GFact FV PV E) : Bool := decide (chanNames.contains g.name = true ∧ g.persistent = false ∧
  ((g.args[0]? = some (cls tagC) ∧ g.args[2]? = some d) ∨
   (g.args[0]? = some (cls tagDC) ∧ g.args[1]? = some d ∧ ∃ x, g.args[3]? = some x ∧ G2 x)))

/-- Received values of the device `d` that are not `g2` values. -/
noncomputable def Gd (d : Q) (g : GFact FV PV E) : Bool := decide (g.name = "In_A" ∧
  g.args[0]? = some (cls tagDC) ∧ g.args[1]? = some d ∧ ∃ x, g.args[3]? = some x ∧ ¬ G2 x)

theorem tagsDiffer : cls tagC ≠ cls tagDC := fun h => absurd (litInj _ _ (parts h).1) (by decide)

theorem tagOther {l : String} {rest : M} (hl : l ≠ "Confirm") : cls (pair (lit l) rest) ≠ cls tagC :=
  fun h => hl (litInj _ _ (parts h).1)

theorem tagOther' {l : String} {rest : M} (hl : l ≠ "DisplayConfirm") : cls (pair (lit l) rest) ≠ cls tagDC :=
  fun h => hl (litInj _ _ (parts h).1)

section Values
variable (d : Q) (σ : GSubst FV PV) (f : Fact TheoryTerm)

theorem mOff (h : chanNames.contains f.name = false) : Mk d (f.inst E σ) = false := by
  unfold Mk; simp only [decide_eq_false_iff_not]
  rintro ⟨hn,_⟩
  change chanNames.contains f.name = true at hn
  rw [h] at hn; contradiction

theorem gOff (h : f.name ≠ "In_A") : Gd d (f.inst E σ) = false := by
  unfold Gd; simp only [decide_eq_false_iff_not]
  rintro ⟨hn,_⟩
  exact h hn

theorem mOther {l : String} {rest : TheoryTerm} (h0 : f.args[0]? = some (.app "pair" [.pub l,rest]))
    (hl : l ≠ "Confirm") (hl' : l ≠ "DisplayConfirm") : Mk d (f.inst E σ) = false := by
  unfold Mk; simp only [decide_eq_false_iff_not]
  rw [argOf h0 σ]
  rintro ⟨_,_,⟨h,_⟩ | ⟨h,_⟩⟩
  · exact tagOther hl (Option.some.inj h)
  · exact tagOther' hl' (Option.some.inj h)

theorem gOther {l : String} {rest : TheoryTerm} (h0 : f.args[0]? = some (.app "pair" [.pub l,rest]))
    (hl : l ≠ "DisplayConfirm") : Gd d (f.inst E σ) = false := by
  unfold Gd; simp only [decide_eq_false_iff_not]
  rw [argOf h0 σ]
  rintro ⟨_,h,_⟩
  exact tagOther' hl (Option.some.inj h)

theorem mConfirm (hn : chanNames.contains f.name = true) (hp : f.persistent = false)
    (h0 : f.args[0]? = some tagCT) {t : TheoryTerm} (h2 : f.args[2]? = some t) :
    Mk d (f.inst E σ) = decide (cls (t.inst σ) = d) := by
  unfold Mk
  rw [argOf h0 σ,argOf h2 σ,tagCInst]
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨_,_,⟨_,h⟩ | ⟨h,_⟩⟩
    · exact Option.some.inj h
    · exact absurd (Option.some.inj h) tagsDiffer
  · intro h
    exact ⟨hn,hp,.inl ⟨rfl,by rw [h]⟩⟩

theorem mDC (hn : chanNames.contains f.name = true) (hp : f.persistent = false)
    (h0 : f.args[0]? = some tagDCT) {t u : TheoryTerm} (h1 : f.args[1]? = some t) (h3 : f.args[3]? = some u) :
    Mk d (f.inst E σ) = decide (cls (t.inst σ) = d ∧ G2 (cls (u.inst σ))) := by
  unfold Mk
  rw [argOf h0 σ,argOf h1 σ,argOf h3 σ,tagDCInst]
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨_,_,⟨h,_⟩ | ⟨_,h1,x,h3,g⟩⟩
    · exact absurd (Option.some.inj h).symm tagsDiffer
    · obtain rfl := Option.some.inj h3
      exact ⟨Option.some.inj h1,g⟩
  · rintro ⟨h,g⟩
    exact ⟨hn,hp,.inr ⟨rfl,by rw [h],_,rfl,g⟩⟩

theorem gDC (hn : f.name = "In_A")
    (h0 : f.args[0]? = some tagDCT) {t u : TheoryTerm} (h1 : f.args[1]? = some t) (h3 : f.args[3]? = some u) :
    Gd d (f.inst E σ) = decide (cls (t.inst σ) = d ∧ ¬ G2 (cls (u.inst σ))) := by
  unfold Gd
  rw [argOf h0 σ,argOf h1 σ,argOf h3 σ,tagDCInst]
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨_,_,h1,x,h3,g⟩
    obtain rfl := Option.some.inj h3
    exact ⟨Option.some.inj h1,g⟩
  · rintro ⟨h,g⟩
    exact ⟨hn,rfl,by rw [h],_,rfl,g⟩

end Values

theorem mRelay (d : Q) (σ : GSubst FV PV) (a b : Fact TheoryTerm) (ha : chanNames.contains a.name = true)
    (hb : chanNames.contains b.name = true) (pa : a.persistent = false) (pb : b.persistent = false)
    (args : a.args = b.args) : Mk d (a.inst E σ) = Mk d (b.inst E σ) := by
  unfold Mk
  apply decide_eq_decide.mpr
  change (chanNames.contains a.name = true ∧ a.persistent = false ∧ _) ↔
    (chanNames.contains b.name = true ∧ b.persistent = false ∧ _)
  simp only [Fact.inst,args,ha,hb,pa,pb]

theorem g2Is (a b c e : TheoryTerm) (σ : GSubst FV PV) :
    G2 (cls ((Term.app "g2" [a,b,c,e] : TheoryTerm).inst σ)) :=
  ⟨_,_,_,_,by rw [Term.inst_app]; rfl⟩

theorem hNotG2 (x : TheoryTerm) (σ : GSubst FV PV) : ¬ G2 (cls ((Term.app "h" [x] : TheoryTerm).inst σ)) := by
  rintro ⟨a,b,c,e,h⟩
  rw [Term.inst_app] at h
  exact freeHeads (f := "h") (g := "g2") (by decide) (by decide) (by show T.sig.hasSym "h" 1 = true; decide)
    (by show T.sig.hasSym "g2" 4 = true; decide) (by decide) h

/-! Most rules neither send a confirmation or a `g2` value of a device nor leave the initiator's
numeric comparison. -/

def quietTag : Option TheoryTerm → Bool
  | some (.app f [.pub l,_]) => f == "pair" && l != "Confirm" && l != "DisplayConfirm"
  | _ => false

def chanQuiet (f : Fact TheoryTerm) : Bool := !(chanNames.contains f.name) || quietTag f.args[0]?

def crossName {α : Type} (f : Fact α) : Bool :=
  f.name == "NC_State_Init_Displayed" || f.name == "NC_State_Init_ReDisplayed"
def srcName {α : Type} (f : Fact α) : Bool := f.name == "NC_State_Init_Sent_Nonce"

def quiet (r : Rule) : Bool := r.conclusions.all chanQuiet && !(r.premises.any crossName)

def special : List Nat := [0,1,59,60,61,62,64,112,116,117]

theorem quietCheck : ∀ n (h : n < rules.length), special.contains n = false → quiet rules[n] = true := by
  decide +kernel

theorem srcCheck : rules.all (fun r => !(r.premises.any srcName) ||
    crossW (initLow 5) r.premises r.conclusions == 1) = true := by
  decide +kernel

theorem quietSound {f : Fact TheoryTerm} (h : chanQuiet f = true) (d : Q) (σ : GSubst FV PV) :
    Mk d (f.inst E σ) = false := by
  unfold chanQuiet at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact mOff d σ f (by simpa using h)
  · unfold quietTag at h
    split at h
    · rename_i g l rest heq
      simp only [Bool.and_eq_true,bne_iff_ne,ne_eq,beq_iff_eq] at h
      obtain ⟨⟨rfl,h1⟩,h2⟩ := h
      exact mOther d σ f heq h1 h2
    · contradiction

/-! The weights of a step. -/

noncomputable def wProd (d : Q) (g : GroundRuleInstance FV PV E) : Nat := g.conclusions.countP (Mk d)
noncomputable def wCons (d : Q) (g : GroundRuleInstance FV PV E) : Nat :=
  (g.premises.filter (fun f => !f.persistent)).countP (Mk d)
def wCross (g : GroundRuleInstance FV PV E) : Nat := g.premises.countP crossName
def wSrc (g : GroundRuleInstance FV PV E) : Nat := if g.premises.any srcName then 1 else 0
noncomputable def wGood (d : Q) (g : GroundRuleInstance FV PV E) : Nat :=
  (g.premises.filter (fun f => !f.persistent)).countP (Gd d)

noncomputable def prodR (d : Q) (r : Rule) (σ : GSubst FV PV) : Nat := r.conclusions.countP (fun f => Mk d (f.inst E σ))
noncomputable def consR (d : Q) (r : Rule) (σ : GSubst FV PV) : Nat :=
  (r.premises.filter (fun f => !f.persistent)).countP (fun f => Mk d (f.inst E σ))
def crossR (r : Rule) : Nat := r.premises.countP crossName
def srcR (r : Rule) : Nat := if r.premises.any srcName then 1 else 0
noncomputable def goodR (d : Q) (r : Rule) (σ : GSubst FV PV) : Nat :=
  (r.premises.filter (fun f => !f.persistent)).countP (fun f => Gd d (f.inst E σ))

section Inst
variable (d : Q) (r : Rule) (σ : GSubst FV PV)

theorem prodInst : wProd d (r.inst E σ) = prodR d r σ := by
  simp only [wProd,prodR,Rule.inst,List.countP_map]; rfl
theorem consInst : wCons d (r.inst E σ) = consR d r σ := by
  simp only [wCons,consR,Rule.inst,List.filter_map,List.countP_map]; rfl
theorem crossInst : wCross (r.inst E σ) = crossR r := by
  simp only [wCross,crossR,Rule.inst,List.countP_map]; rfl
theorem srcInst : wSrc (r.inst E σ) = srcR r := by
  simp only [wSrc,srcR,Rule.inst,List.any_map]; rfl
theorem goodInst : wGood d (r.inst E σ) = goodR d r σ := by
  simp only [wGood,goodR,Rule.inst,List.filter_map,List.countP_map]; rfl

end Inst

theorem quietBound {r : Rule} (h : quiet r = true) (d : Q) (σ : GSubst FV PV) :
    prodR d r σ + crossR r ≤ consR d r σ + (srcR r + goodR d r σ) := by
  simp only [quiet,Bool.and_eq_true,Bool.not_eq_true',List.any_eq_false,List.all_eq_true] at h
  have p : prodR d r σ = 0 := List.countP_eq_zero.mpr (fun f hf => by simp [quietSound (h.1 f hf) d σ])
  have c : crossR r = 0 := List.countP_eq_zero.mpr (fun f hf => by simp [h.2 f hf])
  omega

theorem ruleMem (n : Nat) (h : n < R.length) : R[n] ∈ rules :=
  List.mem_append_left _ (List.mem_append_left _ (List.getElem_mem h))


/-! The special rules. -/

section Special
variable (d : Q) (σ : GSubst FV PV)

abbrev mv (s : String) : TheoryTerm := .var ⟨s,.msg⟩

theorem bound0 : prodR d R[0] σ + crossR R[0] ≤ consR d R[0] σ + (srcR R[0] + goodR d R[0] σ) := by
  have hc : R[0].conclusions = [R[0].conclusions[0]] := rfl
  have hl : R[0].premises.filter (fun f => !f.persistent) = [R[0].premises[0]] := rfl
  have x : crossR R[0] = 0 := by decide
  unfold prodR consR goodR; rw [x,hc,hl]
  simp only [List.countP_cons,List.countP_nil]
  rw [mRelay d σ R[0].conclusions[0] R[0].premises[0] (by decide) (by decide) rfl rfl rfl]
  omega

theorem bound1 : prodR d R[1] σ + crossR R[1] ≤ consR d R[1] σ + (srcR R[1] + goodR d R[1] σ) := by
  have hc : R[1].conclusions = [R[1].conclusions[0]] := rfl
  have hl : R[1].premises.filter (fun f => !f.persistent) = [R[1].premises[0]] := rfl
  have x : crossR R[1] = 0 := by decide
  unfold prodR consR goodR; rw [x,hc,hl]
  simp only [List.countP_cons,List.countP_nil]
  rw [mRelay d σ R[1].conclusions[0] R[1].premises[0] (by decide) (by decide) rfl rfl rfl]
  omega

theorem bound59 (ne : cls ((mv "ResD").inst σ) ≠ d) :
    prodR d R[59] σ + crossR R[59] ≤ consR d R[59] σ + (srcR R[59] + goodR d R[59] σ) := by
  have hc : R[59].conclusions = [R[59].conclusions[0],R[59].conclusions[1],R[59].conclusions[2]] := rfl
  have x : crossR R[59] = 0 := by decide
  unfold prodR; rw [x,hc]
  simp only [List.countP_cons,List.countP_nil]
  rw [mOff d σ R[59].conclusions[0] (by decide),mOff d σ R[59].conclusions[2] (by decide),
    mDC d σ R[59].conclusions[1] (by decide) rfl rfl (t := mv "ResD") rfl rfl]
  simp [ne]

theorem bound60 : prodR d R[60] σ + crossR R[60] ≤ consR d R[60] σ + (srcR R[60] + goodR d R[60] σ) := by
  have hc : R[60].conclusions = [R[60].conclusions[0],R[60].conclusions[1]] := rfl
  have x : crossR R[60] = 0 := by decide
  have y : srcR R[60] = 1 := by decide
  unfold prodR; rw [x,y,hc]
  simp only [List.countP_cons,List.countP_nil]
  rw [mOff d σ R[60].conclusions[1] (by decide)]
  generalize Mk d (R[60].conclusions[0].inst E σ) = b
  cases b <;> simp <;> omega

theorem bound61 : prodR d R[61] σ + crossR R[61] ≤ consR d R[61] σ + (srcR R[61] + goodR d R[61] σ) := by
  have hc : R[61].conclusions = [R[61].conclusions[0],R[61].conclusions[1]] := rfl
  have x : crossR R[61] = 0 := by decide
  unfold prodR; rw [x,hc]
  simp only [List.countP_cons,List.countP_nil]
  rw [mOff d σ R[61].conclusions[1] (by decide),mDC d σ R[61].conclusions[0] (by decide) rfl rfl rfl rfl]
  simp [hNotG2]

theorem bound62 (eq : cls ((mv "InitD").inst σ) = d) :
    prodR d R[62] σ + crossR R[62] ≤ consR d R[62] σ + (srcR R[62] + goodR d R[62] σ) := by
  have hc : R[62].conclusions = [R[62].conclusions[0],R[62].conclusions[1]] := rfl
  have hl : R[62].premises.filter (fun f => !f.persistent) = [R[62].premises[0],R[62].premises[1]] := rfl
  have x : crossR R[62] = 1 := by decide
  unfold prodR consR; rw [x,hc,hl]
  simp only [List.countP_cons,List.countP_nil]
  rw [mOff d σ R[62].conclusions[1] (by decide),mDC d σ R[62].conclusions[0] (by decide) rfl rfl rfl rfl,
    mOff d σ R[62].premises[0] (by decide),mConfirm d σ R[62].premises[1] (by decide) rfl rfl (t := mv "InitD") rfl]
  simp [hNotG2,eq]

theorem bound64 (eq : cls ((mv "InitD").inst σ) = d) :
    prodR d R[64] σ + crossR R[64] ≤ consR d R[64] σ + (srcR R[64] + goodR d R[64] σ) := by
  have hc : R[64].conclusions = [R[64].conclusions[0]] := rfl
  have hl : R[64].premises.filter (fun f => !f.persistent) = [R[64].premises[0],R[64].premises[1]] := rfl
  have x : crossR R[64] = 1 := by decide
  unfold prodR consR; rw [x,hc,hl]
  simp only [List.countP_cons,List.countP_nil]
  rw [mOff d σ R[64].conclusions[0] (by decide),mOff d σ R[64].premises[0] (by decide),
    mConfirm d σ R[64].premises[1] (by decide) rfl rfl (t := mv "InitD") rfl]
  simp [eq]

theorem bound112 : prodR d R[112] σ + crossR R[112] ≤ consR d R[112] σ + (srcR R[112] + goodR d R[112] σ) := by
  have hc : R[112].conclusions = [R[112].conclusions[0],R[112].conclusions[1]] := rfl
  have hl : R[112].premises.filter (fun f => !f.persistent) = [R[112].premises[2],R[112].premises[3]] := rfl
  have x : crossR R[112] = 0 := by decide
  unfold prodR consR goodR; rw [x,hc,hl]
  simp only [List.countP_cons,List.countP_nil]
  rw [mConfirm d σ R[112].conclusions[0] (by decide) rfl rfl (t := mv "D1") rfl,
    mConfirm d σ R[112].conclusions[1] (by decide) rfl rfl (t := mv "D2") rfl,
    mDC d σ R[112].premises[2] (by decide) rfl rfl (t := mv "D1") (u := mv "m") rfl rfl,
    mDC d σ R[112].premises[3] (by decide) rfl rfl (t := mv "D2") (u := mv "m") rfl rfl,
    gDC d σ R[112].premises[2] rfl rfl (t := mv "D1") (u := mv "m") rfl rfl,
    gDC d σ R[112].premises[3] rfl rfl (t := mv "D2") (u := mv "m") rfl rfl]
  generalize cls ((mv "D1").inst σ) = a
  generalize cls ((mv "D2").inst σ) = b
  generalize G2 (cls ((mv "m").inst σ)) = g
  by_cases ha : a = d <;> by_cases hb : b = d <;> by_cases hg : g <;> simp [ha,hb,hg]

theorem bound116 : prodR d R[116] σ + crossR R[116] ≤ consR d R[116] σ + (srcR R[116] + goodR d R[116] σ) := by
  have hc : R[116].conclusions = [R[116].conclusions[0],R[116].conclusions[1]] := rfl
  have hl : R[116].premises.filter (fun f => !f.persistent) = [R[116].premises[2],R[116].premises[3]] := rfl
  have x : crossR R[116] = 0 := by decide
  unfold prodR consR goodR; rw [x,hc,hl]
  simp only [List.countP_cons,List.countP_nil]
  rw [mOther d σ R[116].conclusions[0] (l := "Input") rfl (by decide) (by decide),
    mConfirm d σ R[116].conclusions[1] (by decide) rfl rfl (t := mv "D2") rfl,
    mOther d σ R[116].premises[2] (l := "AskforInput") rfl (by decide) (by decide),
    mDC d σ R[116].premises[3] (by decide) rfl rfl (t := mv "D2") (u := mv "m") rfl rfl,
    gOther d σ R[116].premises[2] (l := "AskforInput") rfl (by decide),
    gDC d σ R[116].premises[3] rfl rfl (t := mv "D2") (u := mv "m") rfl rfl]
  generalize cls ((mv "D2").inst σ) = b
  generalize G2 (cls ((mv "m").inst σ)) = g
  by_cases hb : b = d <;> by_cases hg : g <;> simp [hb,hg]

theorem bound117 : prodR d R[117] σ + crossR R[117] ≤ consR d R[117] σ + (srcR R[117] + goodR d R[117] σ) := by
  have hc : R[117].conclusions = [R[117].conclusions[0],R[117].conclusions[1]] := rfl
  have hl : R[117].premises.filter (fun f => !f.persistent) = [R[117].premises[2],R[117].premises[3]] := rfl
  have x : crossR R[117] = 0 := by decide
  unfold prodR consR goodR; rw [x,hc,hl]
  simp only [List.countP_cons,List.countP_nil]
  rw [mConfirm d σ R[117].conclusions[0] (by decide) rfl rfl (t := mv "D1") rfl,
    mOther d σ R[117].conclusions[1] (l := "Input") rfl (by decide) (by decide),
    mDC d σ R[117].premises[2] (by decide) rfl rfl (t := mv "D1") (u := mv "m") rfl rfl,
    mOther d σ R[117].premises[3] (l := "AskforInput") rfl (by decide) (by decide),
    gDC d σ R[117].premises[2] rfl rfl (t := mv "D1") (u := mv "m") rfl rfl,
    gOther d σ R[117].premises[3] (l := "AskforInput") rfl (by decide)]
  generalize cls ((mv "D1").inst σ) = a
  generalize G2 (cls ((mv "m").inst σ)) = g
  by_cases ha : a = d <;> by_cases hg : g <;> simp [ha,hg]

end Special

/-! Sums over the execution. -/

theorem sumAdd {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih]; omega

theorem memLe {xs : List Nat} {n : Nat} (h : n ∈ xs) : n ≤ xs.sum := by
  induction xs with
  | nil => cases h
  | cons a xs ih =>
    simp only [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

theorem twoLeSum {α : Type} (w : α → Nat) : ∀ (xs : List α) {a b : Nat} (ha : a < xs.length)
    (hb : b < xs.length), a ≠ b → w xs[a] + w xs[b] ≤ (xs.map w).sum
  | [], _, _, ha, _, _ => by simp at ha
  | x :: xs, a, b, ha, hb, ne => by
    simp only [List.map_cons,List.sum_cons]
    cases a <;> cases b
    · contradiction
    · simp only [List.getElem_cons_zero,List.getElem_cons_succ]
      have := memLe (List.mem_map_of_mem (f := w) (List.getElem_mem (by simpa using hb)))
      omega
    · simp only [List.getElem_cons_zero,List.getElem_cons_succ]
      have := memLe (List.mem_map_of_mem (f := w) (List.getElem_mem (by simpa using ha)))
      omega
    · simp only [List.getElem_cons_succ]
      have := twoLeSum w xs (a := _) (b := _) (by simpa using ha) (by simpa using hb) (by omega)
      omega

theorem existsPos {α : Type} (w : α → Nat) {xs : List α} (h : 0 < (xs.map w).sum) : ∃ x ∈ xs, 0 < w x := by
  apply Classical.byContradiction
  intro none
  have zero : (xs.map w).sum = 0 := by
    apply List.sum_eq_zero_iff_forall_eq_nat.mpr
    intro n hn
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hn
    exact Nat.eq_zero_of_not_pos (fun p => none ⟨x,hx,p⟩)
  omega

section Count
variable {ex : Exe} (adm : T.IsAdmissibleTrace ex.trace) (valid : ex.Valid T.sig T.protocolAndDeductionRules)

include adm valid in
theorem bound {j : Nat} {ρ : GSubst FV PV} (f4 : Fired ex j R[4] ρ) {k : Nat} {r : Rule} {σ : GSubst FV PV}
    (hr : r ∈ rules) (fire : Fired ex k r σ) :
    prodR (cls (pv ρ "D")) r σ + crossR r ≤ consR (cls (pv ρ "D")) r σ + (srcR r + goodR (cls (pv ρ "D")) r σ) := by
  obtain ⟨n,hn,rfl⟩ := List.getElem_of_mem hr
  by_cases hs : special.contains n = true
  · simp only [special,List.contains_cons,List.contains_nil,Bool.or_false,Bool.or_eq_true,beq_iff_eq] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact bound0 _ σ
    · exact bound1 _ σ
    · have f : Fired ex k R[59] σ := fire
      obtain ⟨_,_,f14⟩ := Flow.respAnchor valid f R[59].premises[0] (List.getElem_mem ..) (by decide)
      obtain ⟨_,τ,f5,_⟩ := resDevice valid f14 R[14].premises[1] (List.getElem_mem ..) rfl rfl
      have c := respCol0 adm valid f5 f14 (ruleMem 14 (by decide)) f R[59].premises[0] (List.getElem_mem ..)
        (by decide)
      rw [argOf (t := mv "ResD") rfl σ] at c
      exact bound59 _ σ (fun h => namesDiffer adm valid f4 f5 (h.symm.trans (Option.some.inj c)))
    · exact bound60 _ σ
    · exact bound61 _ σ
    · have f : Fired ex k R[62] σ := fire
      have c := initCol0 adm valid f4 f R[62].premises[0] (List.getElem_mem ..) (by decide)
      rw [argOf (t := mv "InitD") rfl σ] at c
      exact bound62 _ σ (Option.some.inj c)
    · have f : Fired ex k R[64] σ := fire
      have c := initCol0 adm valid f4 f R[64].premises[0] (List.getElem_mem ..) (by decide)
      rw [argOf (t := mv "InitD") rfl σ] at c
      exact bound64 _ σ (Option.some.inj c)
    · exact bound112 _ σ
    · exact bound116 _ σ
    · exact bound117 _ σ
  · exact quietBound (quietCheck n hn (by simpa using hs)) _ σ

include adm valid in
/-- If the initiator took both confirmations of numeric comparison, some step took a value of
the initiator that is not a `g2` value. -/
theorem confirmed {j : Nat} {ρ : GSubst FV PV} (f4 : Fired ex j R[4] ρ) {a b : Nat} {σa σb : GSubst FV PV}
    (f62 : Fired ex a R[62] σa) (f64 : Fired ex b R[64] σb) :
    ∃ k r σ, r ∈ rules ∧ Fired ex k r σ ∧ ∃ p ∈ r.premises, p.persistent = false ∧
      Gd (cls (pv ρ "D")) (p.inst E σ) = true := by
  let d := cls (pv ρ "D")
  have local_ (step) (hs : step ∈ ex.seq) :
      wProd d step.1 + wCross step.1 ≤ wCons d step.1 + (wSrc step.1 + wGood d step.1) := by
    obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hs
    obtain ⟨r,hr,σ,f⟩ := stepFired valid hk
    rw [f.same,prodInst,crossInst,consInst,srcInst,goodInst]
    exact bound adm valid f4 hr f
  have total := LinearBudget.sum_balance ex.seq (fun s => wProd d s.1) (fun s => wCross s.1)
    (fun s => wCons d s.1) (fun s => wSrc s.1 + wGood d s.1) local_
  rw [sumAdd ex.seq (fun s => wSrc s.1) (fun s => wGood d s.1)] at total
  have spent : (ex.seq.map (fun s => wCons d s.1)).sum ≤ (ex.seq.map (fun s => wProd d s.1)).sum :=
    ex.marked_consumption valid (Mk d)
  have once : (ex.seq.map (fun s => wSrc s.1)).sum ≤ 1 := by
    apply LinearBudget.sum_bound_of_unique_index
    · intro s _
      simp only [wSrc]
      split <;> omega
    · intro k l hk hl pk pl
      obtain ⟨r,hr,σ,f⟩ := stepFired valid hk
      obtain ⟨r',hr',σ',f'⟩ := stepFired valid hl
      simp only [f.same,f'.same,srcInst,srcR] at pk pl
      have ck := List.all_eq_true.mp srcCheck r hr
      have cl := List.all_eq_true.mp srcCheck r' hr'
      split at pk <;> split at pl <;> simp_all only [Bool.not_true,Bool.false_or,beq_iff_eq] <;>
        first | omega | exact initCut adm valid 5 (by decide) f f' ck cl
  have two : 2 ≤ (ex.seq.map (fun s => wCross s.1)).sum := by
    have ne : a ≠ b := by
      rintro rfl
      exact apart f62 f64 (by decide)
    have := twoLeSum (fun s => wCross s.1) ex.seq f62.within f64.within ne
    simp only [f62.same,f64.same,crossInst] at this
    have c62 : crossR R[62] = 1 := by decide
    have c64 : crossR R[64] = 1 := by decide
    omega
  have pos : 0 < (ex.seq.map (fun s => wGood d s.1)).sum := by omega
  obtain ⟨s,hs,gs⟩ := existsPos _ pos
  obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hs
  obtain ⟨r,hr,σ,f⟩ := stepFired valid hk
  simp only [f.same,goodInst,goodR] at gs
  obtain ⟨p,hp,g⟩ := List.countP_pos_iff.mp gs
  obtain ⟨hp,lin⟩ := List.mem_filter.mp hp
  exact ⟨k,r,σ,hr,f,p,hp,by simpa using lin,g⟩

end Count

end BLE_SC_JW_NC_PE_OOB.Confirm
