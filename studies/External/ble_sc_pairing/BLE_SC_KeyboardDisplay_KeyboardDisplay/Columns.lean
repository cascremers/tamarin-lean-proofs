import External.ble_sc_pairing.BLE_SC_KeyboardDisplay_KeyboardDisplay.Network

/-! Literal columns. Some columns of the devices' facts only hold particular constants: the
capability that a device has recorded for its peer once it has chosen a pairing method, the
out-of-band capability `<'0','0'>` of every device, and the device's own MITM flag `'1'` until
the pairing method is chosen. The out-of-band facts never occur. -/

namespace BLE_SC_JW_NC_PE_OOB.Columns
open Tamarin.Semantics Basics

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

/-- A constant, or a pair of constants. -/
inductive Lit
  | one (c : String)
  | two (a b : String)
  deriving DecidableEq

def Lit.term : Lit → TheoryTerm
  | .one c => .pub c
  | .two a b => .app "pair" [.pub a,.pub b]

def Lit.val : Lit → M
  | .one c => lit c
  | .two a b => pair (lit a) (lit b)

theorem Lit.inst (l : Lit) (σ : GSubst FV PV) : l.term.inst σ = l.val := by
  cases l <;> rfl

def nc := [Lit.one "DisplayYesNo",.one "KeyboardDisplay"]

/-- The allowed values of a column. An empty list means that the fact never occurs. -/
def litCols : List (String × Nat × List Lit) :=
  [("NC_State_Init_Sent_Nonce",6,nc),("NC_State_Init_Displayed",6,nc),("NC_State_Init_ReDisplayed",6,nc),
   ("PE_InitDDisplayed1",6,[.one "KeyboardOnly"]),("PE_InitDWaitInput1",6,[.one "DisplayOnly"]),
   ("PE_InitDWaitInput2",6,[.one "DisplayOnly"]),
   ("NC_State_Res_Sent_Commitment",2,nc),("NC_State_Res_Displayed",2,nc),("NC_State_Res_ReDisplayed",2,nc),
   ("PE_ResDDisplayed1",2,[.one "KeyboardOnly"]),("PE_ResDWaitInput1",2,[.one "DisplayOnly"]),
   ("PE_ResDWaitInput2",2,[.one "DisplayOnly"]),
   ("Device",3,[.two "0" "0"]),
   ("Device",4,[.one "1"]),("State_Scaned",3,[.one "1"]),("InitDReqPairing",4,[.one "1"]),
   ("InitDStartPairing",4,[.one "1"]),("InitDSentDH",4,[.one "1"]),("InitDDHKey",4,[.one "1"]),
   ("ResDStartPairing",8,[.one "1"]),("ResDDHKey",8,[.one "1"]),
   ("Out_OOB",0,[]),("OOB",0,[]),("In_OOB",0,[]),("State_InitD_SentOOBInfo",0,[]),
   ("State_ResD_SentOOBInfo",0,[]),("State_InitD_RevOOBInfo",0,[]),("State_ResD_RevOOBInfo",0,[]),
   ("State_InitD_InjectSecret",0,[]),("State_ResD_InjectSecret",0,[]),("OOB_InitDSentNonce",0,[])]

def Holds (f : GFact FV PV E) : Prop :=
  ∀ e ∈ litCols, e.1 = f.name → ∃ x, f.args[e.2.1]? = some x ∧ ∃ l ∈ e.2.2, x = cls l.val

/-! The check. -/

def copied (r : Rule) (t : TheoryTerm) (A : List Lit) : Bool :=
  r.premises.any (fun p => litCols.any (fun e => p.name == e.1 && p.args[e.2.1]? == some t &&
    e.2.2.all (A.contains ·)))

def conclusionOK (r : Rule) (f : Fact TheoryTerm) : Bool :=
  litCols.all (fun e => f.name != e.1 || match f.args[e.2.1]? with
    | some t => e.2.2.any (fun l => t == l.term) || copied r t e.2.2
    | none => false)

def clashPub (t : TheoryTerm) (c : String) : Bool :=
  match t with
  | .pub d => d != c
  | _ => false

def clash (t : TheoryTerm) (l : Lit) : Bool :=
  match t,l with
  | .pub d,.one c => d != c
  | .pub _,.two _ _ => true
  | .app f [_,_],.one _ => f == "pair"
  | .app f [a,b],.two c d => f == "pair" && (clashPub a c || clashPub b d)
  | _,_ => false

def blocked (r : Rule) : Bool :=
  r.premises.any (fun p => litCols.any (fun e => p.name == e.1 && match p.args[e.2.1]? with
    | some t => e.2.2.all (clash t)
    | none => true))

def ruleOK (r : Rule) : Bool :=
  Network.vacuous r || blocked r || (r.conclusions ++ r.actions).all (conclusionOK r)

theorem checked : rules.all ruleOK = true := by decide +kernel

/-! Soundness. -/

theorem pairSym (x y : M) : T.sig.hasSym "pair" [x,y].length = true := by
  show T.sig.hasSym "pair" 2 = true
  decide

theorem pubNotPair (c a b : String) : cls (lit c) ≠ cls (pair (lit a) (lit b)) :=
  pubNe _ (by decide) _ (pairSym _ _)

theorem clashPubSound {t : TheoryTerm} {c : String} (h : clashPub t c = true) (σ : GSubst FV PV) :
    cls (t.inst σ) ≠ cls (lit c) := by
  unfold clashPub at h
  split at h
  · rename_i d
    intro eq
    have := litInj d c eq
    simp [this] at h
  · contradiction

theorem clashSound {t : TheoryTerm} {l : Lit} (h : clash t l = true) (σ : GSubst FV PV) :
    cls (t.inst σ) ≠ cls l.val := by
  unfold clash at h
  split at h
  · rename_i d c
    intro eq
    have := litInj d c eq
    simp [this] at h
  · exact pubNotPair _ _ _
  · rename_i f a b c
    obtain rfl := beq_iff_eq.mp h
    intro eq
    exact pubNe (PubConst.const c) (f := "pair") (by decide) [a.inst σ,b.inst σ] (pairSym _ _) eq.symm
  · rename_i f a b c d
    simp only [Bool.and_eq_true,Bool.or_eq_true] at h
    obtain ⟨hf,hc⟩ := h
    obtain rfl := beq_iff_eq.mp hf
    intro eq
    have both := parts (a := a.inst σ) (b := b.inst σ) eq
    rcases hc with hc | hc
    · exact clashPubSound hc σ both.1
    · exact clashPubSound hc σ both.2
  · contradiction

theorem argInst (p : Fact TheoryTerm) (σ : GSubst FV PV) (k : Nat) :
    (p.inst E σ).args[k]? = (p.args[k]?).map (fun t => cls (t.inst σ)) := by
  simp [Fact.inst,List.getElem?_map]

section Invariant
variable {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)

include valid in
theorem step {i : Nat} {r : Rule} {σ : GSubst FV PV} (fire : Execution.Fired T ex i r σ) (hr : r ∈ rules)
    (pre : ∀ p ∈ r.premises, Holds (p.inst E σ)) : ∀ p ∈ r.conclusions ++ r.actions, Holds (p.inst E σ) := by
  have ok := List.all_eq_true.mp checked r hr
  simp only [ruleOK,Bool.or_eq_true] at ok
  rcases ok with (vac | blk) | good
  · exact (Network.neverFires valid fire vac).elim
  · exfalso
    obtain ⟨p,hp,h⟩ := List.any_eq_true.mp blk
    obtain ⟨e,he,h⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨hname,h⟩ := h
    obtain ⟨x,hx,l,hl,rfl⟩ := pre p hp e he hname.symm
    rw [argInst] at hx
    split at h
    · rename_i t ht
      rw [ht] at hx
      exact clashSound (List.all_eq_true.mp h l hl) σ (Option.some.inj hx)
    · rename_i ht
      rw [ht] at hx
      contradiction
  · intro f hf e he hname
    have ce := List.all_eq_true.mp (List.all_eq_true.mp good f hf) e he
    rw [Bool.or_eq_true,bne_iff_ne,ne_eq] at ce
    rcases ce with ce | ce
    · exact (ce hname.symm).elim
    rw [argInst]
    split at ce
    · rename_i t ht
      rw [ht]
      refine ⟨_,rfl,?_⟩
      rcases Bool.or_eq_true_iff.mp ce with lit | copy
      · obtain ⟨l,hl,eq⟩ := List.any_eq_true.mp lit
        obtain rfl := beq_iff_eq.mp eq
        exact ⟨l,hl,by show cls (l.term.inst σ) = _; rw [Lit.inst]⟩
      · obtain ⟨p,hp,h⟩ := List.any_eq_true.mp copy
        obtain ⟨e',he',h⟩ := List.any_eq_true.mp h
        simp only [Bool.and_eq_true,beq_iff_eq] at h
        obtain ⟨⟨hname',hcol⟩,sub⟩ := h
        obtain ⟨x,hx,l,hl,rfl⟩ := pre p hp e' he' hname'.symm
        rw [argInst,hcol] at hx
        refine ⟨l,List.contains_iff_mem.mp (List.all_eq_true.mp sub l hl),?_⟩
        exact Option.some.inj hx
    · contradiction

include valid in
theorem premise {i : Nat} {r : Rule} {σ : GSubst FV PV} (fire : Execution.Fired T ex i r σ)
    (p : Fact TheoryTerm) (hp : p ∈ r.premises) : Holds (p.inst E σ) :=
  fire.premise_invariant valid Holds (step valid) p hp

include valid in
/-- The value of a literal column in a premise. -/
theorem value {i : Nat} {r : Rule} {σ : GSubst FV PV} (fire : Execution.Fired T ex i r σ)
    (p : Fact TheoryTerm) (hp : p ∈ r.premises) {e : String × Nat × List Lit} (he : e ∈ litCols)
    (hname : e.1 = p.name) {t : TheoryTerm} (ht : p.args[e.2.1]? = some t) :
    ∃ l ∈ e.2.2, cls (t.inst σ) = cls l.val := by
  obtain ⟨x,hx,l,hl,rfl⟩ := premise valid fire p hp e he hname
  rw [argInst,ht] at hx
  exact ⟨l,hl,Option.some.inj hx⟩

include valid in
/-- A rule with a premise that cannot hold never fires. -/
theorem neverFires {i : Nat} {r : Rule} {σ : GSubst FV PV} (fire : Execution.Fired T ex i r σ)
    (blk : blocked r = true) : False := by
  obtain ⟨p,hp,h⟩ := List.any_eq_true.mp blk
  obtain ⟨e,he,h⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨hname,h⟩ := h
  obtain ⟨x,hx,l,hl,rfl⟩ := premise valid fire p hp e he hname.symm
  rw [argInst] at hx
  split at h
  · rename_i t ht
    rw [ht] at hx
    exact clashSound (List.all_eq_true.mp h l hl) σ (Option.some.inj hx)
  · rename_i ht
    rw [ht] at hx
    contradiction

end Invariant

end BLE_SC_JW_NC_PE_OOB.Columns
