import External.ble_sc_pairing.BLE_SC_KeyboardDisplay_KeyboardDisplay.Basics

/-! What the network adversary can know. We interpret messages in a model that keeps
two bits at each pair projection: whether a value carries a passkey that the initiator
displays (`PE_InitDDisplayed1` allocates it), and whether it is the capability
`'KeyboardDisplay'`. Every protocol output is public in the model. A MAC `f6` whose
capability argument is not `'KeyboardDisplay'` is public only if its passkey argument is.
The same invariant records that the capability columns of the devices' states are
`'KeyboardDisplay'`, so rules that expect another own capability never fire. -/

namespace BLE_SC_JW_NC_PE_OOB.Network
open Tamarin.Semantics Basics
open scoped Classical

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

abbrev Sample := Bool × Bool
abbrev View := List Bool → Sample

def zero : View := fun _ => (false,false)
def nameView (c : PV) : View := fun _ => (false,decide (c = "KeyboardDisplay".toUTF8))
def atom (b : Bool) : View := fun _ => (b,false)
def pairV (x y : View) : View
  | [] => zero []
  | false :: p => x p
  | true :: p => y p
def mulV (x y : View) : View := fun p => (xor (x p).1 (y p).1,xor (x p).2 (y p).2)
def marked (x : View) : Bool := (x []).1
def kdOf (x : View) : Bool := (x []).2

def operation (f : FunctionSymbolName) (xs : List View) : View :=
  match f.text,xs with
  | "pair",[a,b] => pairV a b
  | "fst",[a] => fun p => a (false :: p)
  | "snd",[a] => fun p => a (true :: p)
  | "exp",[a,_] => a
  | "mult",[a,b] => mulV a b
  | "inv",[a] => a
  | "senc",[m,_] => m
  | "sdec",[c,_] => c
  | "f6",[_,_,_,a4,a5,_,_] => if kdOf a5 then zero else atom (marked a4)
  | _,_ => zero

def model (sel : FV → Bool) : EquationModel FV PV View := ⟨fun n => atom (sel n),nameView,operation⟩

theorem mulZero (x : View) : mulV x zero = x := by
  funext p; simp [mulV,zero]

theorem mulSelf (x : View) : mulV x x = zero := by
  funext p; simp [mulV,zero]

theorem mulAssoc (x y z : View) : mulV x (mulV y z) = mulV (mulV x y) z := by
  funext p; simp [mulV]

theorem mulComm (x y : View) : mulV x y = mulV y x := by
  funext p; simp [mulV,Bool.xor_comm]

theorem mulCancelRight (x y : View) : mulV (mulV x y) y = x := by
  funext p; simp [mulV]

theorem mulCancelLeft (x y : View) : mulV x (mulV x y) = y := by
  funext p; simp [mulV]

theorem mulCancelMiddle (x y z : View) : mulV (mulV x y) (mulV y z) = mulV x z := by
  funext p; simp only [mulV]; congr 1 <;> cases (x p).1 <;> cases (x p).2 <;> cases (y p).1 <;> cases (y p).2 <;> simp

theorem respects (sel : FV → Bool) : (model sel).Respects E := by
  intro e he σ
  change e ∈ [E[0],E[1],E[2]] ++ dhBasis at he
  simp only [dhBasis, acEqs, dhIdentities, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_assoc] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · rfl
  · rfl
  · exact mulAssoc _ _ _
  · exact mulComm _ _
  · rfl
  · rfl
  · exact mulZero _
  · exact mulSelf _
  · rfl

noncomputable def selected (ex : Exe) (n : FV) : Bool :=
  decide (Execution.AllocatedWith ex "PE_InitDDisplayed1" (cls (.fresh n)))

noncomputable abbrev view (ex : Exe) := (model (selected ex)).onClass (respects (selected ex))

def Public (x : View) : Prop := ∀ p, (x p).1 = false
def KD (x : View) : Prop := kdOf x = true

theorem zeroPublic : Public zero := fun _ => rfl
theorem namePublic (c : PV) : Public (nameView c) := fun _ => rfl
theorem atomPublic : Public (atom false) := fun _ => rfl
theorem pairPublic {x y : View} (hx : Public x) (hy : Public y) : Public (pairV x y) := by
  rintro (_ | ⟨b,p⟩)
  · rfl
  · cases b
    · exact hx p
    · exact hy p

/-- A symbol whose value never carries the passkey. -/
def opaqueSym (s : String) : Bool :=
  s == "f4" || s == "g2" || s == "h" || s == "f5" || s == "resize" || s == "one" || s == "DH_neutral"

theorem opaqueZero (f : FunctionSymbolName) (xs : List View) (h : opaqueSym f.text = true) :
    operation f xs = zero := by
  unfold operation
  split <;> first | rfl | (rename_i heq; simp [opaqueSym,heq] at h)

theorem allPublic (f : FunctionSymbolName) (xs : List View) (all : ∀ x ∈ xs, Public x) :
    Public (operation f xs) := by
  unfold operation
  split
  · exact pairPublic (all _ (by simp)) (all _ (by simp))
  · exact fun p => all _ (by simp) (false :: p)
  · exact fun p => all _ (by simp) (true :: p)
  · exact all _ (by simp)
  · rename_i a b _
    intro p
    simp [mulV,all a (by simp) p,all b (by simp) p]
  · exact all _ (by simp)
  · exact all _ (by simp)
  · exact all _ (by simp)
  · split
    · exact zeroPublic
    · intro p
      exact all _ (by simp) []
  · exact zeroPublic

theorem expPublic (f : FunctionSymbolName) (xs : List View) (hf : f.text = "exp")
    (head : ∀ x ∈ xs.head?, Public x) : Public (operation f xs) := by
  unfold operation
  split <;> (try simp_all) <;> first | exact zeroPublic | skip
  all_goals (try (rename_i heq; simp [heq] at hf))
  all_goals (try exact head _ rfl)

theorem f6Public (f : FunctionSymbolName) (xs : List View) (hf : f.text = "f6") (d : View)
    (kd : kdOf (xs.getD 4 d) = true) : Public (operation f xs) := by
  unfold operation
  split <;> (try (rename_i heq; simp [heq] at hf)) <;> first | exact zeroPublic | skip
  rename_i a5 _ _
  simp only [List.getD_cons_succ,List.getD_cons_zero] at kd
  simp [kd,zeroPublic]

/-! The columns that the invariant constrains. -/

def initStates : List String := ["State_Scaned","InitDReqPairing","InitDStartPairing","InitDSentDH","InitDDHKey",
  "JW_State_Init_Sent_Nonce","JW_State_Init_Checked","NC_State_Init_Sent_Nonce","NC_State_Init_Displayed",
  "NC_State_Init_ReDisplayed","PE_InitDDisplayed1","PE_InitDWaitInput1","PE_InitDInjectSecret",
  "PE_InitDSentCommitment","PE_InitDSentNonce","State_InitDChecked1","PE_InitDWaitInput2",
  "State_InitD_InjectSecret","OOB_InitDSentNonce","State_Init_OK","InitDSentEa","State_InitDAuthSta2_End",
  "State_InitDDistributedBoth"]

def respStates : List String := ["ResDStartPairing","ResDDHKey","JW_State_Res_Sent_Commitment",
  "JW_State_Res_Checked","NC_State_Res_Sent_Commitment","NC_State_Res_Displayed","NC_State_Res_ReDisplayed",
  "PE_ResDDisplayed1","PE_ResDWaitInput1","PE_ResDInjectSecret","PE_ResDSentCommitment","State_ResDChecked1",
  "PE_ResDWaitInput2","State_ResD_InjectSecret","State_Res_OK","State_ResDAuthSta2_End","State_ResDDistributed",
  "State_ResDDistributedBoth"]

/-- All state columns except 12 and 13, which hold the passkeys. -/
def stateCols : List Nat := (List.range 24).filter (fun n => n != 12 && n != 13)
def pubCols : Exposure.Columns := [("In",[0]),("K",[0]),("Out",[0]),("Device",[0,1,2,3,4,5,6])] ++
  (initStates ++ respStates).map (·,stateCols)
def kdCols : Exposure.Columns := ("Device",[2]) :: initStates.map (·,[2]) ++ respStates.map (·,[6])

def safe (ex : Exe) (f : GFact FV PV E) : Prop :=
  (∀ x ∈ Exposure.select pubCols f, Public (view ex x)) ∧ (∀ x ∈ Exposure.select kdCols f, KD (view ex x))

/-! A syntactic check of each rule against the invariant. -/

/- The parts of a term that a pattern match exposes: pair components and the payload of an
encryption. -/
mutual
def reach : TheoryTerm → List TheoryTerm
  | .fresh e => nomatch e
  | .pub c => [.pub c]
  | .var x => [.var x]
  | .app f args => .app f args ::
    (if f.text = "pair" then reachPair args else if f.text = "senc" then reachSenc args else [])
def reachPair : List TheoryTerm → List TheoryTerm
  | [a,b] => reach a ++ reach b
  | _ => []
def reachSenc : List TheoryTerm → List TheoryTerm
  | [a,_] => reach a
  | _ => []
end

def knownPub (r : Rule) : List TheoryTerm := (r.premises.flatMap (Exposure.select pubCols)).flatMap reach
def knownKd (r : Rule) : List TheoryTerm := r.premises.flatMap (Exposure.select kdCols)

def kdTerm (r : Rule) (t : TheoryTerm) : Bool := t == .pub "KeyboardDisplay" || (knownKd r).contains t

def freshOK (r : Rule) (x : Var) : Bool :=
  x.sort == .fresh && !(r.conclusions.any (·.name == "PE_InitDDisplayed1")) &&
    r.premises.any (fun p => p.name == "Fr" && !p.persistent && p.args == [.var x])

def varOK (r : Rule) (x : Var) : Bool := (knownPub r).contains (.var x) || x.sort == .pub || freshOK r x

mutual
def pubOK (r : Rule) : TheoryTerm → Bool
  | .fresh e => nomatch e
  | .pub _ => true
  | .var x => varOK r x
  | .app f args =>
    if opaqueSym f.text then true
    else if f.text = "exp" then pubOKHead r args
    else if f.text = "f6" then kdTerm r (args.getD 4 (.pub "")) || pubOKAll r args
    else pubOKAll r args
def pubOKAll (r : Rule) : List TheoryTerm → Bool
  | [] => true
  | t :: ts => pubOK r t && pubOKAll r ts
def pubOKHead (r : Rule) : List TheoryTerm → Bool
  | [] => true
  | t :: _ => pubOK r t
end

def vacuous (r : Rule) : Bool :=
  (knownKd r).any (fun t => match t with | .pub c => c != "KeyboardDisplay" | _ => false)

def ruleOK (r : Rule) : Bool :=
  vacuous r || (((r.conclusions ++ r.actions).flatMap (Exposure.select pubCols)).all (pubOK r) &&
    ((r.conclusions ++ r.actions).flatMap (Exposure.select kdCols)).all (kdTerm r))

theorem checked : rules.all ruleOK = true := by decide +kernel

/-! Soundness of the check. -/

section Soundness
variable {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i : Nat} {r : Rule} {σ : GSubst FV PV}
  (fire : Execution.Fired T ex i r σ) (pre : ∀ p ∈ r.premises, safe ex (p.inst E σ))

theorem viewApp (f : FunctionSymbolName) (args : List TheoryTerm) :
    view ex (cls ((Term.app f args : TheoryTerm).inst σ)) = operation f (args.map (fun a => view ex (cls (a.inst σ)))) := by
  rw [Term.inst_app]
  change operation f ((model (selected ex)).evalList (args.map (Term.inst σ))) = _
  rw [EquationModel.evalList_eq_map,List.map_map]
  rfl

theorem pairOp (f : FunctionSymbolName) (hf : f.text = "pair") (a b : View) : operation f [a,b] = pairV a b := by
  unfold operation; rw [hf]; rfl

theorem sencOp (f : FunctionSymbolName) (hf : f.text = "senc") (a b : View) : operation f [a,b] = a := by
  unfold operation; rw [hf]; rfl

mutual
theorem reachSound : (s : TheoryTerm) → Public (view ex (cls (s.inst σ))) →
    ∀ t ∈ reach s, Public (view ex (cls (t.inst σ)))
  | .fresh e, _ => nomatch e
  | .pub _, hs => by intro t h; simp only [reach,List.mem_singleton] at h; subst h; exact hs
  | .var _, hs => by intro t h; simp only [reach,List.mem_singleton] at h; subst h; exact hs
  | .app f args, hs => by
    intro t h
    simp only [reach,List.mem_cons] at h
    rcases h with rfl | h
    · exact hs
    · rw [viewApp] at hs
      split at h
      · rename_i hf
        exact reachPairSound f args hf hs t h
      · split at h
        · rename_i _ hf
          exact reachSencSound f args hf hs t h
        · simp at h
theorem reachPairSound (f : FunctionSymbolName) : (args : List TheoryTerm) → f.text = "pair" →
    Public (operation f (args.map (fun a => view ex (cls (a.inst σ))))) →
    ∀ t ∈ reachPair args, Public (view ex (cls (t.inst σ)))
  | [a,b], hf, hs => by
    intro t h
    simp only [reachPair,List.mem_append] at h
    simp only [List.map_cons,List.map_nil,pairOp f hf] at hs
    rcases h with h | h
    · exact reachSound a (fun p => hs (false :: p)) t h
    · exact reachSound b (fun p => hs (true :: p)) t h
  | [], _, _ => by intro t h; simp [reachPair] at h
  | [_], _, _ => by intro t h; simp [reachPair] at h
  | _ :: _ :: _ :: _, _, _ => by intro t h; simp [reachPair] at h
theorem reachSencSound (f : FunctionSymbolName) : (args : List TheoryTerm) → f.text = "senc" →
    Public (operation f (args.map (fun a => view ex (cls (a.inst σ))))) →
    ∀ t ∈ reachSenc args, Public (view ex (cls (t.inst σ)))
  | [a,_], hf, hs => by
    intro t h
    simp only [reachSenc] at h
    simp only [List.map_cons,List.map_nil,sencOp f hf] at hs
    exact reachSound a hs t h
  | [], _, _ => by intro t h; simp [reachSenc] at h
  | [_], _, _ => by intro t h; simp [reachSenc] at h
  | _ :: _ :: _ :: _, _, _ => by intro t h; simp [reachSenc] at h
end

include pre in
theorem knownPubSound {t : TheoryTerm} (h : t ∈ knownPub r) : Public (view ex (cls (t.inst σ))) := by
  obtain ⟨s,hs,mem⟩ := List.mem_flatMap.mp h
  obtain ⟨p,hp,sel⟩ := List.mem_flatMap.mp hs
  apply reachSound s _ t mem
  apply (pre p hp).1
  rw [Exposure.select_inst]
  exact List.mem_map_of_mem sel

include pre in
theorem knownKdSound {t : TheoryTerm} (h : t ∈ knownKd r) : KD (view ex (cls (t.inst σ))) := by
  obtain ⟨p,hp,mem⟩ := List.mem_flatMap.mp h
  apply (pre p hp).2
  rw [Exposure.select_inst]
  exact List.mem_map_of_mem mem

include pre in
theorem kdTermSound {t : TheoryTerm} (h : kdTerm r t = true) : KD (view ex (cls (t.inst σ))) := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · obtain rfl := beq_iff_eq.mp h
    change decide (PubConst.const "KeyboardDisplay" = "KeyboardDisplay".toUTF8) = true
    exact decide_eq_true rfl
  · exact knownKdSound pre (List.contains_iff_mem.mp h)

include valid fire pre in
theorem varSound {x : Var} (h : varOK r x = true) : Public (view ex (cls (σ x))) := by
  simp only [varOK,Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact knownPubSound pre (t := .var x) (List.contains_iff_mem.mp h)
  · obtain ⟨c,value⟩ := (beq_iff_eq.mp h) ▸ fire.sorted x
    rw [value]
    exact namePublic _
  · simp only [freshOK,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq,List.any_eq_false,List.any_eq_true] at h
    obtain ⟨⟨sort,other⟩,p,hp,⟨hname,hpers⟩,hargs⟩ := h
    obtain ⟨n,value⟩ := sort ▸ fire.sorted x
    have actual : row "Fr" [cls (σ x)] ∈ (r.inst E σ).premises := by
      have := List.mem_map_of_mem (f := Fact.inst E σ) hp
      rcases p with ⟨pn,pp,pa⟩
      simp only at hname hargs hpers
      subst hname hargs hpers
      exact this
    rw [value] at actual ⊢
    have unsel : selected ex n = false := by
      apply decide_eq_false
      intro allocated
      obtain ⟨c,hc,cn⟩ := (fire.allocatedWith_iff valid clean actual _).mp allocated
      exact other c hc cn
    change Public (atom (selected ex n))
    rw [unsel]
    exact atomPublic

theorem getDMap {α β : Type} (g : α → β) (d : α) : (l : List α) → (n : Nat) → (l.map g).getD n (g d) = g (l.getD n d)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, n+1 => getDMap g d l n

section Terms

mutual
theorem pubOKSound (valid : ex.Valid T.sig T.protocolAndDeductionRules) (fire : Execution.Fired T ex i r σ)
    (pre : ∀ p ∈ r.premises, safe ex (p.inst E σ)) :
    (t : TheoryTerm) → pubOK r t = true → Public (view ex (cls (t.inst σ)))
  | .fresh e, _ => nomatch e
  | .pub c, _ => namePublic _
  | .var _, h => varSound valid fire pre h
  | .app f args, h => by
    rw [viewApp]
    simp only [pubOK] at h
    split at h
    · rename_i ho
      rw [opaqueZero f _ ho]
      exact zeroPublic
    · split at h
      · rename_i _ he
        exact expPublic f _ he (pubOKHeadSound valid fire pre args h)
      · split at h
        · rename_i _ _ h6
          rcases Bool.or_eq_true_iff.mp h with k | a
          · apply f6Public f _ h6 (view ex (cls ((Term.pub "" : TheoryTerm).inst σ)))
            rw [getDMap]
            exact kdTermSound pre k
          · exact allPublic f _ (pubOKAllSound valid fire pre args a)
        · exact allPublic f _ (pubOKAllSound valid fire pre args h)
theorem pubOKAllSound (valid : ex.Valid T.sig T.protocolAndDeductionRules) (fire : Execution.Fired T ex i r σ)
    (pre : ∀ p ∈ r.premises, safe ex (p.inst E σ)) : (args : List TheoryTerm) → pubOKAll r args = true →
    ∀ x ∈ args.map (fun a => view ex (cls (a.inst σ))), Public x
  | [], _ => by simp
  | t :: ts, h => by
    simp only [pubOKAll,Bool.and_eq_true] at h
    intro x hx
    simp only [List.map_cons,List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact pubOKSound valid fire pre t h.1
    · exact pubOKAllSound valid fire pre ts h.2 x hx
theorem pubOKHeadSound (valid : ex.Valid T.sig T.protocolAndDeductionRules) (fire : Execution.Fired T ex i r σ)
    (pre : ∀ p ∈ r.premises, safe ex (p.inst E σ)) : (args : List TheoryTerm) → pubOKHead r args = true →
    ∀ x ∈ (args.map (fun a => view ex (cls (a.inst σ)))).head?, Public x
  | [], _ => by simp
  | t :: _, h => by
    simp only [List.map_cons,List.head?_cons,Option.mem_def,Option.some.injEq]
    rintro x rfl
    exact pubOKSound valid fire pre t h
end

end Terms

include pre in
theorem notVacuous : vacuous r = false := by
  apply Bool.eq_false_iff.mpr
  intro vac
  simp only [vacuous,List.any_eq_true] at vac
  obtain ⟨t,ht,hc⟩ := vac
  split at hc
  · rename_i c
    have kd := knownKdSound pre ht
    change decide (PubConst.const c = "KeyboardDisplay".toUTF8) = true at kd
    have eq : c = "KeyboardDisplay" := String.toByteArray_inj.mp (of_decide_eq_true kd)
    simp [eq] at hc
  · simp at hc

include valid fire pre in
theorem conclusionsSafe (ok : ruleOK r = true) : ∀ p ∈ r.conclusions ++ r.actions, safe ex (p.inst E σ) := by
  simp only [ruleOK,notVacuous pre,Bool.false_or,Bool.and_eq_true,List.all_eq_true] at ok
  obtain ⟨pubs,kds⟩ := ok
  intro p hp
  constructor
  · intro x hx
    rw [Exposure.select_inst] at hx
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
    exact pubOKSound valid fire pre t (pubs t (List.mem_flatMap.mpr ⟨p,hp,ht⟩))
  · intro x hx
    rw [Exposure.select_inst] at hx
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
    exact kdTermSound pre (kds t (List.mem_flatMap.mpr ⟨p,hp,ht⟩))

end Soundness

/-! The invariant and its consequences. -/

theorem step {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i : Nat} {r : Rule}
    {σ : GSubst FV PV} (fire : Execution.Fired T ex i r σ) (hr : r ∈ rules)
    (pre : ∀ p ∈ r.premises, safe ex (p.inst E σ)) : ∀ p ∈ r.conclusions ++ r.actions, safe ex (p.inst E σ) :=
  conclusionsSafe valid fire pre (List.all_eq_true.mp checked r hr)

/-- Everything the adversary knows is public in the model. -/
theorem known {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {x : Q} {t : Rat}
    (seen : ex.trace.actionOccursAt (row "K" [x]) t) : Public (view ex x) :=
  (Execution.valid_action_invariant valid (safe ex) (step valid) seen).1 x (by
    have : pubCols.lookup "K" = some [0] := rfl
    simp [Exposure.select,this])

/-- A rule that expects another capability in a device's own capability column never fires. -/
theorem neverFires {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i : Nat} {r : Rule}
    {σ : GSubst FV PV} (fire : Execution.Fired T ex i r σ) (vac : vacuous r = true) : False := by
  have pre := fire.premise_invariant valid (safe ex) (step valid)
  rw [notVacuous pre] at vac
  exact Bool.false_ne_true vac

end BLE_SC_JW_NC_PE_OOB.Network
