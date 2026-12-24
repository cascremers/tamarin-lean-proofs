import External.ble_sc_pairing.BLE_SC_KeyboardDisplay_KeyboardDisplay.Secrecy

/-! Two nonces stay hidden for a while. The responder's nonce `nb` is drawn with its
commitment and shown in clear only by the responder's next step, after a nonce arrives. The
initiator's nonce `na` is drawn at a step `cutoff`. Up to that step, in the model where `nb` and
`na` carry marks, every message the network knows is free of both marks, as long as every step
that reveals a responder nonce before the cutoff reveals an unmarked one. A commitment `f4`
over `nb` is unmarked when its first argument is a device's public share. -/

namespace BLE_SC_JW_NC_PE_OOB.Hidden
open Tamarin.Semantics Basics Secrecy
open scoped Classical

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

/-! The marks and the columns. -/

def l14Names : List String := ["JW_State_Res_Sent_Commitment","NC_State_Res_Sent_Commitment","PE_ResDSentCommitment"]
def l14Cols : Exposure.Columns := l14Names.map (·,[14])

def initColsP : List Nat := (List.range 24).filter (fun n => n != 12 && n != 13)
def respColsP : List Nat := initColsP.filter (fun n => n != 14 && n != 15)
def pubColsP : Exposure.Columns := [("In",[0]),("K",[0]),("Out",[0]),("Device",List.range 7),
  ("State_Scaned",List.range 7),("InitDReqPairing",List.range 8)] ++ lateInit.map (·,initColsP) ++
  Network.respStates.map (·,respColsP)

noncomputable def mark (x : Q) (n : FV) : Bool := decide (cls (.fresh n) = x)

def AmFree (x : View) : Prop := ∀ p, (x p).am = false

def safeP (ex : Exe) (nb na : Q) (f : GFact FV PV E) : Prop :=
  (∀ x ∈ Exposure.select pubColsP f, Pub goodP (view ex (mark nb) (mark na) x)) ∧
  (∀ x ∈ Exposure.select l14Cols f, AmFree (view ex (mark nb) (mark na) x))

/-! The check. -/

def knownP (r : Rule) : List TheoryTerm := (r.premises.flatMap (Exposure.select pubColsP)).flatMap Network.reach
def extraP (r : Rule) : List TheoryTerm := r.premises.flatMap (Exposure.select l14Cols)
def commits (r : Rule) : Bool := r.conclusions.any (fun c => l14Names.contains c.name)
def drawn (r : Rule) (x : Var) : Bool := x.sort == .fresh && r.premises.contains (frFact x)
def varOKP (r : Rule) (x : Var) : Bool :=
  (knownP r).contains (.var x) || (extraP r).contains (.var x) || x.sort == .pub || (drawn r x && !commits r)

def skPow (r : Rule) : TheoryTerm → Bool
  | .app f [.pub "g",.var s] => f.text == "exp" && (knownSk r).contains (.var s)
  | _ => false

mutual
def pubOKP (r : Rule) : TheoryTerm → Bool
  | .fresh e => nomatch e
  | .pub _ => true
  | .var x => varOKP r x
  | .app f args =>
    if !structuralP.contains f.text then true
    else if f.text = "resize" && args.getD 1 (.pub "") == .pub "7" then true
    else if f.text = "f4" then skPow r (args.getD 0 (.pub "")) || pubOKPThird r args
    else if headP.contains f.text then pubOKPHead r args
    else pubOKPAll r args
def pubOKPAll (r : Rule) : List TheoryTerm → Bool
  | [] => true
  | t :: ts => pubOKP r t && pubOKPAll r ts
def pubOKPHead (r : Rule) : List TheoryTerm → Bool
  | [] => true
  | t :: _ => pubOKP r t
def pubOKPThird (r : Rule) : List TheoryTerm → Bool
  | _ :: _ :: t :: _ => pubOKP r t
  | _ => false
end

def amOK (r : Rule) (t : TheoryTerm) : Bool :=
  (knownP r).contains t || (extraP r).contains t || match t with
    | .var x => drawn r x
    | .pub _ => true
    | _ => false

def ruleOKP (r : Rule) : Bool :=
  Network.vacuous r || Columns.blocked r ||
    ((r.conclusions.flatMap (Exposure.select pubColsP)).all (pubOKP r) &&
     (r.conclusions.flatMap (Exposure.select l14Cols)).all (amOK r))

theorem checkedP : rules.all ruleOKP = true := by decide +kernel

/-! Soundness of the check. -/

theorem expOp (f : FunctionSymbolName) (hf : f.text = "exp") (a b : View) : operation f [a,b] = power a b := by
  unfold operation; rw [hf]; rfl

section Soundness
variable {ex : Exe} {nb na : Q} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {cutoff : Nat}
  (hcut : cutoff < ex.seq.length) (naAt : ⟨"Fr",false,[na]⟩ ∈ ex.seq[cutoff].1.premises)
  (nbAlloc : ∃ s ∈ l14Names, Execution.AllocatedWith ex s nb)
  {i : Nat} {r : Rule} {σ : GSubst FV PV} (early : i < cutoff) (fire : Execution.Fired T ex i r σ)
  (pre : ∀ p ∈ r.premises, safeP ex nb na (p.inst E σ))
  (extra : ∀ p ∈ r.premises, ∀ x ∈ Exposure.select l14Cols (p.inst E σ), ∀ q, (view ex (mark nb) (mark na) x q).nm = false)

theorem cleanFr : ∀ rr ∈ T.protocolAndDeductionRules, ∀ p ∈ rr.conclusions, p.name ≠ "Fr" :=
  fun rr hr p hp => bne_iff_ne.mp (List.all_eq_true.mp (List.all_eq_true.mp clean rr hr) p hp)

include pre in
theorem knownPSound {t : TheoryTerm} (h : t ∈ knownP r) : Pub goodP (view ex (mark nb) (mark na) (cls (t.inst σ))) := by
  obtain ⟨s,hs,mem⟩ := List.mem_flatMap.mp h
  obtain ⟨p,hp,sel⟩ := List.mem_flatMap.mp hs
  refine reachSound (good := goodP) σ s ?_ t mem
  apply (pre p hp).1
  rw [Exposure.select_inst]
  exact List.mem_map_of_mem sel

include pre extra in
theorem extraPSound {t : TheoryTerm} (h : t ∈ extraP r) : Pub goodP (view ex (mark nb) (mark na) (cls (t.inst σ))) := by
  obtain ⟨p,hp,mem⟩ := List.mem_flatMap.mp h
  have sel : cls (t.inst σ) ∈ Exposure.select l14Cols (p.inst E σ) := by
    rw [Exposure.select_inst]
    exact List.mem_map_of_mem mem
  exact fun q => ⟨extra p hp _ sel q,(pre p hp).2 _ sel q⟩

include valid hcut naAt early fire in
theorem amDrawn {x : Var} {n : FV} (value : σ x = .fresh n) (has : frFact x ∈ r.premises) : mark na n = false := by
  apply decide_eq_false
  intro eq
  have a : (⟨"Fr",false,[na]⟩ : GFact FV PV E) ∈ ex.seq[i].1.premises := by
    rw [fire.same,← eq]
    have := List.mem_map_of_mem (f := Fact.inst E σ) has
    rw [frInst,value] at this
    exact this
  have := ex.fresh_consumers_unique valid cleanFr na fire.within hcut a naAt
  omega

include valid nbAlloc fire in
theorem nmDrawn {x : Var} {n : FV} (value : σ x = .fresh n) (has : frFact x ∈ r.premises) (quiet : commits r = false) :
    mark nb n = false := by
  apply decide_eq_false
  intro eq
  obtain ⟨s,hs,alloc⟩ := nbAlloc
  have fresh : (⟨"Fr",false,[nb]⟩ : GFact FV PV E) ∈ (r.inst E σ).premises := by
    rw [← eq]
    have := List.mem_map_of_mem (f := Fact.inst E σ) has
    rw [frInst,value] at this
    exact this
  obtain ⟨c,hc,cn⟩ := (fire.allocatedWith_iff valid clean fresh s).mp alloc
  have : commits r = true := List.any_eq_true.mpr ⟨c,hc,by rw [cn]; exact List.contains_iff_mem.mpr hs⟩
  rw [quiet] at this
  exact Bool.false_ne_true this

include valid hcut naAt nbAlloc early fire pre extra in
theorem varSoundP {x : Var} (h : varOKP r x = true) : Pub goodP (view ex (mark nb) (mark na) (cls (σ x))) := by
  simp only [varOKP,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true'] at h
  rcases h with ((h | h) | h) | ⟨d,quiet⟩
  · exact knownPSound pre (t := .var x) (List.contains_iff_mem.mp h)
  · exact extraPSound pre extra (t := .var x) (List.contains_iff_mem.mp h)
  · obtain ⟨c,value⟩ := (beq_iff_eq.mp h) ▸ fire.sorted x
    rw [value]
    exact namePubP _
  · simp only [drawn,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at d
    obtain ⟨sort,has⟩ := d
    obtain ⟨n,value⟩ := sort ▸ fire.sorted x
    rw [value]
    change Pub goodP (atom (skSel ex n) (mark nb n) (mark na n))
    rw [amDrawn valid hcut naAt early fire value has,nmDrawn valid nbAlloc fire value has quiet]
    exact fun _ => ⟨rfl,rfl⟩

include valid fire in
theorem skPowSound {a : TheoryTerm} (h : skPow r a = true) : ((view ex (mark nb) (mark na) (cls (a.inst σ))) []).obs 1 = true := by
  unfold skPow at h
  split at h
  · rename_i f s
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨hf,hs⟩ := h
    have sk := knownSkSound (fun p hp => premiseF valid (mark nb) (mark na) fire p hp) (t := .var s)
      (List.contains_iff_mem.mp hs)
    rw [viewApp]
    simp only [List.map_cons,List.map_nil]
    rw [expOp f hf]
    change decide (1 + ((view ex (mark nb) (mark na) (cls ((Term.var s : TheoryTerm).inst σ))) []).w = 2) = true
    rw [sk]
    rfl
  · contradiction

mutual
theorem pubOKPSound (valid : ex.Valid T.sig T.protocolAndDeductionRules) (hcut : cutoff < ex.seq.length)
    (naAt : ⟨"Fr",false,[na]⟩ ∈ ex.seq[cutoff].1.premises) (nbAlloc : ∃ s ∈ l14Names, Execution.AllocatedWith ex s nb)
    (early : i < cutoff) (fire : Execution.Fired T ex i r σ) (pre : ∀ p ∈ r.premises, safeP ex nb na (p.inst E σ))
    (extra : ∀ p ∈ r.premises, ∀ x ∈ Exposure.select l14Cols (p.inst E σ), ∀ q, (view ex (mark nb) (mark na) x q).nm = false) :
    (t : TheoryTerm) → pubOKP r t = true → Pub goodP (view ex (mark nb) (mark na) (cls (t.inst σ)))
  | .fresh e, _ => nomatch e
  | .pub c, _ => namePubP _
  | .var _, h => varSoundP valid hcut naAt nbAlloc early fire pre extra h
  | .app f args, h => by
    rw [viewApp]
    simp only [pubOKP] at h
    split at h
    · rename_i hs
      exact otherP f _ (by simpa using hs)
    · split at h
      · rename_i _ k
        simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at k
        apply sevenP f _ k.1 (view ex (mark nb) (mark na) (cls ((Term.pub "" : TheoryTerm).inst σ)))
        rw [getDMap,k.2]
        change decide (PubConst.const "7" = "7".toUTF8) = true
        exact decide_eq_true rfl
      · split at h
        · rename_i _ _ hf
          apply f4P f _ hf (view ex (mark nb) (mark na) (cls ((Term.pub "" : TheoryTerm).inst σ)))
          rcases Bool.or_eq_true_iff.mp h with k | k
          · right
            rw [getDMap]
            exact skPowSound valid fire k
          · left
            rw [getDMap]
            exact (pubOKPThirdSound valid hcut naAt nbAlloc early fire pre extra args k [])
        · split at h
          · rename_i _ _ _ hh
            exact headOpP f _ hh (pubOKPHeadSound valid hcut naAt nbAlloc early fire pre extra args h)
          · exact opP f _ (pubOKPAllSound valid hcut naAt nbAlloc early fire pre extra args h)
theorem pubOKPAllSound (valid : ex.Valid T.sig T.protocolAndDeductionRules) (hcut : cutoff < ex.seq.length)
    (naAt : ⟨"Fr",false,[na]⟩ ∈ ex.seq[cutoff].1.premises) (nbAlloc : ∃ s ∈ l14Names, Execution.AllocatedWith ex s nb)
    (early : i < cutoff) (fire : Execution.Fired T ex i r σ) (pre : ∀ p ∈ r.premises, safeP ex nb na (p.inst E σ))
    (extra : ∀ p ∈ r.premises, ∀ x ∈ Exposure.select l14Cols (p.inst E σ), ∀ q, (view ex (mark nb) (mark na) x q).nm = false) :
    (args : List TheoryTerm) → pubOKPAll r args = true →
    ∀ x ∈ args.map (fun a => view ex (mark nb) (mark na) (cls (a.inst σ))), Pub goodP x
  | [], _ => by simp
  | t :: ts, h => by
    simp only [pubOKPAll,Bool.and_eq_true] at h
    intro x hx
    simp only [List.map_cons,List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact pubOKPSound valid hcut naAt nbAlloc early fire pre extra t h.1
    · exact pubOKPAllSound valid hcut naAt nbAlloc early fire pre extra ts h.2 x hx
theorem pubOKPHeadSound (valid : ex.Valid T.sig T.protocolAndDeductionRules) (hcut : cutoff < ex.seq.length)
    (naAt : ⟨"Fr",false,[na]⟩ ∈ ex.seq[cutoff].1.premises) (nbAlloc : ∃ s ∈ l14Names, Execution.AllocatedWith ex s nb)
    (early : i < cutoff) (fire : Execution.Fired T ex i r σ) (pre : ∀ p ∈ r.premises, safeP ex nb na (p.inst E σ))
    (extra : ∀ p ∈ r.premises, ∀ x ∈ Exposure.select l14Cols (p.inst E σ), ∀ q, (view ex (mark nb) (mark na) x q).nm = false) :
    (args : List TheoryTerm) → pubOKPHead r args = true →
    ∀ x ∈ (args.map (fun a => view ex (mark nb) (mark na) (cls (a.inst σ)))).head?, Pub goodP x
  | [], _ => by simp
  | t :: _, h => by
    simp only [List.map_cons,List.head?_cons,Option.mem_def,Option.some.injEq]
    rintro x rfl
    exact pubOKPSound valid hcut naAt nbAlloc early fire pre extra t h
theorem pubOKPThirdSound (valid : ex.Valid T.sig T.protocolAndDeductionRules) (hcut : cutoff < ex.seq.length)
    (naAt : ⟨"Fr",false,[na]⟩ ∈ ex.seq[cutoff].1.premises) (nbAlloc : ∃ s ∈ l14Names, Execution.AllocatedWith ex s nb)
    (early : i < cutoff) (fire : Execution.Fired T ex i r σ) (pre : ∀ p ∈ r.premises, safeP ex nb na (p.inst E σ))
    (extra : ∀ p ∈ r.premises, ∀ x ∈ Exposure.select l14Cols (p.inst E σ), ∀ q, (view ex (mark nb) (mark na) x q).nm = false) :
    (args : List TheoryTerm) → pubOKPThird r args = true →
    ∀ q, (view ex (mark nb) (mark na) (cls ((args.getD 2 (.pub "")).inst σ)) q).nm = false
  | _ :: _ :: t :: _, h => fun q => (pubOKPSound valid hcut naAt nbAlloc early fire pre extra t h q).1
  | [], h => by simp [pubOKPThird] at h
  | [_], h => by simp [pubOKPThird] at h
  | [_,_], h => by simp [pubOKPThird] at h
end

include valid hcut naAt early fire pre extra in
theorem amOKSound {t : TheoryTerm} (h : amOK r t = true) : AmFree (view ex (mark nb) (mark na) (cls (t.inst σ))) := by
  simp only [amOK,Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact fun q => (knownPSound pre (List.contains_iff_mem.mp h) q).2
  · exact fun q => (extraPSound pre extra (List.contains_iff_mem.mp h) q).2
  · split at h
    · rename_i x
      simp only [drawn,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at h
      obtain ⟨sort,has⟩ := h
      obtain ⟨n,value⟩ := sort ▸ fire.sorted x
      change AmFree (view ex (mark nb) (mark na) (cls (σ x)))
      rw [value]
      change AmFree (atom (skSel ex n) (mark nb n) (mark na n))
      rw [amDrawn valid hcut naAt early fire value has]
      exact fun _ => rfl
    · exact fun _ => rfl
    · contradiction

include valid hcut naAt nbAlloc early fire pre extra in
theorem stepP (hr : r ∈ rules) : ∀ p ∈ r.conclusions, safeP ex nb na (p.inst E σ) := by
  have ok := List.all_eq_true.mp checkedP r hr
  simp only [ruleOKP,Bool.or_eq_true,Bool.and_eq_true,List.all_eq_true] at ok
  rcases ok with (vac | blk) | ⟨pubs,ams⟩
  · exact (Network.neverFires valid fire vac).elim
  · exact (Columns.neverFires valid fire blk).elim
  intro p hp
  refine ⟨?_,?_⟩
  · intro x hx
    rw [Exposure.select_inst] at hx
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
    exact pubOKPSound valid hcut naAt nbAlloc early fire pre extra t (pubs t (List.mem_flatMap.mpr ⟨p,hp,ht⟩))
  · intro x hx
    rw [Exposure.select_inst] at hx
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
    exact amOKSound valid hcut naAt early fire pre extra (ams t (List.mem_flatMap.mpr ⟨p,hp,ht⟩))

end Soundness

/-- Up to the step that draws `na`, the premises of every step are free of both marks, provided
that no earlier step reveals a marked responder nonce. -/
theorem before {ex : Exe} {nb na : Q} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {cutoff : Nat}
    (hcut : cutoff < ex.seq.length) (naAt : ⟨"Fr",false,[na]⟩ ∈ ex.seq[cutoff].1.premises)
    (nbAlloc : ∃ s ∈ l14Names, Execution.AllocatedWith ex s nb)
    (reveal : ∀ {i r σ}, i < cutoff → Execution.Fired T ex i r σ → r ∈ rules →
      (∀ p ∈ r.premises, safeP ex nb na (p.inst E σ)) →
      ∀ p ∈ r.premises, ∀ x ∈ Exposure.select l14Cols (p.inst E σ), ∀ q, (view ex (mark nb) (mark na) x q).nm = false)
    {i : Nat} {r : Rule} {σ : GSubst FV PV} (fire : Execution.Fired T ex i r σ) (bound : i ≤ cutoff)
    (p : Fact TheoryTerm) (hp : p ∈ r.premises) : safeP ex nb na (p.inst E σ) :=
  fire.premiseBefore valid (safeP ex nb na) (fun early f hr pre =>
    stepP valid hcut naAt nbAlloc early f pre (reveal early f hr pre) hr) bound p hp

end BLE_SC_JW_NC_PE_OOB.Hidden
