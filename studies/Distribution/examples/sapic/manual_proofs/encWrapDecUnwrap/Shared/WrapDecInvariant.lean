import Distribution.examples.sapic.manual_proofs.encWrapDecUnwrap.no_key_is_wrap_dec_manual_part.ReplayModel
import TamarinDyLean.ProtocolProofs.ExecutionInvariant
import TamarinDyLean.ProtocolProofs.IndexedBudget
import TamarinDyLean.ProtocolProofs.EquationModel
import TamarinDyLean.ProtocolProofs.GroundBindings

namespace EncWrapDecUnwrap.Store
open Tamarin.Semantics GroundExecution IndexedBudget

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

abbrev E := deep.sig.equations
abbrev M := MsgE FV PV E
abbrev G := GFact FV PV E
abbrev V := Value deep.sig
abbrev Exe := Execution FV PV E
abbrev Step := GroundRuleInstance FV PV E
abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) E
abbrev rules := deep.protocolAndDeductionRules ++ [freshRule]
abbrev R (n : Nat) := (deep.rules[n]?).getD freshRule
abbrev state (n : Nat) := (((R n).conclusions.find? (fun p => p.name != "Out")).getD (⟨"",false,[]⟩ : Fact TheoryTerm)).name
abbrev τ (i : Nat) : Rat := ((i+1 : Nat) : Rat)
abbrev Seen (ex : Exe) (name : String) (xs : List M) (i : Nat) :=
  ex.trace.actionOccursAt ⟨name,false,xs⟩ (τ i)
abbrev msg (σ : GSubst FV PV) (x : String) := σ ⟨x,.msg⟩

variable {ex : Exe}
def Valid (ex : Exe) := ex.Valid deep.sig deep.protocolAndDeductionRules
theorem clean : deep.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true := by decide +kernel

/-- A trace position can be used as a certificate of a linear output.
    Counting from its fresh source makes the position unique. -/
def issued (ex : Exe) (out : Fields) (x : M) (i : Nat) :=
  ∃ hi : i < ex.seq.length, ∃ p ∈ ex.seq[i].1.conclusions, field out p = some x

theorem issued_unique {out : Fields} {x : M} {i j : Nat} (valid : Valid ex)
    (live : Fields) (checks : rules.all (balancedOutputs live out) = true)
    (a : issued ex out x i) (b : issued ex out x j) : i = j := by
  obtain ⟨hi,p,hp,left⟩ := a
  obtain ⟨hj,q,hq,right⟩ := b
  exact uniqueOutput (T := deep) valid live out checks clean x hi hj hp hq left right

theorem issued_here {out : Fields} {x : M} {i r σ} (f : Execution.Fired deep ex i r σ)
    (p : Fact TheoryTerm) (mem : p ∈ r.conclusions) (eq : field out (p.inst E σ) = some x) :
    issued ex out x i := ⟨f.within,_,by rw [f.same]; exact List.mem_map_of_mem mem,eq⟩

def initLive : Fields := [(state 11,1),(state 12,1)]
def initOut : Fields := [(state 13,1)]
def lockLive : Fields := [17,18,20,22,28,29,31,33].map (fun n => (state n,0))
def lockOut : Fields := [(state 23,0),(state 34,0)]
theorem initCheck : rules.all (balancedOutputs initLive initOut) = true := by decide +kernel
theorem lockCheck : rules.all (balancedOutputs lockLive lockOut) = true := by decide +kernel

/-- Walk backwards from an unlock. Its token comes from the same
    process's lock or from one of the two setter insertions. -/
def paths : Fields :=
  [(state 9,0),(state 10,1),(state 11,2),(state 12,2),(state 13,2),(state 14,2)] ++
  [23,24,34,38,39,41,43,45,46,51,52,54,56,57,61,62,64,66,68,70,71,76,77,79,81,83,84,85,86,87].map
    (fun n => (state n,0)) ++ [("Unlock",0)]

def lockSource (r : Rule) :=
  (r.conclusions ++ r.actions).all fun p =>
    match field paths p with
    | none => true
    | some x => field lockOut p == some x && r.conclusions.contains p ||
      r.premises.any (fun q => field paths q == some x) ||
      (r.premises.contains ⟨"Fr",false,[x]⟩ && r.conclusions.all (fun q => (field lockLive q).isNone))

theorem checked : rules.all lockSource = true := by decide +kernel

theorem field_inst (fields : Fields) (p : Fact TheoryTerm) (σ : GSubst FV PV) :
    field fields (p.inst E σ) = (field fields p).map (fun t => cls (t.inst σ)) := by
  unfold field
  cases h : fields.lookup p.name <;> simp [Fact.inst,h,List.getElem?_map,cls]

/-- Every intervening state can depend on both consumed premises and
    earlier events, including the Insert justifying a successful lookup. -/
def Past (ex : Exe) (P : Nat → G → Prop) (i : Nat) :=
  ∀ j, j < i → ∀ g, ex.trace.actionOccursAt g (τ j) → P j g

theorem trace_induction (valid : Valid ex) (P : Nat → G → Prop)
    (step : ∀ {i r σ}, Execution.Fired deep ex i r σ → r ∈ rules → Past ex P i →
      (∀ p ∈ r.premises, ∃ j < i, P j (p.inst E σ)) →
      ∀ p ∈ r.conclusions ++ r.actions, P i (p.inst E σ)) :
    ∀ i, ∀ g, ex.trace.actionOccursAt g (τ i) → P i g := by
  have main (i : Nat) {r σ} (f : Execution.Fired deep ex i r σ) (hr : r ∈ rules) :
      ∀ p ∈ r.conclusions ++ r.actions, P i (p.inst E σ) := by
    induction i using Nat.strongRecOn generalizing r σ with
    | ind i ih =>
      apply step f hr
      · intro j lt g seen
        obtain ⟨ep,mem,ρ,t,act,eq,same⟩ := Execution.fired_of_action (T := deep) valid seen
        have : j = t := Nat.succ.inj (Rat.natCast_inj.mp eq)
        subst t
        obtain ⟨s,hs,h⟩ := List.mem_flatMap.mp mem
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
        rw [← same]
        exact ih j lt act hs q (List.mem_append_right _ (List.mem_filter.mp hq).1)
      · intro p hp
        obtain ⟨ep,mem,ρ,j,lt,act,same⟩ := f.origin valid p hp
        obtain ⟨s,hs,h⟩ := List.mem_flatMap.mp mem
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
        rw [← same]
        exact ⟨j,lt,ih j lt act hs q (List.mem_append_left _ (List.mem_filter.mp hq).1)⟩
  intro i g seen
  obtain ⟨ep,mem,ρ,t,act,eq,same⟩ := Execution.fired_of_action (T := deep) valid seen
  have : i = t := Nat.succ.inj (Rat.natCast_inj.mp eq)
  subst t
  obtain ⟨s,hs,h⟩ := List.mem_flatMap.mp mem
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
  rw [← same]
  exact main i act hs q (List.mem_append_right _ (List.mem_filter.mp hq).1)

def acquired (ex : Exe) (l : M) (i : Nat) (kind : String) :=
  ∃ hi : i < ex.seq.length, ⟨"Fr",false,[l]⟩ ∈ ex.seq[i].1.premises ∧
    ∃ p ∈ ex.seq[i].1.conclusions, p.name = kind ∧ field lockLive p = some l

theorem unlock_after (valid : Valid ex) {l a kind i j x}
    (locked : acquired ex l a kind) (written : issued ex lockOut l i)
    (unlocked : Seen ex "Unlock" [l,x] j) : i ≤ j := by
  let P := fun t (p : G) => field paths p = some l → i ≤ t
  suffices ∀ t g, ex.trace.actionOccursAt g (τ t) → P t g from this j _ unlocked rfl
  apply trace_induction valid
  intro t r σ f hr _ pre p hp eq
  have src := List.all_eq_true.mp (List.all_eq_true.mp checked r hr) p hp
  rw [field_inst] at eq
  obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp eq
  rw [hv] at src
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem,List.any_eq_true] at src
  rcases src with (⟨out,mem⟩ | ⟨q,hq,hit⟩) | ⟨fresh,absent⟩
  · have atStep := issued_here (out := lockOut) f p mem (by rw [field_inst,out]; rfl)
    exact Nat.le_of_eq (issued_unique valid lockLive lockCheck written atStep)
  · obtain ⟨u,lt,b⟩ := pre q hq
    exact Nat.le_trans (b (by rw [field_inst,hit]; rfl)) (Nat.le_of_lt lt)
  · obtain ⟨ha,fr,q,hq,_,hit⟩ := locked
    have same := ex.fresh_consumers_unique valid (fun rr hr p hp => bne_iff_ne.mp
      (List.all_eq_true.mp (List.all_eq_true.mp clean rr hr) p hp)) _ ha f.within fr
      (by rw [f.same]; exact List.mem_map_of_mem fresh)
    subst t
    rw [f.same] at hq
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hq
    have none := Option.isNone_iff_eq_none.mp (List.all_eq_true.mp absent b hb)
    rw [field_inst,none] at hit
    contradiction

end EncWrapDecUnwrap.Store
