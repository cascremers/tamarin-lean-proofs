import TamarinDyLean.ProtocolProofs.IndexedBudget
import TamarinDyLean.ProtocolProofs.TerminalBudget
import TamarinDyLean.ProtocolProofs.Coaction

namespace TLS13Draft21
open Tamarin.Semantics IndexedBudget

/-- Each observation reads a linear state at the selected index. -/
def reads (states : Fields) (label : String) (index : Nat) (r : Rule) : Bool :=
  r.actions.all fun a => a.name != label || (a.args[index]?).any fun t =>
    r.premises.any fun p => !p.persistent && field states p == some t

variable {FV PV : Type} [PubConst PV] {T : Theory} {tr : Trace FV PV T.sig.equations}

private theorem uses (states : Fields) (label : String) (index : Nat)
    (read : (T.protocolAndDeductionRules ++ [freshRule]).all (reads states label index) = true)
    {f : GFact FV PV T.sig.equations} {x} (name : f.name = label) (arg : f.args[index]? = some x)
    (g : GroundRuleInstance FV PV T.sig.equations)
    (hg : IsGroundInstance T.sig (T.protocolAndDeductionRules ++ [freshRule]) g)
    (seen : f ∈ g.actions) :
    0 < (g.premises.filter (fun p => !p.persistent)).countP (hit states x) := by
  obtain ⟨r, hr, σ, _, rfl⟩ := hg
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp seen
  have check := List.all_eq_true.mp (List.all_eq_true.mp read r hr) a ha
  change a.name = label at name
  simp only [name, bne_self_eq_false, Bool.false_or] at check
  cases h : a.args[index]? with
  | none => simp [h] at check
  | some t =>
    simp only [h, Option.any_some, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at check
    obtain ⟨p,hp,lin,eq⟩ := check
    refine List.countP_pos_iff.mpr ⟨p.inst _ σ, List.mem_filter.mpr
      ⟨List.mem_map_of_mem hp, by simp [Fact.inst,lin]⟩, ?_⟩
    simp only [Fact.inst, List.getElem?_map, h, Option.map_some, Option.some.injEq] at arg
    subst x
    unfold field at eq
    unfold hit field
    cases hs : states.lookup p.name with
    | none => simp [hs] at eq
    | some i =>
      simp only [hs, Option.bind_some] at eq
      simp [Fact.inst,hs,List.getElem?_map,eq]

/-- A terminal event uses up the unique budget. An observation requiring the
same state must precede it when no rule emits both labels. -/
theorem before (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    (states : Fields) (doneLabel : String) (di : Nat) (readLabel : String) (ri : Nat)
    (clean : T.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true)
    (ok : (T.protocolAndDeductionRules ++ [freshRule]).all (balanced states [(doneLabel,di)]) = true)
    (read : (T.protocolAndDeductionRules ++ [freshRule]).all (reads states readLabel ri) = true)
    (apart : (T.emitters doneLabel).all (fun ep => ep.1.actions.all (·.name != readLabel)) = true)
    {f g : GFact FV PV T.sig.equations} {x} {i j : Rat}
    (fn : f.name = doneLabel) (gn : g.name = readLabel)
    (fx : f.args[di]? = some x) (gx : g.args[ri]? = some x)
    (done : tr.actionOccursAt f j) (seen : tr.actionOccursAt g i) : i < j := by
  have last : hit [(doneLabel,di)] x f = true := by simp [hit, field, fn, fx]
  have noLater := Theory.not_after_terminal valid clean x (hit states x) (hit [(doneLabel,di)] x)
    (balance _ _ ok x) last (uses _ _ _ read gn gx) done seen
  apply Rat.lt_of_le_of_ne (Rat.not_lt.mp noLater)
  rintro rfl
  exact Theory.exclusive_actions valid _ _ fn gn apart done seen

end TLS13Draft21
