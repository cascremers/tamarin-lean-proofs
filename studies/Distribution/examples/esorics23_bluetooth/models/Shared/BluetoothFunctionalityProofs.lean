import TamarinDyLean.Cert.NoTrace
import TamarinDyLean.ProtocolProofs.ExecutionInvariant

/-!
A pairing configuration can omit a producer of a required interaction.
Certify this by giving a list of fact and action names that cannot occur.
Every rule producing a listed name must require a listed name or have
a separate proof that it cannot fire.
The invariant covers all firings, including deduction and freshness.
-/

namespace Bluetooth.Functionality
open Tamarin.Semantics

def closedExcept (T : Theory) (missing blocked : List String) : Bool :=
  (T.protocolAndDeductionRules ++ [freshRule]).all fun r =>
    (r.conclusions ++ r.actions).all (fun p => !(missing.contains p.name)) ||
      r.premises.any (fun p => missing.contains p.name) || blocked.contains r.name

def closed (T : Theory) (missing : List String) : Bool := closedExcept T missing []

/-- A positive existential conjunction needs every action under its binders. -/
def needsMissing (missing : List String) : Formula → Bool
  | .action a _ => missing.contains a.name
  | .ex _ p => needsMissing missing p
  | .and p q => needsMissing missing p || needsMissing missing q
  | _ => false

theorem absentExcept {T : Theory} {missing blocked : List String}
    (h : closedExcept T missing blocked = true)
    {ex : Execution FV PV T.sig.equations} (v : ex.Valid T.sig T.protocolAndDeductionRules)
    (forbid : ∀ {i r σ}, Execution.Fired T ex i r σ →
      r ∈ T.protocolAndDeductionRules ++ [freshRule] → r.name ∈ blocked → False)
    {f t} (seen : ex.trace.actionOccursAt f t) : f.name ∉ missing := by
  refine Execution.valid_action_invariant v (fun a => a.name ∉ missing) ?_ seen
  intro i r σ fire hr pre p hp
  have casesRule := List.all_eq_true.mp h r hr
  simp only [Bool.or_eq_true] at casesRule
  rcases casesRule with (clean | blockedPrem) | blockedRule
  · have good := List.all_eq_true.mp clean p hp
    simpa [Fact.inst] using good
  · obtain ⟨q,hq,bad⟩ := List.any_eq_true.mp blockedPrem
    exact (pre q hq (List.contains_iff_mem.mp bad)).elim
  · exact (forbid fire hr (List.contains_iff_mem.mp blockedRule)).elim

theorem possibleExcept {T : Theory} {missing blocked : List String}
    (h : closedExcept T missing blocked = true)
    {ex : Execution FV PV T.sig.equations} (v : ex.Valid T.sig T.protocolAndDeductionRules)
    (forbid : ∀ {i r σ}, Execution.Fired T ex i r σ →
      r ∈ T.protocolAndDeductionRules ++ [freshRule] → r.name ∈ blocked → False)
    {φ : Formula} {θ : Valuation FV PV} (sat : Sat T.sig ex.trace θ φ) :
    needsMissing missing φ = false := by
  induction φ generalizing θ with
  | action a i =>
    have hn : a.name ∉ missing := absentExcept h v forbid sat
    simp [needsMissing, hn]
  | and p q ih₁ ih₂ =>
    rw [Sat] at sat
    simp [needsMissing, ih₁ sat.1, ih₂ sat.2]
  | ex x p ih =>
    cases x <;> rw [Sat] at sat
    · obtain ⟨_,_,body⟩ := sat
      exact ih body
    · obtain ⟨_,body⟩ := sat
      exact ih body
  | _ => rfl

theorem absent {T : Theory} {missing : List String}
    (h : closed T missing = true)
    {ex : Execution FV PV T.sig.equations} (v : ex.Valid T.sig T.protocolAndDeductionRules)
    {f t} (seen : ex.trace.actionOccursAt f t) : f.name ∉ missing :=
  absentExcept (blocked := []) h v (by simp) seen

theorem possible {T : Theory} {missing : List String}
    (h : closed T missing = true)
    {ex : Execution FV PV T.sig.equations} (v : ex.Valid T.sig T.protocolAndDeductionRules)
    {φ : Formula} {θ : Valuation FV PV} (sat : Sat T.sig ex.trace θ φ) :
    needsMissing missing φ = false :=
  possibleExcept (blocked := []) h v (by simp) sat

/-- A closed list containing a required action refutes the original existential. -/
theorem incompatible (T : Theory) (L : Lemma) (missing : List String)
    (q : L.traceQuantifier = .existsTrace)
    (h : closed T missing = true) (need : needsMissing missing L.formula = true) :
    ¬ Holds FV PV T L := by
  apply Tamarin.Cert.noTrace_of_negation q
  rintro tr ⟨⟨ex,v,rfl⟩,_⟩ θ _ sat
  exact Bool.noConfusion (need.symm.trans (possible h v sat))

end Bluetooth.Functionality
