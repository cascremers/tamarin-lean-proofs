import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothFunctionalityProofs
import TamarinDyLean.ProtocolProofs.AllocationShape

/-!
The rule for two displays permits the user to confirm only a common value.
Trace the displayed values back to their respective producers, in the same execution.
Two fresh displays would consume the same fresh fact in distinct rules.
-/

namespace Bluetooth.Functionality
open Tamarin.Semantics

abbrev confirmRules := ["UserConfirmInitConfirmResp"]

def NoConfirmation (T : Theory) : Prop :=
  ∀ {ex : Execution FV PV T.sig.equations}, ex.Valid T.sig T.protocolAndDeductionRules →
    ∀ {i r σ}, Execution.Fired T ex i r σ →
      r ∈ T.protocolAndDeductionRules ++ [freshRule] → r.name ∈ confirmRules → False

def display (name : String) (term : TheoryTerm) : Fact TheoryTerm :=
  ⟨name, false, [term]⟩

def sameDisplay (r : Rule) : Bool :=
  let v : TheoryTerm := .var ⟨"vi", .msg⟩
  r.premises.contains (display "InitWaitUserConfirm" v) &&
    r.premises.contains (display "RespWaitUserConfirm" v)

def Apart (T : Theory) (ri rr : Rule) (a b : TheoryTerm) : Prop :=
  ∀ {ex : Execution FV PV T.sig.equations}, ex.Valid T.sig T.protocolAndDeductionRules →
    ∀ {i j σ τ}, Execution.Fired T ex i ri σ → Execution.Fired T ex j rr τ →
      (a.inst σ).cls T.sig.equations ≠ (b.inst τ).cls T.sig.equations

theorem noConfirmation (T : Theory) (ri rr : Rule) (a b : TheoryTerm)
    (same : (T.protocolAndDeductionRules ++ [freshRule]).all
      (fun r => !(confirmRules.contains r.name) || sameDisplay r) = true)
    (hi : T.producers "InitWaitUserConfirm" = [(ri, display "InitWaitUserConfirm" a)])
    (hr : T.producers "RespWaitUserConfirm" = [(rr, display "RespWaitUserConfirm" b)])
    (apart : Apart T ri rr a b) : NoConfirmation T := by
  intro ex valid i r σ fire member name
  have required := List.all_eq_true.mp same r member
  simp only [List.contains_iff_mem.mpr name, Bool.not_true, Bool.false_or,
    sameDisplay, Bool.and_eq_true, List.contains_iff_mem] at required
  obtain ⟨ip,memi,_,_,_,fi,ei⟩ := fire.origin valid _ required.1
  obtain ⟨rp,memr,_,_,_,fr,er⟩ := fire.origin valid _ required.2
  change ip ∈ T.producers "InitWaitUserConfirm" at memi
  change rp ∈ T.producers "RespWaitUserConfirm" at memr
  rw [hi] at memi
  rw [hr] at memr
  obtain rfl := List.mem_singleton.mp memi
  obtain rfl := List.mem_singleton.mp memr
  simp only [display, Fact.inst, List.map_cons, List.map_nil, Fact.mk.injEq, List.cons.injEq,
    true_and, and_true] at ei er
  exact apart valid fi fr (ei.trans er.symm)

theorem freshApart {T : Theory} {ri rr : Rule} {a b : TheoryTerm}
    (clean : T.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true)
    (first : ⟨"Fr",false,[a]⟩ ∈ ri.premises)
    (second : ⟨"Fr",false,[b]⟩ ∈ rr.premises)
    (diff : ri.conclusions.map Fact.name ≠ rr.conclusions.map Fact.name) :
    Apart T ri rr a b := by
  intro ex valid i j σ τ fi fr eq
  exact diff (fi.allocationConclusionNames fr valid clean first second eq)

theorem incompatibleDisplays (T : Theory) (L : Lemma) (missing : List String)
    (no : NoConfirmation T) (q : L.traceQuantifier = .existsTrace)
    (h : closedExcept T missing confirmRules = true)
    (need : needsMissing missing L.formula = true) : ¬ Holds FV PV T L := by
  apply Tamarin.Cert.noTrace_of_negation q
  rintro tr ⟨⟨ex,v,rfl⟩,_⟩ θ _ sat
  exact Bool.noConfusion (need.symm.trans (possibleExcept h v (no v) sat))

end Bluetooth.Functionality
