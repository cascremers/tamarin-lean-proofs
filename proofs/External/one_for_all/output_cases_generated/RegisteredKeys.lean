import External.one_for_all.output_cases_generated.Accepted
import TamarinDyLean.ProtocolProofs.FiringFresh
import TamarinDyLean.ProtocolProofs.FreshDetermines

namespace testcases.Aggregate
open Tamarin.Semantics GroundExecution

theorem registeredOwner {tr : Trace FV PV E} {t r σ} (fire : FiringAt sourceTheory tr t r σ)
    (p : Fact TheoryTerm) (hp : p ∈ r.premises) (name : p.name = "Ltk") {owner key : Q}
    (args : (p.inst E σ).args = [owner,key]) :
    ∃ prior, prior < t ∧ observed tr "Register" [owner,key] prior := by
  obtain ⟨ep, he, τ, prior, earlier, init, eq⟩ := fire.origin p hp
  rw [name] at he
  change ep ∈ [(sourceTheory.rules[0],sourceTheory.rules[0].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have same := (congrArg (fun f : GFact FV PV E => f.args) eq).trans args
  have seen := init.action sourceTheory.rules[0].actions[1] (List.getElem_mem ..)
  change observed tr "Register" [(cls (τ ⟨"A",.pub⟩)),cls (τ ⟨"ltkA",.fresh⟩)] prior at seen
  exact ⟨prior,earlier,same ▸ seen⟩

theorem ownersAgree {tr : Trace FV PV E} (valid : IsTrace sourceTheory.sig sourceTheory.protocolAndDeductionRules tr)
    {t u : Rat} {a b key : Q} (first : observed tr "Register" [a,key] t)
    (second : observed tr "Register" [b,key] u) : a = b := by
  have consumes : (sourceTheory.protocolAndDeductionRules ++ [freshRule]).all (·.freshArgument "Register" 1) = true := by decide +kernel
  have eq := Theory.action_determined_by_fresh valid (by decide +kernel) "Register"
    (by decide +kernel) key (f := ⟨"Register",false,[a,key]⟩) (h := ⟨"Register",false,[b,key]⟩)
    rfl rfl (by
      intro g inst h
      rcases h with left | right
      · exact consumes_fresh_argument inst left 1 consumes rfl
      · exact consumes_fresh_argument inst right 1 consumes rfl) first second
  exact List.cons.inj (congrArg (fun f : GFact FV PV E => f.args) eq) |>.1

end testcases.Aggregate
