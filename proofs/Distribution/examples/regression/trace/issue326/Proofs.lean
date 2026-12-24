import Distribution.examples.regression.trace.issue326.Theory
import Tamarin.Proofs.Formulas
import Tamarin.Proofs.Rules

/- The second query has an invalid Tamarin proof annotation. Both queries
   denote the same proposition in the DSL. No rule produces the premise of X. -/
open Tamarin.Semantics Tamarin.DSL

namespace MINIMAL

private def valuation : Valuation FV PV := ⟨fun x => match x.sort with
  | .fresh => .fresh 0
  | .nat => .app "%1" []
  | _ => .pub ByteArray.empty, fun _ => 0⟩

private theorem valuationSorts (sig : Signature) : valuation.RespectsSorts sig := by
  intro x
  simp only [valuation]
  cases x.sort <;> simp [InDomain]
  · exact .pub _
  · exact .one

theorem notrace_ofcourse_refutation : ¬ notrace_ofcourse := by
  intro h
  obtain ⟨seq, S, hr, _, hmod⟩ := (holds_existsTrace_iff _ _ _ _ rfl).mp h
  have hsat := hmod valuation (valuationSorts _)
  simp only [notrace_ofcourse.deep] at hsat
  tamarin_sat at hsat
  obtain ⟨_, k, g, S', _, hk, hf⟩ := hsat
  have rules : MINIMAL.deep.rules = [X.deep] := rfl
  have hg := Theory.isGroundInstance_of_action (hr.step_at hk).2.1 hf (by simp)
  simp only [rules, isGroundInstance_cons, isGroundInstance_nil, or_false] at hg
  obtain ⟨θ, -, rfl⟩ := hg
  obtain ⟨j, g', S'', _, hj, hc⟩ := hr.premise_produced hk
    (f := ⟨"NotProduced", false, []⟩) (by simp [Rule.inst, Fact.inst, X.deep])
  have hg := Theory.isGroundInstance_of_conclusion (hr.step_at hj).2.1 hc (by simp) (by simp) (by simp)
  simp only [rules, isGroundInstance_cons, isGroundInstance_nil, or_false] at hg
  obtain ⟨θ', -, rfl⟩ := hg
  simp [Rule.inst, X.deep] at hc

theorem notrace_maybe_refutation : ¬ notrace_maybe := notrace_ofcourse_refutation

end MINIMAL
