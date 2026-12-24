/-
  Beyond Tamarin (improvement item 20, D269): `YellowRed` and `YellowGreen` of
  `examples/csf23-subterms/YellowTest.spthy`, which Tamarin cannot decide: its search stops with
  "analysis cannot be finished" (`results/replay.tsv` status `incomplete`), because the subterm
  restriction `Start2Complication` meets `fst(~s)`, a term whose top symbol is reducible (Tamarin
  leaves such a subterm constraint unfinished, design document §14 item 26). Without hypotheses (D70); listed in the historical `beyond.tsv` inventory.

  In the library, `x << y` is the strict subterm relation on normal forms (design document §14
  item 9): `fst(~s)` of a fresh `~s` is a normal form, a node `fst` over `~s`, so
  `~s << fst(~s)`, and `Start2`, which logs `Start(~s, fst(~s))` and stores `State(~s, ~s)`, meets
  the restriction. The trace `Start2`, `End` logs `End(~s, ~s)` with `<~s, ~s> ≠ ~s`: a witness of
  `YellowRed` and a counterexample to `YellowGreen`. (Whether Tamarin's intended semantics of `<<`
  below a reducible symbol agrees is a question for the user: the lemma names may mean the
  opposite verdicts.)
-/
import Distribution.examples.csf23_subterms.YellowTest.Theory
import Distribution.examples.csf23_subterms.YellowTest.Csf23YellowTestProofs

open DY Tamarin
open Tamarin.Notation

namespace YellowTest

namespace WitnessStart2

def s0 : ExecTrace := Trace.empty
theorem r0 : s0.Reachable transition := .base
def i1 : transition.Input := ⟨.rule ⟨1, by decide⟩, ((⟨⟩ : Start2.Vars), [])⟩
def s1 : ExecTrace := runStep transition s0 i1
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (trivial)
def i2 : transition.Input := ⟨.rule ⟨2, by decide⟩, (({ s := (.fresh 0 : GTerm).eval sig, t := (.fresh 0 : GTerm).eval sig } : End.Vars), [2])⟩
def s2 : ExecTrace := runStep transition s1 i2
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (⟨GTerm.isNormal_eval sig (.fresh 0) (by native_decide), GTerm.isNormal_eval sig (.fresh 0) (by native_decide)⟩)

theorem linear : Linear Action s2 := linear_of_nodup s2 (by native_decide)

/-- The restriction on this trace: its one `Start` action is `Start(s, fst(s))`, a node over `s`. -/
theorem restrictions_hold : Restrictions s2 := by
  refine ⟨fun s t i hi => ?_, trivial⟩
  rw [actionAt_iff] at hi
  have hall : (actionsOf (A := Action) s2).all (fun p => match p.2 with
      | .user (.Start s t) => decide (t = node "fst" [s])
      | _ => true) = true := by native_decide
  have := List.all_eq_true.1 hall _ hi
  simp only [decide_eq_true_eq] at this
  rw [this]
  exact .arg (node_view _ _) (by simp)

/-- `End(~s, ~s)` is logged, and `<~s, ~s>` is not `~s` (a pair is a node, a fresh value is not). -/
theorem end_ss : ActionAt s2 3 (LAction.user (Action.End ((.fresh 0 : GTerm).eval sig) ((.fresh 0 : GTerm).eval sig))) :=
  (actionAt_iff _ _ _).2 (by native_decide)

theorem pair_ne : ⟪(.fresh 0 : GTerm).eval sig, (.fresh 0 : GTerm).eval sig⟫ ≠ (.fresh 0 : GTerm).eval sig := by
  native_decide

end WitnessStart2

/-- **`YellowRed`**: on the trace `Start2`, `End`, `End(~s, ~s)` has `<~s, ~s> ≠ ~s`. -/
theorem YellowRed_proof : YellowRed :=
  ⟨WitnessStart2.s2, WitnessStart2.r2, WitnessStart2.linear, WitnessStart2.restrictions_hold,
    fun h => WitnessStart2.pair_ne (h _ _ 3 WitnessStart2.end_ss)⟩

/-- **`YellowGreen`** is false: the same trace. -/
theorem YellowGreen_proof : ¬ YellowGreen := fun h =>
  WitnessStart2.pair_ne (h WitnessStart2.s2 WitnessStart2.r2 WitnessStart2.linear WitnessStart2.restrictions_hold
    _ _ 3 WitnessStart2.end_ss)

end YellowTest
