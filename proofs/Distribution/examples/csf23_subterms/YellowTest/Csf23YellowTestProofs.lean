/-
  Design document §16 (D70): the two lemmas of `examples/csf23-subterms/YellowTest.spthy` that
  Tamarin settles with a trace: the witness of `GreenYellow` and the counterexample to `RedYellow`,
  on the trace of the replay (design document §14, item 25: `Start`, then `End(~s, <~s, ~s>)`). The
  replay cannot prove them: the restriction `Start2Complication` uses `<<`, which has no
  `deep_iff`, so here it is proven directly on the trace: its one `Start` action has
  `t = <s, s>`, and `s << <s, s>`.
-/
import Distribution.examples.csf23_subterms.YellowTest.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup

open DY Tamarin
open Tamarin.Notation

namespace YellowTest

#tamarin_proof_traces

theorem sig_known : KnownEqs sig := KnownEqs.of_check (by decide) (fun _ => rfl) (by decide)

theorem pair2 (a b : Bytes) : ⟪a, b⟫ = node "pair" [a, b] := by
  rw [tuple_cons sig_known rfl]; rfl

namespace Witness

def s0 : ExecTrace := Trace.empty
theorem r0 : s0.Reachable transition := .base
def i1 : transition.Input := ⟨.rule ⟨0, by decide⟩, ((⟨⟩ : Start.Vars), [])⟩
def s1 : ExecTrace := runStep transition s0 i1
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (trivial)
def i2 : transition.Input := ⟨.rule ⟨2, by decide⟩, (({ s := (.fresh 0 : GTerm).eval sig, t := (.app "pair" [.fresh 0, .fresh 0] : GTerm).eval sig } : End.Vars), [2])⟩
def s2 : ExecTrace := runStep transition s1 i2
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (⟨GTerm.isNormal_eval sig (.fresh 0) (by native_decide), GTerm.isNormal_eval sig (.app "pair" [.fresh 0, .fresh 0]) (by native_decide)⟩)

theorem reachable : s2.Reachable transition := r2

theorem linear : Linear Action s2 := linear_of_nodup s2 (by native_decide)

end Witness

/-- The restriction on the replayed trace: its `Start` actions have `t = <s, s>`. -/
theorem restrictions_hold : Restrictions Witness.s2 := by
  refine ⟨fun s t i hi => ?_, trivial⟩
  rw [actionAt_iff] at hi
  have hall : (actionsOf (A := Action) Witness.s2).all (fun p => match p.2 with
      | .user (.Start s t) => decide (t = ⟪s, s⟫)
      | _ => true) = true := by native_decide
  have := List.all_eq_true.1 hall _ hi
  simp only [decide_eq_true_eq] at this
  rw [this, pair2]
  exact .arg (node_view _ _) (by simp)

theorem GreenYellow_proof : GreenYellow :=
  ⟨Witness.s2, Witness.reachable, Witness.linear, restrictions_hold, (.fresh 0 : GTerm).eval sig, (.app "pair" [.fresh 0, .fresh 0] : GTerm).eval sig, 3, (actionAt_iff _ _ _).2 (by native_decide)⟩

theorem RedYellow_proof : ¬ RedYellow := fun h =>
  h Witness.s2 Witness.reachable Witness.linear restrictions_hold ⟨(.fresh 0 : GTerm).eval sig, (.app "pair" [.fresh 0, .fresh 0] : GTerm).eval sig, 3, (actionAt_iff _ _ _).2 (by native_decide)⟩

end YellowTest
