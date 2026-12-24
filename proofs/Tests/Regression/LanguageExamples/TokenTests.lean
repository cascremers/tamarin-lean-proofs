/-
  Linearity test on the DSL-generated `Token` theory (design document §4.1).

  The trace below fires `Init` once and `Use` twice on the *same* `Token` fact. With the
  persistent encoding it is reachable, but it violates `Linear`. Hence:
  * `UseTwice`'s formula holds on it, so without `Linear` the exists-trace lemma would
    (wrongly, compared to Tamarin) be satisfiable;
  * `UseOnce` would (wrongly) fail without the `Linear` hypothesis.
-/
import Regression.LanguageExamples.Token

open DY Tamarin

namespace Token.Tests

def run (tr : ExecTrace) (inp : transition.Input) : ExecTrace :=
  ((transition.step inp).2.run tr).2.val

-- `Init` on the empty trace: fresh value at index 0, event at 1, `Token` stored at 2.
def inInit : transition.Input := ⟨.rule ⟨0, by decide⟩, (⟨⟩, [])⟩
-- `Use`, consuming the `Token` stored at handle 2.
def inUse : transition.Input := ⟨.rule ⟨1, by decide⟩, ({ i := freshValue 0 }, [2])⟩

def tr : ExecTrace := run (run (run Trace.empty inInit) inUse) inUse

theorem tr_reachable : tr.Reachable transition :=
  .step inUse (.fresh _ (by native_decide))
    (.step inUse (.fresh _ (by native_decide))
      (.step inInit trivial .base))

def useEvent : RuleInstance Action :=
  mkInstance "Use" [Action.Use (freshValue 0)]
    [Prem.linear (LFact.user (Fact.Token (freshValue 0)))] [2]

theorem event3 : tr.EventLoggedAt useEvent 3 := by
  rw [Trace.eventLoggedAt_iff_eventAt?_eq_some]; native_decide

theorem event4 : tr.EventLoggedAt useEvent 4 := by
  rw [Trace.eventLoggedAt_iff_eventAt?_eq_some]; native_decide

theorem tr_not_linear : ¬ Linear Action tr := by
  intro h
  have := h 3 4 0 0 2 useEvent useEvent event3 event4 (by native_decide) (by native_decide)
  omega

/-- Without `Linear`, `UseTwice` would be satisfiable (it is not in Tamarin). -/
theorem useTwice_without_linear :
    ∃ tr : ExecTrace, tr.Reachable transition ∧ Restrictions tr ∧
      ∃ (i : Bytes) (a b : Nat),
        ActionAt tr a (LAction.user (Action.Use i)) ∧
        ActionAt tr b (LAction.user (Action.Use i)) ∧ ¬ a = b :=
  ⟨tr, tr_reachable, trivial, freshValue 0, 3, 4,
    ⟨useEvent, event3, by native_decide⟩, ⟨useEvent, event4, by native_decide⟩, by omega⟩

/-- ... and this witness is exactly what `Linear` rules out. -/
theorem useTwice_witness_not_linear : ¬ Linear Action tr := tr_not_linear

/-- Without `Linear`, `UseOnce` would be false (it holds in Tamarin). -/
theorem useOnce_needs_linear :
    ¬ ∀ tr : ExecTrace, tr.Reachable transition → Restrictions tr →
      ∀ (i : Bytes) (a b : Nat),
        ActionAt tr a (LAction.user (Action.Use i)) →
        ActionAt tr b (LAction.user (Action.Use i)) → a = b := by
  intro h
  have := h tr tr_reachable trivial (freshValue 0) 3 4
    ⟨useEvent, event3, by native_decide⟩ ⟨useEvent, event4, by native_decide⟩
  omega

end Token.Tests
