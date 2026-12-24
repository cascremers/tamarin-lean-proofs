/-
  Proof support (stage 6, D31): lemmas of the Tamarin book, proven end to end on the
  generated theory `CombinedRestrictions`: `ChoiceInvariant` with the origin of events
  (`TamarinDyLean/Traces/Bridges.lean`), and the lemma `CombinedRestrictions` with the invariants
  on stored facts (`TamarinDyLean/Traces/Origin.lean`).

  The proofs assume that DyLean's trace entries are disjoint (`EntriesDisjoint`, or its
  extension `TraceDisjoint`).
-/
import Regression.LanguageExamples.CombinedRestrictions
import TamarinDyLean.Traces.Bridges
import TamarinDyLean.Traces.Origin

open DY Tamarin

namespace CombinedRestrictions.Proofs

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

open CombinedRestrictions

/-- The book's lemma `ChoiceInvariant`, proven: an action `Choice(x)` is logged only by an
    instance of `MakeChoice`, which logs `Restr_MakeChoice_1(x, x)` at the same position, and
    the restriction generated from its `_restrict` gives the disjunction. -/
theorem choiceInvariant : ChoiceInvariant := by
  have hd : EntriesDisjoint Fact Action := trace_disjoint.entries
  intro tr hr _ hrestr x i ⟨ri, hev, hmem⟩
  rcases event_origin hd [MakeChoice, AfterChoice] tr hr i ri hev with
    ⟨j, σ, fr, hs, hwf, rfl⟩ | ⟨m, hk⟩
  · match j with
    | ⟨0, _⟩ =>
      simp only [List.get, mkInstance, MakeChoice, List.map_cons, List.map_nil, List.mem_cons,
        LAction.user.injEq, Action.Choice.injEq, reduceCtorEq, List.not_mem_nil, or_false] at hmem
      subst hmem
      refine hrestr.1 σ.X σ.X i ⟨_, hev, ?_⟩
      simp [mkInstance, MakeChoice]
    | ⟨1, _⟩ => simp [mkInstance, AfterChoice] at hmem
  · rw [hk] at hmem
    simp at hmem

end CombinedRestrictions.Proofs

/-! ## Lemmas that depend on where facts come from (design document §14, item 6) -/

namespace CombinedRestrictions.Proofs

open CombinedRestrictions

/-- The book's lemma `CombinedRestrictions`, proven: `AfterString1()` is logged by an
    instance of `AfterChoice`. That instance consumed `Chosen('string1')`, which only
    `MakeChoice` stores, with `Choice('string1')` at its own position. The restriction
    generated from `AfterChoice`'s `_restrict` gives `Choice('string2')`. -/
theorem combinedRestrictions : CombinedRestrictions := by
  have hd : TraceDisjoint Fact Action := trace_disjoint
  intro tr hr _ hrestr i hi
  obtain ⟨es, rfl, hes⟩ := build_of_reachable hd hr
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es i _).1 hi
  obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
  rcases mem_rules hstep.mem with rfl | rfl
  · simp [MakeChoice] at hact
  · refine ⟨?_, hrestr.2.1 _ ((actionAt_build hd es _ _).2
      ⟨_, hri, by simp [Rule.instAt, mkInstance, AfterChoice]⟩)⟩
    have hl1 : hs.length = 1 := by have := hstep.checks.1; simpa [AfterChoice] using this
    match hs, hl1 with
    | [h], _ =>
      have hp := (hstep.prem (Prem.linear (.user (Fact.Chosen (Tamarin.pub "string1"))), h)
        (by simp [AfterChoice])).2
      obtain ⟨pre', r', σ', hs', c, hc, hstep', hf, -⟩ := fact_origin hes hp
      rcases mem_rules hstep'.mem with rfl | rfl
      · simp only [MakeChoice, List.length_cons, List.length_nil] at hc hf
        obtain rfl : c = 0 := by omega
        simp only [List.getElem_cons_zero, Fact.Chosen.injEq] at hf
        exact ⟨_, (actionAt_build hd es _ _).2 ⟨_, hstep'.event,
          by simp [Rule.instAt, mkInstance, MakeChoice, hf]⟩⟩
      · simp [AfterChoice] at hc

end CombinedRestrictions.Proofs
