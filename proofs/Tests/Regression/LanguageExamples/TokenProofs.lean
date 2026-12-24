/-
  Proof support: the `Token` toy's lemma `UseOnce` (design document §4.1), proven end to
  end on the generated theory with the invariants on stored facts
  (`TamarinDyLean/Traces/Origin.lean`), and its L2 form (`TamarinDyLean/Traces/L2.lean`).

  The proofs assume that DyLean's trace entries are disjoint (`TraceDisjoint`).
-/
import Regression.LanguageExamples.Token
import TamarinDyLean.Traces.Origin

open DY Tamarin

namespace Token.Proofs

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

open Token

/-- The `Token` toy's lemma `UseOnce` (design document §4.1), proven: each `Use(i)`
    consumes a `Token(i)` fact, which only `Init` stores, right after the fresh value `i`
    that it generates. So both instances consume the same handle, and `Linear` makes them
    the same instance. -/
theorem useOnce : UseOnce := by
  have hd : TraceDisjoint Fact Action := trace_disjoint
  intro tr hr hlin _ i a b ⟨ha, hb⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable hd hr
  have hl := (linear_build hd es).1 hlin
  -- a `Use(i)` event consumes the handle of a `Token(i)` fact
  have key : ∀ x, ActionAt (build es) x (.user (Action.Use i)) →
      ∃ ri h, es[x]? = some (.ev ri) ∧ ri.linear = [h] ∧ es[h]? = some (.st (.user (Fact.Token i))) := by
    intro x hx
    obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es x _).1 hx
    obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
    rcases mem_rules hstep.mem with rfl | rfl
    · simp [Init] at hact
    · simp only [Use, List.mem_singleton, Action.Use.injEq] at hact
      subst hact
      have hl1 : hs.length = 1 := by have := hstep.checks.1; simpa [Use] using this
      match hs, hl1 with
      | [h], _ =>
        refine ⟨_, h, hri, by simp [Rule.instAt, mkInstance, Use, Prem.isLinear], ?_⟩
        exact (hstep.prem (Prem.linear (.user (Fact.Token σ.i)), h) (by simp [Use])).2
  -- a `Token(i)` fact is stored two entries after the random value `i`
  have tok : ∀ h, es[h]? = some (.st (.user (Fact.Token i))) → ∃ t, i = freshValue t 32 ∧ h = t + 2 := by
    intro h hh
    obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hh
    rcases mem_rules hstep.mem with rfl | rfl
    · simp only [Init, List.length_cons, List.length_nil] at hc hf
      obtain rfl : c = 0 := by omega
      simp only [List.getElem_cons_zero, Fact.Token.injEq] at hf
      refine ⟨pre.length, ?_, by simp [Init]⟩
      (rw [← hf]; try dsimp only [Init.i]; rw [freshVec_get _ _ 0 (by decide)])
      rfl
    · simp [Use] at hc
  obtain ⟨ra, ha', hra, hla, hta⟩ := key a ha
  obtain ⟨rb, hb', hrb, hlb, htb⟩ := key b hb
  obtain ⟨ta, eia, rfl⟩ := tok _ hta
  obtain ⟨tb, eib, rfl⟩ := tok _ htb
  obtain rfl : ta = tb := (freshValue_inj₂ (eia.symm.trans eib)).1
  exact (hl a b 0 0 (ta + 2) ra rb hra hrb (by simp [hla]) (by simp [hlb])).1

/-- The same lemma for the L2 form of the theory, whose traces are linear by
    construction (`reachableL2_iff`). -/
theorem useOnce_L2 (hd : TraceDisjoint Fact Action) :
    ∀ tr, tr.Reachable (theoryTransitionL2 rules) →
      ∀ (i : DY.Bytes) (a b : Nat), ActionAt tr a (.user (Action.Use i)) ∧
        ActionAt tr b (.user (Action.Use i)) → a = b := by
  intro tr hr
  obtain ⟨hr1, hlin⟩ := (reachableL2_iff hd rules tr).1 hr
  exact useOnce tr hr1 hlin trivial

end Token.Proofs
