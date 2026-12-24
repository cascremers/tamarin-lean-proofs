import Generated.Correspondence.Distribution.examples.ccs18_5G._5G_AKA_bindingChannel._5G_AKA.Theory
import Generated.SemanticResults.Distribution.examples.ccs18_5G._5G_AKA_bindingChannel._5G_AKA.AKABindLabelProofs

open DY Tamarin
open Tamarin.Notation

namespace «5G_aka»

-- Use the named trace on the DyLean side of the correspondence.
local instance : DY.ExecTrace.Def := ⟨TracePart.Exec⟩

namespace Confirmation

private theorem nodeEq {f g : String} {a b : List Bytes} : node f a = node g b ↔ f = g ∧ a = b :=
  ⟨node_inj, fun ⟨h₁, h₂⟩ => h₁ ▸ h₂ ▸ rfl⟩

private theorem singletonTuple (x : Bytes) : tuple sig [x] = x := rfl

/-- The confirmation consumes the linear state stored immediately after the commit.
Both steps name precisely the same honest parties. -/
private theorem beforeConfirmation {es : List (Entry Fact Action)} (hes : ReachableE rules es)
    {a b key : Bytes} {i : Nat}
    (hi : ActionAt (build es) i (.user (Action.CommitConf a b ⟪pub "SEAF", pub "UE", ⟪pub "K_seaf", key⟫⟫))) :
    ∃ j, j < i ∧
      ActionAt (build es) j (.user (Action.Commit a b ⟪pub "SEAF", pub "UE", ⟪pub "K_seaf", key⟫⟫)) ∧
      (∀ X, ActionAt (build es) j (.user (Action.Honest X)) →
            ActionAt (build es) i (.user (Action.Honest X))) ∧
      ∃ pre σ u, StepAt rules es pre seaf_key_confirmation_check σ [j + 1, u] ∧
        i = pre.length + seaf_key_confirmation_check.nFresh := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build trace_disjoint es i _).1 hi
  obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
  act_origin hact <;>
    simp only [tuple_cons sig_known rfl, singletonTuple, nodeEq, List.cons.injEq, pub_eq_pub] at hact <;>
    simp at hact
  obtain ⟨rfl, rfl, rfl⟩ := hact
  have hlen : hs.length = 2 := by
    have := hstep.checks.1
    simpa [seaf_key_confirmation_check] using this
  match hs, hlen, hstep with
  | [x, u], _, step =>
    obtain ⟨prior, stored⟩ := step.prem _ (List.getElem_mem (n := 0) (by simp [seaf_key_confirmation_check]))
    simp only [seaf_key_confirmation_check, List.zip_cons_cons, List.zip_nil_right,
      List.getElem_cons_zero, Prem.fact] at stored prior
    obtain ⟨p, τ, us, origin, rfl, -, sn, -, -, hn, -, -, k, supi, -⟩ := origin_St_4_SEAF hes stored
    refine ⟨p.length + seaf_receive_aca.nFresh, by omega, ?_, ?_, pre, σ, u, step, rfl⟩
    · exact (actionAt_build trace_disjoint es _ _).2 ⟨_, origin.event, by
        simp [Rule.instAt, mkInstance, seaf_receive_aca, sn, supi, k]⟩
    · intro X honest
      obtain ⟨inst, eq, mem⟩ := (actionAt_build trace_disjoint es _ _).1 honest
      rw [origin.event] at eq
      cases eq
      apply (actionAt_build trace_disjoint es _ _).2
      refine ⟨_, step.event, ?_⟩
      simpa [Rule.instAt, mkInstance, seaf_key_confirmation_check, seaf_receive_aca, sn, hn, supi] using mem

end Confirmation

theorem injectiveagreement_seaf_ue_kseaf_keyConf_noKeyRev_noChanRev_semantics :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV deep injectiveagreement_seaf_ue_kseaf_keyConf_noKeyRev_noChanRev.deep := by
  apply injectiveagreement_seaf_ue_kseaf_keyConf_noKeyRev_noChanRev.semantics_iff.2
  intro tr h lin restr a b key i hi
  obtain ⟨es, eq, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 (eq ▸ lin)
  subst tr
  obtain ⟨j, lt, commit, honest, pre, σ, u, step, time⟩ := Confirmation.beforeConfirmation hes hi
  rcases (injectiveagreement_seaf_ue_kseaf_noKeyRev_noChanRev.semantics_iff.1 injectiveagreement_seaf_ue_kseaf_noKeyRev_noChanRev.holds) (build es) h lin restr a b key j commit with
    ⟨r, run, earlier, unique⟩ | ⟨X, k, q, rev, hX⟩ | ⟨X, q, rev, hX⟩
  · refine .inl ⟨r, run, Nat.lt_trans earlier lt, ?_⟩
    rintro ⟨a', b', i', other, ne⟩
    obtain ⟨j', _, commit', _, pre', σ', u', step', time'⟩ := Confirmation.beforeConfirmation hes other
    have same : j' = j := by
      apply Classical.byContradiction
      intro diff
      exact unique ⟨a', b', j', commit', diff⟩
    subst j'
    have len := step.same_of_linear hl step' (k := 0) (u := j + 1)
      (by simp [Rule.instAt, mkInstance, seaf_key_confirmation_check, Prem.isLinear])
      (by simp [Rule.instAt, mkInstance, seaf_key_confirmation_check, Prem.isLinear])
    exact ne (by omega)
  · exact .inr (.inl ⟨X, k, q, rev, honest X hX⟩)
  · exact .inr (.inr ⟨X, q, rev, honest X hX⟩)

-- The corpus audit also checks the original named proposition.
theorem injectiveagreement_seaf_ue_kseaf_keyConf_noKeyRev_noChanRev_proof : injectiveagreement_seaf_ue_kseaf_keyConf_noKeyRev_noChanRev :=
  injectiveagreement_seaf_ue_kseaf_keyConf_noKeyRev_noChanRev.semantics_iff.1 injectiveagreement_seaf_ue_kseaf_keyConf_noKeyRev_noChanRev_semantics

end «5G_aka»
