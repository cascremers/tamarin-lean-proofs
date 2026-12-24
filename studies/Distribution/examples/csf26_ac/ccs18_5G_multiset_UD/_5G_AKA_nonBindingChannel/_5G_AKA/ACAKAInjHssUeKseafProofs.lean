/-
  `injectiveagreement_hss_ue_kseaf_noKeyRev` for
  `examples/csf26-ac/ccs18-5G-multiset-UD/5G-AKA-nonBindingChannel/5G_AKA.spthy`.
-/
import Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_nonBindingChannel._5G_AKA.Theory
import Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_nonBindingChannel._5G_AKA.ACAKAExportHelpers

open DY Tamarin
open Tamarin.Notation

namespace «5G_aka»

open AE

theorem injectiveagreement_hss_ue_kseaf_noKeyRev_proof : injectiveagreement_hss_ue_kseaf_noKeyRev := by
  intro tr h hlin _ a b t i hi
  have hd : TraceDisjoint Fact Action := trace_disjoint
  obtain ⟨es, hes_eq, hes⟩ := build_of_reachable hd h
  have hl : LinearE es := (linear_build hd es).1 (hes_eq ▸ hlin)
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨ri, hri, -, hinvc⟩ := act_inv hinv hi
  have hok : commitOk a b ⟪pub "HSS", pub "UE", ⟪pub "K_seaf", t⟫⟫ ri.actions (trP.prefix i).erase := hinvc
  rcases hok.2.2.2.1 t rfl with ⟨k, R, sn, Sqn, S, j, j1, j2, rfl, hj, hj1, hj2⟩ | ⟨X, key, r, hr, hX⟩
  · have hAU := Orig.src_unique hd hes hl (hes_eq ▸ act_full hj1) (hes_eq ▸ act_full hj2)
    have hS : S = Sqn := by
      have e1 := tuple_inj_of_free pair_free (by simp) hAU
      simp only [List.cons.injEq, and_true] at e1
      rw [hf1, hf1] at e1
      have e2 := (node_inj e1.2).2
      simp only [List.cons.injEq, and_true, true_and] at e2
      have e3 := tuple_inj_of_free pair_free (xs := [S, R]) (ys := [Sqn, R]) (by simp) e2
      simp only [List.cons.injEq, and_true] at e3
      exact e3
    subst hS
    refine .inl ⟨j, ⟨act_full hj, ?_⟩, ?_⟩
    · obtain ⟨rj, hrj, -⟩ := hj
      have hlen := Trace.lt_length_of_eventLoggedAt _ _ _ hrj
      rw [Trace.length_erase, Trace.length_prefix] at hlen
      omega
    · rintro ⟨a2, b2, i2, hi2, hne⟩
      exact hne (Orig.hss_kseaf_unique hd hes hl (hes_eq ▸ hi) (hes_eq ▸ hi2)).symm
  · exact .inr ⟨X, key, r, act_full hr, ri, hri, hX⟩

end «5G_aka»
