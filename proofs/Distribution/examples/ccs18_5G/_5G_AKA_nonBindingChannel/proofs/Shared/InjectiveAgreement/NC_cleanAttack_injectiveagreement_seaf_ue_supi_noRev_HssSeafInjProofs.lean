import Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel.proofs.Shared.InjectiveAgreement.Correspondence.NC_cleanAttack_injectiveagreement_seaf_ue_supi_noRev
import Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel.proofs.Shared.ExportedModels.AkaExportLabelProofs

open DY Tamarin
open Tamarin.Notation

namespace «5G_aka»

theorem injectiveagreement_hss_seaf_kseaf_noChanRev_semantics :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV deep injectiveagreement_hss_seaf_kseaf_noChanRev.deep := by
  apply injectiveagreement_hss_seaf_kseaf_noChanRev.semantics_iff.2
  intro tr h hlin _ a b t i hi
  have hd : TraceDisjoint Fact Action := trace_disjoint
  obtain ⟨es, hes_eq, hes⟩ := build_of_reachable hd h
  have hl : LinearE es := (linear_build hd es).1 (hes_eq ▸ hlin)
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨ri, hri, -, hinvc⟩ := act_inv hinv hi
  have hok : commitOk a b ⟪pub "HSS", pub "SEAF", ⟪pub "K_seaf", t⟫⟫ ri.actions (trP.prefix i).erase := hinvc
  rcases hok.2.2.2.2.1 t rfl with ⟨k, R, sn, Sqn, S, j, j1, j2, rfl, hj, hj1, hj2⟩ | ⟨X, ⟨r, hr⟩, hX⟩
  · have hAU := Orig.src_unique hd hes hl (hes_eq ▸ act_full hj1) (hes_eq ▸ act_full hj2)
    have hS : S = Sqn := by
      have e1 := (tuple_inj sig_known rfl (by simp) hAU)
      simp only [List.cons.injEq, and_true] at e1
      rw [hf1, hf1] at e1
      have e2 := (node_inj e1.2).2
      simp only [List.cons.injEq, and_true, true_and] at e2
      have e3 := tuple_inj sig_known rfl (xs := [S, R]) (ys := [Sqn, R]) (by simp) e2
      simp only [List.cons.injEq, and_true] at e3
      exact e3
    subst hS
    refine .inl ⟨j, ⟨act_full hj, ?_⟩, ?_⟩
    · obtain ⟨rj, hrj, -⟩ := hj
      have hlen := Trace.lt_length_of_eventLoggedAt _ _ _ hrj
      rw [Trace.length_erase, Trace.length_prefix] at hlen
      omega
    · rintro ⟨a2, b2, i2, hi2, hne⟩
      exact hne (Orig.hss_kseaf_unique_seaf hd hes hl (hes_eq ▸ hi) (hes_eq ▸ hi2)).symm
  · exact .inr ⟨X, r, act_full hr, ri, hri, hX⟩

-- The corpus audit also checks the original named proposition.
theorem injectiveagreement_hss_seaf_kseaf_noChanRev_proof : injectiveagreement_hss_seaf_kseaf_noChanRev :=
  injectiveagreement_hss_seaf_kseaf_noChanRev.semantics_iff.1 injectiveagreement_hss_seaf_kseaf_noChanRev_semantics

end «5G_aka»
