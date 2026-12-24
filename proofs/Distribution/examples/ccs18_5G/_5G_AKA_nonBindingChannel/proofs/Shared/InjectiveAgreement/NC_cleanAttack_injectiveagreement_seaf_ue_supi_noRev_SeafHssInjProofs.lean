import Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel.proofs.Shared.InjectiveAgreement.Correspondence.NC_cleanAttack_injectiveagreement_seaf_ue_supi_noRev
import Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel.proofs.Shared.ExportedModels.AkaExportLabelProofs

open DY Tamarin
open Tamarin.Notation

namespace «5G_aka»

theorem injectiveagreement_seaf_hss_kseaf_noKeyRev_noChanRev_semantics :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV deep injectiveagreement_seaf_hss_kseaf_noKeyRev_noChanRev.deep := by
  apply injectiveagreement_seaf_hss_kseaf_noKeyRev_noChanRev.semantics_iff.2
  intro tr h hlin _ a b t i hi
  apply or_assoc.mpr
  have hd : TraceDisjoint Fact Action := trace_disjoint
  obtain ⟨es, hes_eq, hes⟩ := build_of_reachable hd h
  have hl : LinearE es := (linear_build hd es).1 (hes_eq ▸ hlin)
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  have hsec : ActionAt trP.erase i (LAction.user (Action.Secret ⟪pub "SEAF", a⟫ (pub "key") t)) :=
    hes_eq ▸ Orig.aca_secret hd hes hl (hes_eq ▸ hi)
  obtain ⟨ri, hri, -, hinvc⟩ := act_inv hinv hi
  have hok : commitOk a b ⟪pub "SEAF", pub "HSS", ⟪pub "K_seaf", t⟫⟫ ri.actions (trP.prefix i).erase := hinvc
  rcases hok.2.1 t (.inl rfl) with ⟨j, hj⟩ | ⟨X, ⟨r, hr⟩, hX⟩
  · by_cases hu : ∃ a2 b2 i2, ActionAt trP.erase i2
        (LAction.user (Action.Commit a2 b2 ⟪pub "SEAF", pub "HSS", ⟪pub "K_seaf", t⟫⟫)) ∧ ¬i2 = i
    · obtain ⟨a2, b2, i2, hi2, hne⟩ := hu
      rcases Orig.seaf_kseaf_unique hd hes hl (hes_eq ▸ hi) (hes_eq ▸ hi2) with e | ⟨q, rq, R, HX, AU, hq, hm⟩
      · exact absurd e.symm hne
      · have hinj : ActionAt trP.erase q
            (LAction.user (Action.Injected ⟪pub "aia", ⟪R, HX, t, AU⟫⟫)) :=
          hes_eq ▸ (actionAt_build hd es q _).2 ⟨rq, hq, hm⟩
        obtain ⟨_, -, -, hpub0⟩ := act_inv hinv hinj
        have hpub : (⟪pub "aia", ⟪R, HX, t, AU⟫⟫ : Bytes).Publishable (trP.prefix q) := hpub0
        have h4 := tuple_args_publishable sig_known rfl (xs := [pub "aia", ⟪R, HX, t, AU⟫]) hpub (by simp)
          ⟪R, HX, t, AU⟫ (by simp)
        have ht := tuple_args_publishable sig_known rfl (xs := [R, HX, t, AU]) h4 (by simp) t (by simp)
        have hc := corrupt_of_canFlow
          (Label.CanFlow.mono _ _ _ _ (Trace.erase.mono _ _ (Trace.prefix_le trP q)) ht.2)
        rw [label_trP (Bytes.wellFormed_of_invariant _ _ ht.1)] at hc
        rcases secret_key_corrupt hinv hsec hc with ⟨X, r, hr, hX⟩ | ⟨X, key, r, hr, hX⟩
        · exact .inr (.inr ⟨X, r, hr, hX⟩)
        · exact .inr (.inl ⟨X, key, r, hr, hX⟩)
    · refine .inl ⟨j, ⟨act_full hj, ?_⟩, hu⟩
      obtain ⟨rj, hrj, -⟩ := hj
      have hlen := Trace.lt_length_of_eventLoggedAt _ _ _ hrj
      rw [Trace.length_erase, Trace.length_prefix] at hlen
      omega
  · exact .inr (.inr ⟨X, r, act_full hr, ri, hri, hX⟩)

-- The corpus audit also checks the original named proposition.
theorem injectiveagreement_seaf_hss_kseaf_noKeyRev_noChanRev_proof : injectiveagreement_seaf_hss_kseaf_noKeyRev_noChanRev :=
  injectiveagreement_seaf_hss_kseaf_noKeyRev_noChanRev.semantics_iff.1 injectiveagreement_seaf_hss_kseaf_noKeyRev_noChanRev_semantics

end «5G_aka»
