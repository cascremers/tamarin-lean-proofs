import Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel.proofs.Shared.InjectiveAgreement.Correspondence.NC_cleanAttack_injectiveagreement_seaf_ue_supi_noRev
import Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel.proofs.Shared.ExportedModels.AkaExportUe

open DY Tamarin
open Tamarin.Notation

namespace «5G_aka»

/-- Key confirmation authenticates the HSS run on this key. Two such commits
would use the same subscriber counter and consume the same linear UE state. -/
theorem injectiveagreement_ue_hss_kseaf_keyConf_noKeyRev_semantics :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV deep injectiveagreement_ue_hss_kseaf_keyConf_noKeyRev.deep := by
  apply injectiveagreement_ue_hss_kseaf_keyConf_noKeyRev.semantics_iff.2
  intro tr h lin _ a b key i hi
  obtain ⟨es, eq, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 (eq ▸ lin)
  obtain ⟨trP, rfl, inv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨ri, hri, _, hc⟩ := act_inv inv hi
  rcases hc.2 key rfl with ⟨j, run⟩ | ⟨X, k, r, rev, honest⟩
  · rw [Trace.erase_prefix] at run
    obtain ⟨prior, running⟩ := actionAt_prefix run
    refine .inl ⟨j, ⟨running, prior⟩, ?_⟩
    rintro ⟨a', b', i', other, ne⟩
    exact ne (Orig.ue_conf_unique inv trace_disjoint hes hl eq (Orig.one_use hes hl)
      (eq ▸ other) (eq ▸ hi))
  · exact .inr ⟨X, k, r, act_full rev, ri, hri, honest⟩

-- The corpus audit also checks the original named proposition.
theorem injectiveagreement_ue_hss_kseaf_keyConf_noKeyRev_proof : injectiveagreement_ue_hss_kseaf_keyConf_noKeyRev :=
  injectiveagreement_ue_hss_kseaf_keyConf_noKeyRev.semantics_iff.1 injectiveagreement_ue_hss_kseaf_keyConf_noKeyRev_semantics

end «5G_aka»
