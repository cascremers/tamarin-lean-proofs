import Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel.proofs.Shared.InjectiveAgreement.Correspondence.NC_cleanAttack_injectiveagreement_seaf_ue_supi_noRev
import Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel.proofs.Shared.ExportedModels.AkaExportLabelProofs

open DY Tamarin
open Tamarin.Notation

namespace «5G_aka»

theorem noninjectiveagreement_ue_hss_snname_keyConf_noKeyRev_semantics :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV deep noninjectiveagreement_ue_hss_snname_keyConf_noKeyRev.deep := by
  apply noninjectiveagreement_ue_hss_snname_keyConf_noKeyRev.semantics_iff.2
  intro tr h _ _ a b t i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨ri, hri, hmem, hinvc⟩ := act_inv hinv hi
  have hok : commitOk a b ⟪pub "UE", pub "HSS", ⟪pub "snname", t⟫⟫ ri.actions (trP.prefix i).erase := hinvc.1
  rcases hok.2.2.2.2.2 t rfl hmem with ⟨j, hj⟩ | ⟨X, key, r, hr, hX⟩
  · exact .inl ⟨j, act_full hj⟩
  · exact .inr ⟨X, key, r, act_full hr, ri, hri, hX⟩

-- The corpus audit also checks the original named proposition.
theorem noninjectiveagreement_ue_hss_snname_keyConf_noKeyRev_proof : noninjectiveagreement_ue_hss_snname_keyConf_noKeyRev :=
  noninjectiveagreement_ue_hss_snname_keyConf_noKeyRev.semantics_iff.1 noninjectiveagreement_ue_hss_snname_keyConf_noKeyRev_semantics

end «5G_aka»
