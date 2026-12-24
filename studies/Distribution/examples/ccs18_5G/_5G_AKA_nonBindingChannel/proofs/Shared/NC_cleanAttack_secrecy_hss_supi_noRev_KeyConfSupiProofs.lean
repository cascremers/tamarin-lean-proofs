import Generated.Correspondence.Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel.proofs.Shared.NC_cleanAttack_secrecy_hss_supi_noRev
import Generated.SemanticResults.Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel.proofs.Shared.NC_cleanAttack_secrecy_hss_supi_noRev_LabelProofs

open DY Tamarin

namespace «5G_aka»

-- Use the named trace on the DyLean side of the correspondence.
local instance : DY.ExecTrace.Def := ⟨TracePart.Exec⟩

theorem noninjectiveagreement_ue_hss_keyConf_supi_noKeyRev_semantics :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV deep noninjectiveagreement_ue_hss_keyConf_supi_noKeyRev.deep := by
  apply noninjectiveagreement_ue_hss_keyConf_supi_noKeyRev.semantics_iff.2
  intro tr h _ _ a b t i event
  obtain ⟨trP, rfl, inv⟩ := reachable_invariantF rules rules_ok tr h
  exact (commit_agree inv (.inr rfl) event).1 t (.inr (.inr rfl))

-- The corpus audit also checks the original named proposition.
theorem noninjectiveagreement_ue_hss_keyConf_supi_noKeyRev_proof : noninjectiveagreement_ue_hss_keyConf_supi_noKeyRev :=
  noninjectiveagreement_ue_hss_keyConf_supi_noKeyRev.semantics_iff.1 noninjectiveagreement_ue_hss_keyConf_supi_noKeyRev_semantics

end «5G_aka»
