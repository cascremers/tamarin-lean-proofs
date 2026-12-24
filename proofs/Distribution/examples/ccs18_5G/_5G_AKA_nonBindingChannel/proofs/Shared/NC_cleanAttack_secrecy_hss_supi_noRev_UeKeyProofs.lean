import Generated.Correspondence.Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel.proofs.Shared.NC_cleanAttack_secrecy_hss_supi_noRev
import Generated.SemanticResults.Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel.proofs.Shared.NC_cleanAttack_secrecy_hss_supi_noRev_LabelProofs

open DY Tamarin

namespace «5G_aka»

-- Use the named trace on the DyLean side of the correspondence.
local instance : DY.ExecTrace.Def := ⟨TracePart.Exec⟩

theorem secrecy_ue_kseaf_noKeyRev_noChanRev_semantics :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV deep secrecy_ue_kseaf_noKeyRev_noChanRev.deep := by
  apply secrecy_ue_kseaf_noKeyRev_noChanRev.semantics_iff.2
  intro tr h _ _ supi key i event
  obtain ⟨trP, rfl, inv⟩ := reachable_invariantF rules rules_ok tr h
  rcases secret_key inv event with (secret | channel) | reveal
  · exact .inl (.inl secret)
  · exact .inr channel
  · exact .inl (.inr reveal)

-- The corpus audit also checks the original named proposition.
theorem secrecy_ue_kseaf_noKeyRev_noChanRev_proof : secrecy_ue_kseaf_noKeyRev_noChanRev :=
  secrecy_ue_kseaf_noKeyRev_noChanRev.semantics_iff.1 secrecy_ue_kseaf_noKeyRev_noChanRev_semantics

end «5G_aka»
