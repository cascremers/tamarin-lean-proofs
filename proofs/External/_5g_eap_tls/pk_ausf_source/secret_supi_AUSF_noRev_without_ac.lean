import External._5g_eap_tls.pk_ausf_source.SubscriberSecrecy

namespace «5G_EAP_TLS».secret_supi_AUSF_noRev_without_ac
open Tamarin.Semantics «5G_EAP_TLS».Channel «5G_EAP_TLS».Subscriber

theorem proof : «5G_EAP_TLS».secret_supi_AUSF_noRev_without_ac := by
  intro tr adm θ _ n built i seen
  by_cases known : ∃ j, tr.actionOccursAt (row "K" [cls n]) j
  · obtain ⟨j,h⟩ := known
    obtain ⟨t,reveal⟩ := revealOfKnowledge adm.1 (Registration.Secret_supiAUSF adm.1 seen) h
    have honest := Theory.coaction_prefix adm.1 "Secret_supiAUSF" "Honest" 1 (by decide +kernel) seen
    exact Or.inr ⟨n,built,t,reveal,honest⟩
  · exact Or.inl known

#tamarin_check_axioms proof
end «5G_EAP_TLS».secret_supi_AUSF_noRev_without_ac
