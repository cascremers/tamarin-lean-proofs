import External._5g_eap_tls.pk_ausf_source.ServerHandsetAgreement

namespace «5G_EAP_TLS».Weak_agreement_AUSF_UE_noRev_without_ac
open Tamarin.Semantics

theorem proof : «5G_EAP_TLS».Weak_agreement_AUSF_UE_noRev_without_ac := by
  intro tr adm θ _ ausf _ ue sub data _ i seen
  obtain ⟨ex,valid,rfl⟩ := adm.1
  rcases ServerHandsetAgreement.agreement valid adm false (au := ausf) (ue := ue) (data := data) seen with
    run | ⟨u,reveal,honest⟩
  · exact Or.inl run
  · exact Or.inr ⟨ue,sub,u,reveal,honest⟩

#tamarin_check_axioms proof
end «5G_EAP_TLS».Weak_agreement_AUSF_UE_noRev_without_ac
