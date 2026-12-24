import External._5g_eap_tls.pk_ausf_source.UdmAgreement

namespace «5G_EAP_TLS».Weak_agreement_UDM_UE_noRev
open Tamarin.Semantics

theorem proof : «5G_EAP_TLS».Weak_agreement_UDM_UE_noRev := by
  intro tr adm θ _ udm _ ue sub data _ i seen
  obtain ⟨ex,valid,rfl⟩ := adm.1
  rcases UdmAgreement.agreement valid adm true (udm := udm) (ue := ue) (data := data) seen with
    run | ⟨u,reveal,honest⟩
  · exact Or.inl run
  · exact Or.inr ⟨ue,sub,u,reveal,honest⟩

#tamarin_check_axioms proof
end «5G_EAP_TLS».Weak_agreement_UDM_UE_noRev
