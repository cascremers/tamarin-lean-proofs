import External._5g_eap_tls.pk_ausf_source.HandsetWeakAgreement

namespace «5G_EAP_TLS».Weak_agreement_UE_AUSF_noRev_without_ac
open Tamarin.Semantics

theorem proof : «5G_EAP_TLS».Weak_agreement_UE_AUSF_noRev_without_ac := by
  intro tr adm θ _ ue _ peer _ data _ i seen
  obtain ⟨ex,valid,rfl⟩ := adm.1
  exact HandsetWeakAgreement.agreement valid adm false false (ue := ue) (id := peer) (data := data) seen

#tamarin_check_axioms proof
end «5G_EAP_TLS».Weak_agreement_UE_AUSF_noRev_without_ac
