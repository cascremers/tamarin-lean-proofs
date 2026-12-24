import External._5g_eap_tls.pk_ausf_source.ConfirmationRunning

namespace «5G_EAP_TLS».Weak_agreement_SEAF_UE_noRev
open Tamarin.Semantics

theorem proof : «5G_EAP_TLS».Weak_agreement_SEAF_UE_noRev := by
  intro tr adm θ _ localId _ peerId _ value _ i commit
  obtain ⟨ex,valid,rfl⟩ := adm.1
  exact ConfirmationRunning.weak valid adm .seafUe (a := localId) (b := peerId) (x := value) commit

#tamarin_check_axioms proof
end «5G_EAP_TLS».Weak_agreement_SEAF_UE_noRev
