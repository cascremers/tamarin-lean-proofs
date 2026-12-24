import External._5g_eap_tls.pk_ausf_source.UniqueConfirmation

namespace «5G_EAP_TLS».Inject_agreement_UE_SEAF_Kseaf_noRev
open Tamarin.Semantics

theorem proof : «5G_EAP_TLS».Inject_agreement_UE_SEAF_Kseaf_noRev := by
  intro tr adm θ _ localId _ peerId _ key _ i commit
  obtain ⟨ex,valid,rfl⟩ := adm.1
  rcases UniqueConfirmation.agreement valid adm .ueSeaf (a := localId) (b := peerId) (k := key) commit with
    ⟨⟨j,running,lt⟩,unique⟩ | leak
  · refine Or.inl ⟨j,⟨running,lt⟩,?_⟩
    rintro ⟨a,_,b,_,u,other,diff⟩
    exact diff (unique a b u other)
  · exact Or.inr leak

#tamarin_check_axioms proof
end «5G_EAP_TLS».Inject_agreement_UE_SEAF_Kseaf_noRev
