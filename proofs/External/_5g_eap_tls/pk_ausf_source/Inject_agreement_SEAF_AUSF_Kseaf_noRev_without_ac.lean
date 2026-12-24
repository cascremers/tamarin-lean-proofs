import External._5g_eap_tls.pk_ausf_source.SeafAgreement

namespace «5G_EAP_TLS».Inject_agreement_SEAF_AUSF_Kseaf_noRev_without_ac
open Tamarin.Semantics

theorem proof : «5G_EAP_TLS».Inject_agreement_SEAF_AUSF_Kseaf_noRev_without_ac := by
  intro tr adm θ _ seaf _ ausf _ key _ i commit
  obtain ⟨ex,valid,rfl⟩ := adm.1
  obtain ⟨⟨j,running,lt⟩,unique⟩ := SeafAgreement.agreement valid false (sn := seaf) (au := ausf) (key := key) commit
  refine Or.inl ⟨j,⟨running,lt⟩,?_⟩
  rintro ⟨a,_,b,_,u,other,diff⟩
  exact diff (unique a b u other)

#tamarin_check_axioms proof
end «5G_EAP_TLS».Inject_agreement_SEAF_AUSF_Kseaf_noRev_without_ac
