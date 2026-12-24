import External._5g_eap_tls.pk_ausf_source.SessionKeyProtection

namespace «5G_EAP_TLS».secret_Kseaf_AUSF_noRev_without_ac
open Tamarin.Semantics «5G_EAP_TLS».Channel «5G_EAP_TLS».SessionKeyBudget «5G_EAP_TLS».SessionKeyOrigin

theorem proof : «5G_EAP_TLS».secret_Kseaf_AUSF_noRev_without_ac := by
  intro tr adm θ _ n _ t seen
  by_cases known : ∃ u, tr.actionOccursAt (row "K" [cls n]) u
  · obtain ⟨u,knowledge⟩ := known
    obtain ⟨ex,valid,rfl⟩ := adm.1
    obtain ⟨ep,he,σ,i,fire,rfl,eq⟩ := Execution.fired_of_action valid seen
    change ep ∈ [(R[28],R[28].actions[1])] at he
    obtain rfl := List.mem_singleton.mp he
    have same : cls (kdf (v σ "Ksession") (v σ "idSN")) = cls n :=
      Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) eq)
    have protectedKey := SessionKeyProtection.server valid adm fire
    rw [same] at protectedKey
    exact Or.inr (SessionKeyProtection.reveal adm (au := v σ "idAUSF") (sub := v σ "supi") protectedKey knowledge
      ((fire.firingAt valid).action R[28].actions[9] (List.getElem_mem ..))
      ((fire.firingAt valid).action R[28].actions[7] (List.getElem_mem ..)))
  · exact Or.inl known

#tamarin_check_axioms proof
end «5G_EAP_TLS».secret_Kseaf_AUSF_noRev_without_ac
