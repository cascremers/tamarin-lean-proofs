import External._5g_eap_tls.pk_ausf_source.NetworkKnowledge

namespace «5G_EAP_TLS».Subscriber
open Tamarin.Semantics «5G_EAP_TLS».Channel

/-- A registered identifier on the public network requires the UE reveal for
that very identifier. -/
theorem revealOfKnowledge {tr : Trace FV PV E} (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    {x : M} (registered : «5G_EAP_TLS».Registration.Registered tr x)
    {j : Rat} (known : tr.actionOccursAt (row "K" [cls x]) j) :
    ∃ t, tr.actionOccursAt (row "Reveal" [cls (pair (lit "UE") x)]) t := by
  obtain ⟨ex,ok,rfl⟩ := valid
  apply Classical.byContradiction
  intro absent
  let C : Context ex := ⟨ok,x,registered,fun t h => absent ⟨t,h⟩⟩
  have visible :=  knowledgePublic C known
  have secret := C.targetSecret
  change C.view (cls x) = .secret at secret
  rw [secret] at visible
  exact visible

end «5G_EAP_TLS».Subscriber
