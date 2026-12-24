import External.usenix23_spdm_preshared_pk_auth.preshared_pk_auth.Variants.Auth_Sanity.InitiatorSecret

namespace spdm_pk_auth.secret_major_init_side
open Tamarin.Semantics GroundExecution PeerCredentials SignedRecord HandshakeSecrets StatePhases

theorem proof : spdm_pk_auth.secret_major_init_side := by
  rintro tr adm θ _ sid _ tid _ oidI _ oidR _ pk _ secret _ t event ⟨k,known⟩
  obtain ⟨ex,valid,rfl⟩ := adm.1
  obtain ⟨ep,he,σ,i,fire,_,eq⟩ := Execution.fired_of_action valid
    (f := row "SesssionMajorSecretInit" [cls sid,cls tid,cls oidI,cls oidR,cls pk,cls secret]) event
  change ep ∈ [(R[19],R[19].actions[4])] at he
  obtain rfl := List.mem_singleton.mp he
  have marked : Protected ex (R[19].actions[4].args[5].inst σ) := by
    have hidden := InitiatorSecret.hidden valid adm fire
    change ((DHObservation.marked (view ex (cls (v σ "handshake_secret"))) || false) || false) = true
    unfold Protected at hidden
    rw [hidden]
    rfl
  have selected : cls (R[19].actions[4].args[5].inst σ) = cls secret := Option.some.inj (col eq 5)
  unfold Protected at marked
  rw [selected] at marked
  exact Bool.noConfusion (marked.symm.trans ((HandshakeNetwork.network valid (x := cls secret) known []).2))

#tamarin_check_axioms proof
end spdm_pk_auth.secret_major_init_side
