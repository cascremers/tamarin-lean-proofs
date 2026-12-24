import External.usenix23_spdm_preshared_pk_auth.preshared_pk_auth.Variants.Auth_Sanity.ResponderSecret

namespace spdm_pk_auth.secret_major_resp_side
open Tamarin.Semantics GroundExecution PeerCredentials SignedRecord HandshakeSecrets StatePhases

theorem proof : spdm_pk_auth.secret_major_resp_side := by
  rintro tr adm θ _ sid _ tid _ oidI _ oidR _ pk _ secret _ t event ⟨k,known⟩
  obtain ⟨ex,valid,rfl⟩ := adm.1
  obtain ⟨ep,he,σ,i,fire,_,eq⟩ := Execution.fired_of_action valid
    (f := row "SesssionMajorSecretResp" [cls sid,cls tid,cls oidI,cls oidR,cls pk,cls secret]) event
  change ep ∈ [(R[18],R[18].actions[6])] at he
  obtain rfl := List.mem_singleton.mp he
  have hidden := ResponderSecret.hidden valid adm fire
  have selected : cls (v σ "handshake_secret") = cls secret := Option.some.inj (col eq 5)
  unfold Protected at hidden
  rw [selected] at hidden
  exact Bool.noConfusion (hidden.symm.trans ((HandshakeNetwork.network valid (x := cls secret) known []).2))

#tamarin_check_axioms proof
end spdm_pk_auth.secret_major_resp_side
