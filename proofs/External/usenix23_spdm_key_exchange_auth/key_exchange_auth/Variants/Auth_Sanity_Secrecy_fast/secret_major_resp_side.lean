import External.usenix23_spdm_key_exchange_auth.key_exchange_auth.Variants.Auth_Sanity_Secrecy_fast.ResponderSecret

namespace spdm_kex.secret_major_resp_side
open Tamarin.Semantics GroundExecution Certificates SignedRecord HandshakeSecrets StatePhases
open RootProtection (T E cls)
open PeerCredentials (row)

theorem proof : spdm_kex.secret_major_resp_side := by
  rintro tr adm θ _ sid _ tid _ oidI _ oidR _ pk _ secret _ owner _ ltk _ t u ⟨event,honest⟩ ⟨k,known⟩
  obtain ⟨ex,valid,rfl⟩ := adm.1
  obtain ⟨ep,he,σ,i,fire,_,eq⟩ := Execution.fired_of_action valid
    (f := row "SesssionMajorSecretRespAuth" [cls sid,cls tid,cls oidI,cls oidR,cls pk,cls secret]) event
  change ep ∈ [(R[28],R[28].actions[7])] at he
  obtain rfl := List.mem_singleton.mp he
  have peer : cls (v σ "somepkI") = cls pk := Option.some.inj (col eq 4)
  have hidden := ResponderSecret.keyProtected valid adm fire (oid := cls owner) (ltk := cls ltk) (j := u) honest peer
  have selected : cls (v σ "handshake_secret") = cls secret := Option.some.inj (col eq 5)
  unfold Protected at hidden
  rw [selected] at hidden
  exact Bool.noConfusion (hidden.symm.trans ((HandshakeNetwork.network valid (x := cls secret) known []).2))

#tamarin_check_axioms proof
end spdm_kex.secret_major_resp_side
