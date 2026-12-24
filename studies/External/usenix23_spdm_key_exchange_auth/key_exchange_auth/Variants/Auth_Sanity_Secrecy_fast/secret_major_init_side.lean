import External.usenix23_spdm_key_exchange_auth.key_exchange_auth.Variants.Auth_Sanity_Secrecy_fast.InitiatorSecret

namespace spdm_kex.secret_major_init_side
open Tamarin.Semantics GroundExecution Certificates SignedRecord HandshakeSecrets StatePhases
open RootProtection (T E cls)
open PeerCredentials (row)

theorem proof : spdm_kex.secret_major_init_side := by
  rintro tr adm θ _ sid _ tid _ oidI _ oidR _ pk _ secret _ owner _ ltk _ t u ⟨event,honest⟩ ⟨k,known⟩
  obtain ⟨ex,valid,rfl⟩ := adm.1
  obtain ⟨ep,he,σ,i,fire,_,eq⟩ := Execution.fired_of_action valid
    (f := row "SesssionMajorSecretInit" [cls sid,cls tid,cls oidI,cls oidR,cls pk,cls secret]) event
  change ep ∈ [(R[20],R[20].actions[5]),(R[29],R[29].actions[4])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  have session : InitiatorSecret.Run ex i (cls pk) (cls secret) := by
    rcases he with rfl | rfl
    · obtain ⟨τ,j,lt,start,peer,chosen⟩ := InitiatorSecret.finish valid fire
      exact ⟨τ,j,lt,start,peer.trans (Option.some.inj (col eq 4)),chosen.trans (Option.some.inj (col eq 5))⟩
    · obtain ⟨τ,j,lt,start,peer,chosen⟩ := InitiatorSecret.authenticatedFinish valid fire
      exact ⟨τ,j,lt,start,peer.trans (Option.some.inj (col eq 4)),chosen.trans (Option.some.inj (col eq 5))⟩
  obtain ⟨τ,j,_,start,peer,chosen⟩ := session
  have hidden := InitiatorSecret.keyProtected valid adm start (oid := cls owner) (ltk := cls ltk) (j := u) honest peer
  unfold Protected at hidden
  rw [chosen] at hidden
  exact Bool.noConfusion (hidden.symm.trans ((HandshakeNetwork.network valid (x := cls secret) known []).2))

#tamarin_check_axioms proof
end spdm_kex.secret_major_init_side
