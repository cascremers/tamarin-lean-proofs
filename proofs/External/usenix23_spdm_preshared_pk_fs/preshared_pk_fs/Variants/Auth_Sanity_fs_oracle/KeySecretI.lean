import External.usenix23_spdm_preshared_pk_fs.preshared_pk_fs.Variants.Auth_Sanity_fs_oracle.KeyHistory

namespace spdm_pk_fs.KeySecretI
open Tamarin.Semantics GroundExecution spdm_pk_auth PeerCredentials SignedRecord HandshakeSecrets KeyHistory

theorem proof : spdm_pk_fs.KeySecretI := by
  rintro tr adm θ _ sid _ tid _ kuid _ bind _ x _ y _ t ⟨seen,absent⟩ ⟨k,known⟩
  have admissible := unrestricted adm
  obtain ⟨ex,valid,rfl⟩ := admissible.1
  have safe := clean valid (by
    intro a b c d e u ha hb hc hd he act
    exact absent ⟨a,ha,b,hb,c,hc,d,hd,e,he,u,act⟩)
  have hidden := Execution.valid_action_invariant valid (invariant ex)
    (preserves valid admissible safe) seen (cls x) (List.mem_singleton_self _)
  exact Bool.noConfusion (hidden.symm.trans ((HandshakeNetwork.network valid (x := cls x) known []).2))

#tamarin_check_axioms proof
end spdm_pk_fs.KeySecretI
