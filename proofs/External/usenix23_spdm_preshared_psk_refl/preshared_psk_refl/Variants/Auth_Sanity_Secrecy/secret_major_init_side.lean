import External.usenix23_spdm_preshared_psk_refl.preshared_psk_refl.Variants.Auth_Sanity_Secrecy.PskProtection

namespace spdm_psk_refl.secret_major_init_side
open Tamarin.Semantics PskProtection

theorem proof : spdm_psk_refl.secret_major_init_side := by
  intro tr adm θ _ sid _ tid _ oidI _ oidR _ secret _ t event ⟨u,known⟩
  obtain ⟨ex,valid,rfl⟩ := adm.1
  have publicKey := network valid (k := cls secret) known
  obtain ⟨ep,he,σ,i,fire,_,eq⟩ := Execution.fired_of_action (T := T) valid
    (f := ⟨"SesssionMajorSecretInit",false,[cls sid,cls tid,cls oidI,cls oidR,cls secret]⟩) event
  change ep ∈ [(R[21],R[21].actions[5])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨src,hs,τ,j,_,prior,same⟩ := fire.origin valid R[21].premises[0] (List.getElem_mem ..)
  have stage := congrArg (fun f => f.args[15]?) same
  have field := (congrArg (fun f => f.args[11]?) same).trans
    (congrArg (fun f => f.args[4]?) eq)
  change src ∈ [(R[13],R[13].conclusions[1]), (R[15],R[15].conclusions[0]), (R[19],R[19].conclusions[0])] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact distinctFreeMessages (.pub "START_KE".toUTF8) (.pub "FINISH_KE".toUTF8)
      rfl rfl (by decide) (Option.some.inj stage)
  · exact distinctFreeMessages (.pub "WAIT_KEY_RESP".toUTF8) (.pub "FINISH_KE".toUTF8)
      rfl rfl (by decide) (Option.some.inj stage)
  · have key := protectedKey valid prior R[19].premises[1] (List.getElem_mem ..) rfl
      (k := cls (τ ⟨"key",.fresh⟩)) rfl
    change some (cls (.app "hmac" [τ ⟨"key",.fresh⟩,.pub "salt_o".toUTF8])) = some (cls secret) at field
    rw [← Option.some.inj field] at publicKey
    exact Bool.noConfusion (publicKey.symm.trans key)

#tamarin_check_axioms proof
end spdm_psk_refl.secret_major_init_side
