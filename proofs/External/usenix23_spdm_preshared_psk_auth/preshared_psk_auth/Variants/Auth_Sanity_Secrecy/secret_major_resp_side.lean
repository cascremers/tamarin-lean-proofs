import External.usenix23_spdm_preshared_psk_auth.preshared_psk_auth.Variants.Auth_Sanity_Secrecy.PskProtection

namespace spdm_psk_auth.secret_major_resp_side
open Tamarin.Semantics PskProtection

theorem proof : spdm_psk_auth.secret_major_resp_side := by
  intro tr adm θ _ sid _ tid _ oidI _ oidR _ secret _ t event ⟨u,known⟩
  obtain ⟨ex,valid,rfl⟩ := adm.1
  have publicKey := network valid (k := cls secret) known
  obtain ⟨ep,he,σ,i,fire,_,eq⟩ := Execution.fired_of_action (T := T) valid
    (f := ⟨"SesssionMajorSecretResp",false,[cls sid,cls tid,cls oidI,cls oidR,cls secret]⟩) event
  change ep ∈ [(R[20],R[20].actions[8])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨src,hs,τ,j,_,prior,same⟩ := fire.origin valid R[20].premises[0] (List.getElem_mem ..)
  have stage := congrArg (fun f => f.args[14]?) same
  have field := (congrArg (fun f => f.args[10]?) same).trans
    (congrArg (fun f => f.args[4]?) eq)
  change src ∈ [(R[14],R[14].conclusions[1]), (R[18],R[18].conclusions[0])] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact distinctFreeMessages (.pub "START_KE".toUTF8) (.pub "AFTER_KE".toUTF8)
      rfl rfl (by decide) (Option.some.inj stage)
  · have key := protectedKey valid prior R[18].premises[1] (List.getElem_mem ..) rfl
      (k := cls (τ ⟨"key",.fresh⟩)) rfl
    change some (cls (.app "hmac" [τ ⟨"key",.fresh⟩,.pub "salt_o".toUTF8])) = some (cls secret) at field
    rw [← Option.some.inj field] at publicKey
    exact Bool.noConfusion (publicKey.symm.trans key)

#tamarin_check_axioms proof
end spdm_psk_auth.secret_major_resp_side
