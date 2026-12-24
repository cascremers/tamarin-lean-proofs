import External.usenix23_spdm_preshared_pk_auth.preshared_pk_auth.Variants.Auth_Sanity.ResponseValidation

namespace spdm_pk_auth.resp_authentication_before_finish
open Tamarin.Semantics GroundExecution PeerCredentials ResponseSignatures
set_option maxRecDepth 8192

theorem proof : spdm_pk_auth.resp_authentication_before_finish := by
  rintro tr adm θ _ sid _ tid _ oidI _ oidR _ ltk _ pk _ i j ⟨commit,honest⟩
  obtain ⟨ep,he,σ,fire,eq⟩ := T.firing_of_action adm.1 commit
  change ep ∈ [(R[16],R[16].actions[6])] at he
  obtain rfl := List.mem_singleton.mp he
  have used := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[4]?) eq)
  change cls (σ ⟨"somepkR",.msg⟩) = cls pk at used
  change tr.actionOccursAt (row "Honest" [cls oidR,cls ltk,cls pk]) i at honest
  obtain ⟨n,secret,key⟩ := PeerCredentials.honestKey adm.1 honest
  rw [secret] at honest
  obtain ⟨τ,t,lt,before,signer⟩ := validated adm fire honest key used
  have publicEq : cls (.app "pk" [τ ⟨"ltkR",.fresh⟩]) = cls (.app "pk" [.fresh n]) :=
    Msg.cls_eq_iff.mpr (EqE.cong "pk" [] [] (Msg.cls_eq_iff.mp signer))
  have ownerEq := PeerCredentials.owner honest before signer
  have running := before.action R[15].actions[3] (List.getElem_mem ..)
  change tr.actionOccursAt (row "RunningBeforeFinish" [cls (τ ⟨"sid",.fresh⟩),cls (τ ⟨"tidR",.fresh⟩),
    cls (τ ⟨"oidI",.fresh⟩),cls (τ ⟨"oidR",.fresh⟩),cls (.app "pk" [τ ⟨"ltkR",.fresh⟩])]) t at running
  rw [ownerEq,publicEq,← key] at running
  exact ⟨τ ⟨"oidI",.fresh⟩,freshBuilt before _,τ ⟨"sid",.fresh⟩,freshBuilt before _,
    τ ⟨"tidR",.fresh⟩,freshBuilt before _,t,running,lt⟩

#tamarin_check_axioms proof
end spdm_pk_auth.resp_authentication_before_finish
