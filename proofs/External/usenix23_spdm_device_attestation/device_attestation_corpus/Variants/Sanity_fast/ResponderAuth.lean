import External.usenix23_spdm_device_attestation.device_attestation_corpus.Variants.Sanity_fast.Responses

namespace initphase_device_attestation.ResponderAuth
open Tamarin.Semantics GroundExecution Certificates Responses
open RootProtection (T E cls)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem proof : initphase_device_attestation.ResponderAuth := by
  intro tr adm θ _ tid _ oidI _ oidR _ pk _ ltk _ i j ⟨received,honest⟩
  obtain ⟨ep,he,σ,fire,same⟩ := T.firing_of_action adm.1 received
  change ep ∈ [(R[23],R[23].actions[5])] at he
  obtain rfl := List.mem_singleton.mp he
  · have key := Option.some.inj (congrArg (fun f => f.args[3]?) same)
    have crypto := checked adm fire R[23].actions[0] (List.getElem_mem ..)
      R[23].actions[0].args[0] R[23].actions[0].args[1] (by decide +kernel) (by decide +kernel) rfl
    have body := checked adm fire R[23].actions[1] (List.getElem_mem ..)
      R[23].actions[1].args[0] R[23].actions[1].args[1] (by decide +kernel) (by decide +kernel) rfl
    have origin := validated adm (owner := cls oidR) (ltk := cls ltk) (pk := cls pk) honest fire
      R[23].premises[1] (List.getElem_mem ..) R[23].premises[1].args[0]
      (.var ⟨"M1_transcript",.msg⟩) (.var ⟨"ltkR",.msg⟩)
      (List.getElem_mem ..) (by decide +kernel) (σ ⟨"somepkR",.msg⟩) key crypto
      "Responder_Signing" ⟨_,_,body⟩
    obtain ⟨tidR,ok,t,lt,⟨_,sent⟩ | ⟨bad,_⟩⟩ := origin
    · exact ⟨tidR,ok,t,sent,lt⟩
    · contradiction

#tamarin_check_axioms proof
end initphase_device_attestation.ResponderAuth
