import External.usenix23_spdm_device_attestation.device_attestation_corpus.Variants.Sanity_fast.Responses

namespace initphase_device_attestation.MeasurementAuth
open Tamarin.Semantics GroundExecution Certificates Responses
open RootProtection (T E cls)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem proof : initphase_device_attestation.MeasurementAuth := by
  intro tr adm θ _ tid _ oidI _ oidR _ ltk _ pk _ sig _ i j ⟨received,honest⟩
  obtain ⟨ep,he,σ,fire,same⟩ := T.firing_of_action adm.1 received
  change ep ∈ [(R[26],R[26].actions[4]),(R[28],R[28].actions[3])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · have key := Option.some.inj (congrArg (fun f => f.args[3]?) same)
    have crypto := checked adm fire R[26].actions[7] (List.getElem_mem ..)
      R[26].actions[7].args[0] R[26].actions[7].args[1] (by decide +kernel) (by decide +kernel) rfl
    have body := checked adm fire R[26].actions[8] (List.getElem_mem ..)
      R[26].actions[8].args[0] R[26].actions[8].args[1] (by decide +kernel) (by decide +kernel) rfl
    have origin := validated adm (owner := cls oidR) (ltk := cls ltk) (pk := cls pk) honest fire
      R[26].premises[1] (List.getElem_mem ..) R[26].premises[1].args[0]
      (.var ⟨"L1_transcript",.msg⟩) (.var ⟨"ltkR",.fresh⟩)
      (List.getElem_mem ..) (by decide +kernel) (σ ⟨"somepkR",.msg⟩) key crypto
      "Measurement_Signing" ⟨_,_,body⟩
    have signature := Option.some.inj (congrArg (fun f => f.args[4]?) same)
    change cls (signed (σ ⟨"L1_transcript",.msg⟩) (σ ⟨"ltkR",.fresh⟩)) = cls sig at signature
    change Origin tr i "Measurement_Signing" (cls oidR) (cls ltk)
      (cls (signed (σ ⟨"L1_transcript",.msg⟩) (σ ⟨"ltkR",.fresh⟩))) at origin
    rw [signature] at origin
    obtain ⟨tidR,ok,t,lt,⟨bad,_⟩ | ⟨_,sent⟩⟩ := origin
    · contradiction
    · exact ⟨tidR,ok,t,sent,lt⟩
  · have key := Option.some.inj (congrArg (fun f => f.args[3]?) same)
    have crypto := checked adm fire R[28].actions[6] (List.getElem_mem ..)
      R[28].actions[6].args[0] R[28].actions[6].args[1] (by decide +kernel) (by decide +kernel) rfl
    have body := checked adm fire R[28].actions[7] (List.getElem_mem ..)
      R[28].actions[7].args[0] R[28].actions[7].args[1] (by decide +kernel) (by decide +kernel) rfl
    have origin := validated adm (owner := cls oidR) (ltk := cls ltk) (pk := cls pk) honest fire
      R[28].premises[2] (List.getElem_mem ..) R[28].premises[2].args[0]
      (.var ⟨"L1_transcript",.msg⟩) (.var ⟨"ltkR",.fresh⟩)
      (List.getElem_mem ..) (by decide +kernel) (σ ⟨"pkR",.msg⟩) key crypto
      "Measurement_Signing" ⟨_,_,body⟩
    have signature := Option.some.inj (congrArg (fun f => f.args[4]?) same)
    change cls (signed (σ ⟨"L1_transcript",.msg⟩) (σ ⟨"ltkR",.fresh⟩)) = cls sig at signature
    change Origin tr i "Measurement_Signing" (cls oidR) (cls ltk)
      (cls (signed (σ ⟨"L1_transcript",.msg⟩) (σ ⟨"ltkR",.fresh⟩))) at origin
    rw [signature] at origin
    obtain ⟨tidR,ok,t,lt,⟨bad,_⟩ | ⟨_,sent⟩⟩ := origin
    · contradiction
    · exact ⟨tidR,ok,t,sent,lt⟩

#tamarin_check_axioms proof
end initphase_device_attestation.MeasurementAuth
