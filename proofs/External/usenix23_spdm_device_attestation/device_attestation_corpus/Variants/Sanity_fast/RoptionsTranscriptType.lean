import External.usenix23_spdm_device_attestation.device_attestation_corpus.Variants.Sanity_fast.Transcripts

namespace initphase_device_attestation.RoptionsTranscriptType
open Tamarin.Semantics TamarinDyLean.Transcript Transcripts

private def tags := ["Get_Digest", "Digest", "Get_Certificate", "Certificate", "Get_Challenge", "Challenge", "Get_Measurement"]

theorem proof : initphase_device_attestation.RoptionsTranscriptType := by
  intro tr adm θ _ msg built i seen
  have inv := invariant laws tags "StateResp" "OptionTranscriptR" 6
    (by decide +kernel) adm.1 seen
  obtain ⟨w,record⟩ := witnesses laws tags (by decide) ⟨msg,built⟩ inv
  let v0 := w "Get_Digest"
  let v1 := w "Digest"
  let v2 := w "Get_Certificate"
  let v3 := w "Certificate"
  let v4 := w "Get_Challenge"
  let v5 := w "Challenge"
  let v6 := w "Get_Measurement"
  refine ⟨v0.term, v0.built, v1.term, v1.built, v2.term, v2.built, v3.term, v3.built, v4.term, v4.built, v5.term, v5.built, v6.term, v6.built, ?_⟩
  exact record _ (Parts.add laws (Parts.add laws (Parts.add laws (Parts.add laws (Parts.add laws (Parts.add laws (Parts.field laws "Get_Digest" v0) (Parts.field laws "Digest" v1)) (Parts.field laws "Get_Certificate" v2)) (Parts.field laws "Certificate" v3)) (Parts.field laws "Get_Challenge" v4)) (Parts.field laws "Challenge" v5)) (Parts.field laws "Get_Measurement" v6)) (root_join laws _ _)

#tamarin_check_axioms proof
end initphase_device_attestation.RoptionsTranscriptType
