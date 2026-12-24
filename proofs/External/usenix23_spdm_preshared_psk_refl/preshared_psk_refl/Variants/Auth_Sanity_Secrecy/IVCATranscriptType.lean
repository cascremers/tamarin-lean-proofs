import External.usenix23_spdm_preshared_psk_refl.preshared_psk_refl.Variants.Auth_Sanity_Secrecy.Transcripts

namespace spdm_psk_refl.IVCATranscriptType
open Tamarin.Semantics TamarinDyLean.Transcript Transcripts

private def tags := ["Get_Version", "Version", "Get_Capabilities", "Capabilities", "Negotiate_Algorithms", "Algorithms"]

theorem proof : spdm_psk_refl.IVCATranscriptType := by
  intro tr adm θ _ msg built i seen
  have inv := invariant laws tags "StateInit" "VCATranscriptI" 6
    (by decide +kernel) adm.1 seen
  obtain ⟨w,record⟩ := witnesses laws tags (by decide) ⟨msg,built⟩ inv
  let v0 := w "Get_Version"
  let v1 := w "Version"
  let v2 := w "Get_Capabilities"
  let v3 := w "Capabilities"
  let v4 := w "Negotiate_Algorithms"
  let v5 := w "Algorithms"
  refine ⟨v0.term, v0.built, v1.term, v1.built, v2.term, v2.built, v3.term, v3.built, v4.term, v4.built, v5.term, v5.built, ?_⟩
  exact record _ (Parts.add laws (Parts.add laws (Parts.add laws (Parts.add laws (Parts.add laws (Parts.field laws "Get_Version" v0) (Parts.field laws "Version" v1)) (Parts.field laws "Get_Capabilities" v2)) (Parts.field laws "Capabilities" v3)) (Parts.field laws "Negotiate_Algorithms" v4)) (Parts.field laws "Algorithms" v5)) (root_join laws _ _)

#tamarin_check_axioms proof
end spdm_psk_refl.IVCATranscriptType
