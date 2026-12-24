import External.usenix23_spdm_preshared_psk_auth.preshared_psk_auth.Variants.Auth_Sanity_Secrecy.Transcripts

namespace spdm_psk_auth.IKETranscriptType
open Tamarin.Semantics TamarinDyLean.Transcript Transcripts

private def tags := ["Get_Key_Exchange", "Key_Exchange_Resp", "Finish", "Finish_Rsp"]

theorem proof : spdm_psk_auth.IKETranscriptType := by
  intro tr adm θ _ msg built i seen
  have inv := invariant laws tags "KeyExchangeInit" "KETranscriptI" 8
    (by decide +kernel) adm.1 seen
  obtain ⟨w,record⟩ := witnesses laws tags (by decide) ⟨msg,built⟩ inv
  let v0 := w "Get_Key_Exchange"
  let v1 := w "Key_Exchange_Resp"
  let v2 := w "Finish"
  let v3 := w "Finish_Rsp"
  refine ⟨v0.term, v0.built, v1.term, v1.built, v2.term, v2.built, v3.term, v3.built, ?_⟩
  exact record _ (Parts.add laws (Parts.add laws (Parts.add laws (Parts.field laws "Get_Key_Exchange" v0) (Parts.field laws "Key_Exchange_Resp" v1)) (Parts.field laws "Finish" v2)) (Parts.field laws "Finish_Rsp" v3)) (root_join laws _ _)

#tamarin_check_axioms proof
end spdm_psk_auth.IKETranscriptType
