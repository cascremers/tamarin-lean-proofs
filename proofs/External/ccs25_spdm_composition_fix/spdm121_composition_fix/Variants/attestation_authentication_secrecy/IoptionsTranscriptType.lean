import External.ccs25_spdm_composition_fix.spdm121_composition_fix.Variants.attestation_authentication_secrecy.Theory
import TamarinDyLean.Replay.Kernel
import TamarinDyLean.Replay.Semantics
import TamarinDyLean.ProtocolProofs.TranscriptInvariant

set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

#tamarin_dylean composition_spdm_fix.deep as composition_spdm_fix.TranscriptModel
namespace composition_spdm_fix.TranscriptModel
#tamarin_model_correspondence
end composition_spdm_fix.TranscriptModel

namespace composition_spdm_fix.Transcripts
open DY Tamarin Tamarin.Semantics GroundExecution TamarinDyLean Transcript TaggedColumns

abbrev T := composition_spdm_fix.deep
abbrev Q := MsgE FV PV T.sig.equations
abbrev V := Value T.sig
abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) T.sig.equations

theorem laws : Laws T.sig := by
  let ok : SigOK T.sig := .of_fragment TranscriptModel.bytes_disjoint TranscriptModel.confluent (parts_of_report TranscriptModel.fragment).1
  refine ⟨ok,rfl,rfl,rfl,rfl,?_⟩
  intro v
  apply normal_ugood_bp ok.bytes rfl rfl ?_ (by decide : T.sig.rules.all (fun r => rhsSimple r.rhs) = true)
  · rw [vl_id]
    exact isNormal_mval ok.natsyms v.built
  · intro n hn
    have mem := List.any_eq_true.mp hn
    obtain ⟨f,hf,yes⟩ := mem
    have check : T.sig.funs.all (fun f => f.name != "union" || 2 ≤ f.arity) = true := by decide
    have bound := List.all_eq_true.mp check _ hf
    simp_all

end composition_spdm_fix.Transcripts

namespace composition_spdm_fix.IoptionsTranscriptType
open Tamarin.Semantics TamarinDyLean.Transcript Transcripts

private def tags := ["Get_Digest", "Digest", "Get_Certificate", "Certificate", "Get_Challenge", "Challenge", "Get_Measurement"]

theorem proof : composition_spdm_fix.IoptionsTranscriptType := by
  intro tr adm θ _ msg built i seen
  have inv := invariant laws tags "StateInit" "OptionTranscriptI" 7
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
end composition_spdm_fix.IoptionsTranscriptType
