import External.usenix23_spdm_device_attestation.device_attestation_corpus.Variants.Sanity_fast.ReplaySetup
import TamarinDyLean.ProtocolProofs.TranscriptInvariant

namespace initphase_device_attestation.Transcripts
open DY Tamarin Tamarin.Semantics GroundExecution TamarinDyLean Transcript TaggedColumns

abbrev T := initphase_device_attestation.deep
abbrev Q := MsgE FV PV T.sig.equations
abbrev V := Value T.sig
abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) T.sig.equations

theorem laws : Laws T.sig := by
  let ok : SigOK T.sig := .of_fragment Replay.bytes_disjoint Replay.confluent (parts_of_report Replay.fragment).1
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

end initphase_device_attestation.Transcripts
