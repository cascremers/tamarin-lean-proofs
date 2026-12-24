import External.usenix23_spdm_device_attestation.device_attestation_corpus.Variants.Sanity_fast.ReplaySetup
import TamarinDyLean.ProtocolProofs.TermProjection
import TamarinDyLean.ProtocolProofs.FreeMessages

namespace initphase_device_attestation.RespOptionLoopBreaker
open Tamarin.Semantics CausalPredecessor
private abbrev T := initphase_device_attestation.deep
private abbrev E := T.sig.equations
private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) E

private def idle (name : String) : TermProjection := ⟨name,false,[.arg 0,.arg 1,.pub "IDLE"]⟩
private def route (name : String) : ProjectedRoute TermProjection :=
  ⟨[idle "RespReachVCA"],[⟨"StateResp",false,[.arg 0,.arg 1,.arg 9]⟩],[idle name]⟩
private def early (k : List TheoryTerm) :=
  k[2]? == some (.pub "RESP_GETVERSION") || k[2]? == some (.pub "RESP_GETCAPABILITIES")

/-- Only the algorithm response can first install an idle responder state.
Every option request consumes such a state. -/
private theorem before (name : String)
    (checked : (T.protocolAndDeductionRules ++ [freshRule]).all
      (ProjectedRoute.checkExcept TermProjection.raw (route name) early) = true)
    {tr : Trace FV PV E} (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    {a b rest t} (seen : tr.actionOccursAt ⟨name,false,a::b::rest⟩ t) :
    ∃ q, tr.actionOccursAt ⟨"RespReachVCA",false,[a,b]⟩ q ∧ q < t := by
  let k := [a,b,cls (.pub "IDLE".toUTF8)]
  have outside : ∀ raw (σ : GSubst FV PV), early raw = true →
      k ≠ raw.map (fun x => cls (x.inst σ)) := by
    intro raw σ ignored eq
    have ok := TamarinDyLean.SigOK.of_fragment Replay.bytes_disjoint Replay.confluent
      (TamarinDyLean.parts_of_report Replay.fragment).1
    have bad : some (cls (.pub "IDLE".toUTF8)) = (raw.map (fun x => cls (x.inst σ)))[2]? :=
      congrArg (fun xs => xs[2]?) eq
    simp only [early,Bool.or_eq_true,beq_iff_eq] at ignored
    rcases ignored with h | h <;> rw [List.getElem?_map,h] at bad
    · exact (by decide : ("IDLE".toUTF8) ≠ "RESP_GETVERSION".toUTF8)
        (Term.pub.inj (TamarinDyLean.freeMessage_injective ok (by decide) rfl rfl (Option.some.inj bad)))
    · exact (by decide : ("IDLE".toUTF8) ≠ "RESP_GETCAPABILITIES".toUTF8)
        (Term.pub.inj (TamarinDyLean.freeMessage_injective ok (by decide) rfl rfl (Option.some.inj bad)))
  obtain ⟨q,f,hf,⟨p,hp,key⟩,lt⟩ := ProjectedRoute.soundExcept TermProjection.raw
    (TermProjection.ground E) (TermProjection.natural E) (route name) early checked k outside valid seen
      ⟨idle name,.head _,by simp [TermProjection.ground,TermProjection.key,idle]; rfl⟩
  obtain rfl := List.mem_singleton.mp hp
  have hn : f.name = "RespReachVCA" := by
    unfold TermProjection.ground TermProjection.key at key
    split at key
    · exact ‹_ ∧ _›.1
    · contradiction
  obtain ⟨xs,_,rfl⟩ := T.action_arguments "RespReachVCA" 2
    (by intro h; contradiction) (by decide +kernel) valid hf hn
  change some [cls (xs 0),cls (xs 1),cls (.pub "IDLE".toUTF8)] = some k at key
  simp only [k,Option.some.injEq,List.cons.injEq,and_true] at key
  change tr.actionOccursAt ⟨"RespReachVCA",false,[cls (xs 0),cls (xs 1)]⟩ q at hf
  rw [key.1,key.2] at hf
  exact ⟨q,hf,lt⟩

theorem proof : initphase_device_attestation.RespOptionLoopBreaker := by
  intro tr adm θ _
  refine ⟨?_,?_,?_,?_⟩
  · intro tid _ oid _ nonce _ t seen
    exact before "SendChallenge" (by decide +kernel) adm.1 seen
  · intro tid _ oid _ cert _ t seen
    exact before "SendCertificate" (by decide +kernel) adm.1 seen
  · intro tid _ oid _ digest _ t seen
    exact before "SendDigest" (by decide +kernel) adm.1 seen
  · intro tid _ oid _ ltk _ meas _ t seen
    exact before "SendMeasurement" (by decide +kernel) adm.1 seen

#tamarin_check_axioms proof
end initphase_device_attestation.RespOptionLoopBreaker
