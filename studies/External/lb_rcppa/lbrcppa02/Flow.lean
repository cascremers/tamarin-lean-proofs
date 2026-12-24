import External.lb_rcppa.lbrcppa02.ReplaySetup
import TamarinDyLean.ProtocolProofs.ChannelOrigin
import TamarinDyLean.ProtocolProofs.FreshAction
import TamarinDyLean.ProtocolProofs.FreshDetermines
import TamarinDyLean.ProtocolProofs.GroundBindings
import TamarinDyLean.ProtocolProofs.FreeMessages

namespace LB_RCPPA.Flow
open Tamarin.Semantics GroundExecution
abbrev T := LB_RCPPA.deep
abbrev R := T.rules
abbrev E := T.sig.equations
abbrev Q := MsgE FV PV E
abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) E
abbrev row (s : String) (xs : List Q) : GFact FV PV E := ⟨s,false,xs⟩

theorem signatureOK : TamarinDyLean.SigOK T.sig :=
  TamarinDyLean.SigOK.of_fragment Replay.bytes_disjoint Replay.confluent (TamarinDyLean.parts_of_report Replay.fragment).1

theorem tags : TagSignature FV PV E :=
  ⟨by decide +kernel,by decide +kernel,by
    intro x y same
    exact String.toByteArray_inj.mp (Term.pub.inj (TamarinDyLean.freeMessage_injective signatureOK rfl rfl rfl same))⟩

variable {tr : Trace FV PV E}

/-- Join the waiting vehicle's request to the request forwarded through the
secure channel. Its fresh request identifier identifies one firing. -/
theorem requestAndForward (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    {vid ppid old new id : Q} {t : Rat}
    (seen : tr.actionOccursAt (row "ReauthComplete" [vid,ppid,old,new,id]) t) :
    ∃ j k, tr.actionOccursAt (row "ReauthRequest" [vid,ppid,old,new,id]) j ∧
      tr.actionOccursAt (row "ReauthForward" [new,vid,id]) k ∧ j < k ∧ k < t := by
  obtain ⟨ep,he,σ,σfire,actEq⟩ := T.firing_of_action valid seen
  change ep ∈ [(R[21],R[21].actions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  replace actEq := congrArg (fun f : GFact FV PV E => f.args) actEq
  change [cls (σ ⟨"vid",.msg⟩),cls (σ ⟨"ppid",.msg⟩),cls (σ ⟨"RTA_old",.pub⟩),cls (σ ⟨"RTA_new",.pub⟩),cls (σ ⟨"req_id",.msg⟩)] = [vid,ppid,old,new,id] at actEq
  simp only [List.cons.injEq,and_true] at actEq
  obtain ⟨ep,he,w,wTime,wLt,wfire,wEq⟩ := σfire.origin R[21].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[17],R[17].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  replace wEq := congrArg (fun f : GFact FV PV E => f.args) wEq
  change [cls (w ⟨"vid",.msg⟩),cls (w ⟨"ppid",.msg⟩),cls (w ⟨"kk",.msg⟩),cls (w ⟨"RTA_old",.pub⟩),cls (w ⟨"rid",.fresh⟩)] = [cls (σ ⟨"vid",.msg⟩),cls (σ ⟨"ppid",.msg⟩),cls (σ ⟨"kk",.msg⟩),cls (σ ⟨"RTA_old",.pub⟩),cls (σ ⟨"req_id",.msg⟩)] at wEq
  simp only [List.cons.injEq,and_true] at wEq
  obtain ⟨ep,he,p,pTime,pLt,pfire,pEq⟩ := σfire.taggedOrigin R[21].premises[1] (List.getElem_mem ..) tags [⟨2,[],"reauth_success"⟩] (by intro tag h; obtain rfl := List.mem_singleton.mp h; rfl)
  change ep ∈ [(R[20],R[20].conclusions[2])] at he
  obtain rfl := List.mem_singleton.mp he
  change [cls (p ⟨"RTA_new",.pub⟩),cls (p ⟨"vid",.msg⟩),cls (.pub "reauth_success".toUTF8),cls (p ⟨"req_id",.msg⟩)] = [cls (σ ⟨"RTA_new",.pub⟩),cls (σ ⟨"vid",.msg⟩),cls (.pub "reauth_success".toUTF8),cls (σ ⟨"req_id",.msg⟩)] at pEq
  simp only [List.cons.injEq,and_true] at pEq
  obtain ⟨ep,he,f,fTime,fLt,ffire,fEq⟩ := pfire.origin R[20].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[18],R[18].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  replace fEq := congrArg (fun f : GFact FV PV E => f.args) fEq
  change [cls (f ⟨"RTA_new",.pub⟩),cls (f ⟨"vid",.msg⟩),cls (f ⟨"req_id",.msg⟩)] = [cls (p ⟨"RTA_new",.pub⟩),cls (p ⟨"vid",.msg⟩),cls (p ⟨"req_id",.msg⟩)] at fEq
  simp only [List.cons.injEq,and_true] at fEq
  obtain ⟨ep,he,q,qTime,qLt,qfire,qEq⟩ := ffire.taggedOrigin R[18].premises[0] (List.getElem_mem ..) tags [⟨2,[],"reauth_req"⟩] (by intro tag h; obtain rfl := List.mem_singleton.mp h; rfl)
  change ep ∈ [(R[17],R[17].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  change [cls (q ⟨"vid",.msg⟩),cls (q ⟨"RTA_new",.pub⟩),cls (.pub "reauth_req".toUTF8),cls (q ⟨"rid",.fresh⟩)] = [cls (f ⟨"vid",.msg⟩),cls (f ⟨"RTA_new",.pub⟩),cls (.pub "reauth_req".toUTF8),cls (f ⟨"req_id",.msg⟩)] at qEq
  simp only [List.cons.injEq,and_true] at qEq
  have waiting := wfire.action R[17].actions[0] (List.getElem_mem ..)
  change tr.actionOccursAt (row "ReauthRequest" [cls (w ⟨"vid",.msg⟩),cls (w ⟨"ppid",.msg⟩),cls (w ⟨"RTA_old",.pub⟩),cls (w ⟨"RTA_new",.pub⟩),cls (w ⟨"rid",.fresh⟩)]) _ at waiting
  have request := qfire.action R[17].actions[0] (List.getElem_mem ..)
  change tr.actionOccursAt (row "ReauthRequest" [cls (q ⟨"vid",.msg⟩),cls (q ⟨"ppid",.msg⟩),cls (q ⟨"RTA_old",.pub⟩),cls (q ⟨"RTA_new",.pub⟩),cls (q ⟨"rid",.fresh⟩)]) _ at request
  have forward := ffire.action R[18].actions[0] (List.getElem_mem ..)
  change tr.actionOccursAt (row "ReauthForward" [cls (f ⟨"RTA_new",.pub⟩),cls (f ⟨"vid",.msg⟩),cls (f ⟨"req_id",.msg⟩)]) _ at forward
  have pin : cls (q ⟨"rid",.fresh⟩) = cls (w ⟨"rid",.fresh⟩) := by grind only
  have whenEq := Theory.fresh_action_time (f := row "ReauthRequest" [cls (w ⟨"vid",.msg⟩),cls (w ⟨"ppid",.msg⟩),cls (w ⟨"RTA_old",.pub⟩),cls (w ⟨"RTA_new",.pub⟩),cls (w ⟨"rid",.fresh⟩)]) (g := row "ReauthRequest" [cls (q ⟨"vid",.msg⟩),cls (q ⟨"ppid",.msg⟩),cls (q ⟨"RTA_old",.pub⟩),cls (q ⟨"RTA_new",.pub⟩),cls (q ⟨"rid",.fresh⟩)]) valid (by decide +kernel) 4 4
    (by change (T.protocolAndDeductionRules ++ [freshRule]).all (·.freshArgument "ReauthRequest" 4) = true; decide +kernel)
    (by change (T.protocolAndDeductionRules ++ [freshRule]).all (·.freshArgument "ReauthRequest" 4) = true; decide +kernel)
    rfl (congrArg some pin) waiting request
  subst wTime
  have same := Theory.sameTimeAction valid "ReauthRequest" (by decide +kernel) rfl rfl waiting request
  replace same := congrArg (fun f : GFact FV PV E => f.args) same
  change [cls (w ⟨"vid",.msg⟩),cls (w ⟨"ppid",.msg⟩),cls (w ⟨"RTA_old",.pub⟩),cls (w ⟨"RTA_new",.pub⟩),cls (w ⟨"rid",.fresh⟩)] = [cls (q ⟨"vid",.msg⟩),cls (q ⟨"ppid",.msg⟩),cls (q ⟨"RTA_old",.pub⟩),cls (q ⟨"RTA_new",.pub⟩),cls (q ⟨"rid",.fresh⟩)] at same
  simp only [List.cons.injEq,and_true] at same
  exact ⟨qTime,fTime,by grind only,
    by grind only,qLt,Std.lt_trans fLt pLt⟩

theorem transferOrigin (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    {old new vid id : Q} {t : Rat} (seen : tr.actionOccursAt (row "TransferML" [old,new,vid,id]) t) :
    tr.actionOccursAt (row "ProcessFound" [new,old,vid]) t ∧
      ∃ j, tr.actionOccursAt (row "FoundInML" [old,vid,id]) j ∧ j < t := by
  obtain ⟨ep,he,σ,σfire,actEq⟩ := T.firing_of_action valid seen
  change ep ∈ [(R[20],R[20].actions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  replace actEq := congrArg (fun f : GFact FV PV E => f.args) actEq
  change [cls (σ ⟨"RTA_check",.pub⟩),cls (σ ⟨"RTA_new",.pub⟩),cls (σ ⟨"vid",.msg⟩),cls (σ ⟨"req_id",.msg⟩)] = [old,new,vid,id] at actEq
  simp only [List.cons.injEq,and_true] at actEq
  obtain ⟨ep,he,p,pTime,pLt,pfire,pEq⟩ := σfire.origin R[20].premises[1] (List.getElem_mem ..)
  change ep ∈ [(R[19],R[19].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  replace pEq := congrArg (fun f : GFact FV PV E => f.args) pEq
  change [cls (p ⟨"RTA_check",.pub⟩),cls (p ⟨"RTA_new",.pub⟩),cls (p ⟨"vid",.msg⟩),cls (p ⟨"vp",.msg⟩),cls (p ⟨"ppid",.msg⟩),cls (p ⟨"kk",.msg⟩),cls (p ⟨"req_id",.msg⟩)] = [cls (σ ⟨"RTA_check",.pub⟩),cls (σ ⟨"RTA_new",.pub⟩),cls (σ ⟨"vid",.msg⟩),cls (σ ⟨"vp",.msg⟩),cls (σ ⟨"ppid",.msg⟩),cls (σ ⟨"kk",.msg⟩),cls (σ ⟨"req_id",.msg⟩)] at pEq
  simp only [List.cons.injEq,and_true] at pEq
  have processed := σfire.action R[20].actions[0] (List.getElem_mem ..)
  change tr.actionOccursAt (row "ProcessFound" [cls (σ ⟨"RTA_new",.pub⟩),cls (σ ⟨"RTA_check",.pub⟩),cls (σ ⟨"vid",.msg⟩)]) _ at processed
  have found := pfire.action R[19].actions[0] (List.getElem_mem ..)
  change tr.actionOccursAt (row "FoundInML" [cls (p ⟨"RTA_check",.pub⟩),cls (p ⟨"vid",.msg⟩),cls (p ⟨"req_id",.msg⟩)]) _ at found
  exact ⟨by grind only,
    pTime,by grind only,pLt⟩

end LB_RCPPA.Flow
