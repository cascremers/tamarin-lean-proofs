import External.tls13_draft10.proof_partial_mutual_secrets.ReplaySetup
import TamarinDyLean.ProtocolProofs.StateProvenance
import TamarinDyLean.ProtocolProofs.TaggedMessage

namespace TLS_13_secrets.session_origin
open Tamarin.Semantics CausalPredecessor
private abbrev T := TLS_13_secrets.deep
private abbrev R := T.rules
private abbrev E := T.sig.equations
private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) E
private abbrev row (n : String) (xs : List (MsgE FV PV E)) : GFact FV PV E := ⟨n,false,xs⟩
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private abbrev pair (x y : Msg FV PV) : Msg FV PV := .app "pair" [x,y]
private abbrev tuple (a b c d e f : Msg FV PV) := pair a (pair b (pair c (pair d (pair e f))))
private theorem parts {a b c d : Msg FV PV} (h : cls (pair a b) = cls (pair c d)) : cls a = cls c ∧ cls b = cls d :=
  pairClassParts (by decide +kernel : Tamarin.Semantics.Signature.pairing.rules[0] ∈ E)
    (by decide +kernel : Tamarin.Semantics.Signature.pairing.rules[1] ∈ E) h

theorem proof : TLS_13_secrets.session_origin := by
  intro tr adm θ _ tid _ actor _ peer _ role _ ss _ es _ messages _ i seen
  have running : ∃ j, tr.actionOccursAt (row "RunningTranscript" [cls actor,cls peer,cls role,cls messages]) j ∧
      tr.actionOccursAt (row "RunningSecrets" [cls actor,cls peer,cls role,cls (pair ss es)]) j ∧
      tr.actionOccursAt (row "Instance" [cls tid,cls actor,cls role]) j ∧ j < i := by
    obtain ⟨ep,he,σ,u,lt,σfire,data⟩ := StateProvenance.ofAction (T := T)
      ⟨"SessionData",false,[.arg 0,.arg 1]⟩
      [⟨"L_St_C_loop",false,[.arg 0,.app "pair" [.arg 1,.app "pair" [.arg 4,.app "pair" [.pub "client",.app "pair" [.arg 7,.app "pair" [.arg 8,.arg 9]]]]]]⟩,⟨"L_St_S_loop",false,[.arg 0,.app "pair" [.arg 4,.app "pair" [.arg 1,.app "pair" [.pub "server",.app "pair" [.arg 7,.app "pair" [.arg 8,.arg 9]]]]]]⟩,⟨"St_C_2_init",false,[.arg 0,.app "pair" [.arg 1,.app "pair" [.arg 4,.app "pair" [.pub "client",.app "pair" [.arg 7,.app "pair" [.arg 8,.arg 9]]]]]]⟩,⟨"St_S_2_init",false,[.arg 0,.app "pair" [.arg 4,.app "pair" [.arg 1,.app "pair" [.pub "server",.app "pair" [.arg 7,.app "pair" [.arg 8,.arg 9]]]]]]⟩]
      [(R[12],R[12].conclusions[0]), (R[13],R[13].conclusions[0]), (R[37],R[37].conclusions[0]), (R[38],R[38].conclusions[0])] (by decide +kernel) (by decide +kernel) adm.1 seen rfl
      (k := [cls tid,cls (tuple actor peer role ss es messages)]) rfl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    all_goals rw [StateProvenance.key_inst] at data
    · change some [cls (σ ⟨"nc",.fresh⟩),cls (tuple (σ ⟨"C",.pub⟩) (σ ⟨"S",.pub⟩) (.pub "client".toUTF8) (σ ⟨"ss",.msg⟩) (σ ⟨"es",.msg⟩) (σ ⟨"prev_messages",.msg⟩))] = some [cls tid,cls (tuple actor peer role ss es messages)] at data
      simp only [Option.some.injEq,List.cons.injEq,and_true] at data
      obtain ⟨et,rest⟩ := data
      obtain ⟨ea,rest⟩ := parts rest
      obtain ⟨ep,rest⟩ := parts rest
      obtain ⟨erole,rest⟩ := parts rest
      obtain ⟨esec,rest⟩ := parts rest
      obtain ⟨eexp,rest⟩ := parts rest
      have a3 := σfire.action R[12].actions[3] (List.getElem_mem ..)
      change tr.actionOccursAt (row "RunningTranscript" [cls (σ ⟨"C",.pub⟩),cls (σ ⟨"S",.pub⟩),cls (.pub "client".toUTF8),cls (σ ⟨"prev_messages",.msg⟩)]) _ at a3
      have a2 := σfire.action R[12].actions[2] (List.getElem_mem ..)
      change tr.actionOccursAt (row "RunningSecrets" [cls (σ ⟨"C",.pub⟩),cls (σ ⟨"S",.pub⟩),cls (.pub "client".toUTF8),cls (.app "pair" [σ ⟨"ss",.msg⟩, σ ⟨"es",.msg⟩])]) _ at a2
      have a1 := σfire.action R[12].actions[1] (List.getElem_mem ..)
      change tr.actionOccursAt (row "Instance" [cls (σ ⟨"nc",.fresh⟩),cls (σ ⟨"C",.pub⟩),cls (.pub "client".toUTF8)]) _ at a1
      have packed := pairClassCong esec eexp
      change cls _ = cls _ at packed
      rw [ea,ep,erole,rest] at a3
      rw [ea,ep,erole,packed] at a2
      rw [et,ea,erole] at a1
      exact ⟨u,a3,a2,a1,lt⟩
    · change some [cls (σ ⟨"ns",.fresh⟩),cls (tuple (σ ⟨"S",.pub⟩) (σ ⟨"C",.pub⟩) (.pub "server".toUTF8) (σ ⟨"ss",.msg⟩) (σ ⟨"es",.msg⟩) (σ ⟨"prev_messages",.msg⟩))] = some [cls tid,cls (tuple actor peer role ss es messages)] at data
      simp only [Option.some.injEq,List.cons.injEq,and_true] at data
      obtain ⟨et,rest⟩ := data
      obtain ⟨ea,rest⟩ := parts rest
      obtain ⟨ep,rest⟩ := parts rest
      obtain ⟨erole,rest⟩ := parts rest
      obtain ⟨esec,rest⟩ := parts rest
      obtain ⟨eexp,rest⟩ := parts rest
      have a2 := σfire.action R[13].actions[2] (List.getElem_mem ..)
      change tr.actionOccursAt (row "RunningTranscript" [cls (σ ⟨"S",.pub⟩),cls (σ ⟨"C",.pub⟩),cls (.pub "server".toUTF8),cls (σ ⟨"prev_messages",.msg⟩)]) _ at a2
      have a3 := σfire.action R[13].actions[3] (List.getElem_mem ..)
      change tr.actionOccursAt (row "RunningSecrets" [cls (σ ⟨"S",.pub⟩),cls (σ ⟨"C",.pub⟩),cls (.pub "server".toUTF8),cls (.app "pair" [σ ⟨"ss",.msg⟩, σ ⟨"es",.msg⟩])]) _ at a3
      have a1 := σfire.action R[13].actions[1] (List.getElem_mem ..)
      change tr.actionOccursAt (row "Instance" [cls (σ ⟨"ns",.fresh⟩),cls (σ ⟨"S",.pub⟩),cls (.pub "server".toUTF8)]) _ at a1
      have packed := pairClassCong esec eexp
      change cls _ = cls _ at packed
      rw [ea,ep,erole,rest] at a2
      rw [ea,ep,erole,packed] at a3
      rw [et,ea,erole] at a1
      exact ⟨u,a2,a3,a1,lt⟩
    · change some [cls (σ ⟨"nc",.fresh⟩),cls (tuple (σ ⟨"C",.pub⟩) (σ ⟨"S",.pub⟩) (.pub "client".toUTF8) (σ ⟨"ss",.msg⟩) (σ ⟨"es",.msg⟩) (.app "pair" [.app "pair" [σ ⟨"prev_messages",.msg⟩, .app "pk" [σ ⟨"ltkC",.fresh⟩]], .app "sign" [.app "pair" [.app "pair" [σ ⟨"prev_messages",.msg⟩, .app "pk" [σ ⟨"ltkC",.fresh⟩]], .pub "client_cert_verify".toUTF8], σ ⟨"ltkC",.fresh⟩]]))] = some [cls tid,cls (tuple actor peer role ss es messages)] at data
      simp only [Option.some.injEq,List.cons.injEq,and_true] at data
      obtain ⟨et,rest⟩ := data
      obtain ⟨ea,rest⟩ := parts rest
      obtain ⟨ep,rest⟩ := parts rest
      obtain ⟨erole,rest⟩ := parts rest
      obtain ⟨esec,rest⟩ := parts rest
      obtain ⟨eexp,rest⟩ := parts rest
      have a5 := σfire.action R[37].actions[5] (List.getElem_mem ..)
      change tr.actionOccursAt (row "RunningTranscript" [cls (σ ⟨"C",.pub⟩),cls (σ ⟨"S",.pub⟩),cls (.pub "client".toUTF8),cls (.app "pair" [.app "pair" [σ ⟨"prev_messages",.msg⟩, .app "pk" [σ ⟨"ltkC",.fresh⟩]], .app "sign" [.app "pair" [.app "pair" [σ ⟨"prev_messages",.msg⟩, .app "pk" [σ ⟨"ltkC",.fresh⟩]], .pub "client_cert_verify".toUTF8], σ ⟨"ltkC",.fresh⟩]])]) _ at a5
      have a4 := σfire.action R[37].actions[4] (List.getElem_mem ..)
      change tr.actionOccursAt (row "RunningSecrets" [cls (σ ⟨"C",.pub⟩),cls (σ ⟨"S",.pub⟩),cls (.pub "client".toUTF8),cls (.app "pair" [σ ⟨"ss",.msg⟩, σ ⟨"es",.msg⟩])]) _ at a4
      have a1 := σfire.action R[37].actions[1] (List.getElem_mem ..)
      change tr.actionOccursAt (row "Instance" [cls (σ ⟨"nc",.fresh⟩),cls (σ ⟨"C",.pub⟩),cls (.pub "client".toUTF8)]) _ at a1
      have packed := pairClassCong esec eexp
      change cls _ = cls _ at packed
      rw [ea,ep,erole,rest] at a5
      rw [ea,ep,erole,packed] at a4
      rw [et,ea,erole] at a1
      exact ⟨u,a5,a4,a1,lt⟩
    · change some [cls (σ ⟨"ns",.fresh⟩),cls (tuple (σ ⟨"S",.pub⟩) (σ ⟨"C",.pub⟩) (.pub "server".toUTF8) (σ ⟨"ss",.msg⟩) (σ ⟨"es",.msg⟩) (.app "pair" [.app "pair" [σ ⟨"prev_messages",.msg⟩, .app "pk" [σ ⟨"ltkC",.fresh⟩]], σ ⟨"c_signature",.msg⟩]))] = some [cls tid,cls (tuple actor peer role ss es messages)] at data
      simp only [Option.some.injEq,List.cons.injEq,and_true] at data
      obtain ⟨et,rest⟩ := data
      obtain ⟨ea,rest⟩ := parts rest
      obtain ⟨ep,rest⟩ := parts rest
      obtain ⟨erole,rest⟩ := parts rest
      obtain ⟨esec,rest⟩ := parts rest
      obtain ⟨eexp,rest⟩ := parts rest
      have a5 := σfire.action R[38].actions[5] (List.getElem_mem ..)
      change tr.actionOccursAt (row "RunningTranscript" [cls (σ ⟨"S",.pub⟩),cls (σ ⟨"C",.pub⟩),cls (.pub "server".toUTF8),cls (.app "pair" [.app "pair" [σ ⟨"prev_messages",.msg⟩, .app "pk" [σ ⟨"ltkC",.fresh⟩]], σ ⟨"c_signature",.msg⟩])]) _ at a5
      have a6 := σfire.action R[38].actions[6] (List.getElem_mem ..)
      change tr.actionOccursAt (row "RunningSecrets" [cls (σ ⟨"S",.pub⟩),cls (σ ⟨"C",.pub⟩),cls (.pub "server".toUTF8),cls (.app "pair" [σ ⟨"ss",.msg⟩, σ ⟨"es",.msg⟩])]) _ at a6
      have a2 := σfire.action R[38].actions[2] (List.getElem_mem ..)
      change tr.actionOccursAt (row "Instance" [cls (σ ⟨"ns",.fresh⟩),cls (σ ⟨"S",.pub⟩),cls (.pub "server".toUTF8)]) _ at a2
      have packed := pairClassCong esec eexp
      change cls _ = cls _ at packed
      rw [ea,ep,erole,rest] at a5
      rw [ea,ep,erole,packed] at a6
      rw [et,ea,erole] at a2
      exact ⟨u,a5,a6,a2,lt⟩
  have finished : ∃ j, tr.actionOccursAt (row "FinishedHandshake" [cls tid,cls actor,cls role]) j ∧ j < i := by
    obtain ⟨ep,he,σ,u,lt,σfire,data⟩ := StateProvenance.ofAction (T := T)
      ⟨"SessionData",false,[.arg 0,.arg 1]⟩
      [⟨"L_St_C_loop",false,[.arg 0,.app "pair" [.arg 1,.app "pair" [.arg 4,.app "pair" [.pub "client",.app "pair" [.arg 7,.app "pair" [.arg 8,.arg 9]]]]]]⟩,⟨"L_St_S_loop",false,[.arg 0,.app "pair" [.arg 4,.app "pair" [.arg 1,.app "pair" [.pub "server",.app "pair" [.arg 7,.app "pair" [.arg 8,.arg 9]]]]]]⟩]
      [(R[14],R[14].conclusions[0]), (R[15],R[15].conclusions[0]), (R[16],R[16].conclusions[0]), (R[17],R[17].conclusions[0])] (by decide +kernel) (by decide +kernel) adm.1 seen rfl
      (k := [cls tid,cls (tuple actor peer role ss es messages)]) rfl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    all_goals rw [StateProvenance.key_inst] at data
    · change some [cls (σ ⟨"ns",.fresh⟩),cls (tuple (σ ⟨"S",.pub⟩) (σ ⟨"C",.pub⟩) (.pub "server".toUTF8) (σ ⟨"ss",.msg⟩) (σ ⟨"es",.msg⟩) (σ ⟨"messages",.msg⟩))] = some [cls tid,cls (tuple actor peer role ss es messages)] at data
      simp only [Option.some.injEq,List.cons.injEq,and_true] at data
      obtain ⟨et,rest⟩ := data
      obtain ⟨ea,rest⟩ := parts rest
      obtain ⟨ep,rest⟩ := parts rest
      obtain ⟨erole,rest⟩ := parts rest
      obtain ⟨esec,rest⟩ := parts rest
      obtain ⟨eexp,rest⟩ := parts rest
      have a2 := σfire.action R[14].actions[2] (List.getElem_mem ..)
      change tr.actionOccursAt (row "FinishedHandshake" [cls (σ ⟨"ns",.fresh⟩),cls (σ ⟨"S",.pub⟩),cls (.pub "server".toUTF8)]) _ at a2
      rw [et,ea,erole] at a2
      exact ⟨u,a2,lt⟩
    · change some [cls (σ ⟨"nc",.fresh⟩),cls (tuple (σ ⟨"C",.pub⟩) (σ ⟨"S",.pub⟩) (.pub "client".toUTF8) (σ ⟨"ss",.msg⟩) (σ ⟨"es",.msg⟩) (σ ⟨"messages",.msg⟩))] = some [cls tid,cls (tuple actor peer role ss es messages)] at data
      simp only [Option.some.injEq,List.cons.injEq,and_true] at data
      obtain ⟨et,rest⟩ := data
      obtain ⟨ea,rest⟩ := parts rest
      obtain ⟨ep,rest⟩ := parts rest
      obtain ⟨erole,rest⟩ := parts rest
      obtain ⟨esec,rest⟩ := parts rest
      obtain ⟨eexp,rest⟩ := parts rest
      have a2 := σfire.action R[15].actions[2] (List.getElem_mem ..)
      change tr.actionOccursAt (row "FinishedHandshake" [cls (σ ⟨"nc",.fresh⟩),cls (σ ⟨"C",.pub⟩),cls (.pub "client".toUTF8)]) _ at a2
      rw [et,ea,erole] at a2
      exact ⟨u,a2,lt⟩
    · change some [cls (σ ⟨"ns",.fresh⟩),cls (tuple (σ ⟨"S",.pub⟩) (σ ⟨"C",.pub⟩) (.pub "server".toUTF8) (σ ⟨"ss",.msg⟩) (σ ⟨"es",.msg⟩) (σ ⟨"messages",.msg⟩))] = some [cls tid,cls (tuple actor peer role ss es messages)] at data
      simp only [Option.some.injEq,List.cons.injEq,and_true] at data
      obtain ⟨et,rest⟩ := data
      obtain ⟨ea,rest⟩ := parts rest
      obtain ⟨ep,rest⟩ := parts rest
      obtain ⟨erole,rest⟩ := parts rest
      obtain ⟨esec,rest⟩ := parts rest
      obtain ⟨eexp,rest⟩ := parts rest
      have a2 := σfire.action R[16].actions[2] (List.getElem_mem ..)
      change tr.actionOccursAt (row "FinishedHandshake" [cls (σ ⟨"ns",.fresh⟩),cls (σ ⟨"S",.pub⟩),cls (.pub "server".toUTF8)]) _ at a2
      rw [et,ea,erole] at a2
      exact ⟨u,a2,lt⟩
    · change some [cls (σ ⟨"nc",.fresh⟩),cls (tuple (σ ⟨"C",.pub⟩) (σ ⟨"S",.pub⟩) (.pub "client".toUTF8) (σ ⟨"ss",.msg⟩) (σ ⟨"es",.msg⟩) (σ ⟨"messages",.msg⟩))] = some [cls tid,cls (tuple actor peer role ss es messages)] at data
      simp only [Option.some.injEq,List.cons.injEq,and_true] at data
      obtain ⟨et,rest⟩ := data
      obtain ⟨ea,rest⟩ := parts rest
      obtain ⟨ep,rest⟩ := parts rest
      obtain ⟨erole,rest⟩ := parts rest
      obtain ⟨esec,rest⟩ := parts rest
      obtain ⟨eexp,rest⟩ := parts rest
      have a2 := σfire.action R[17].actions[2] (List.getElem_mem ..)
      change tr.actionOccursAt (row "FinishedHandshake" [cls (σ ⟨"nc",.fresh⟩),cls (σ ⟨"C",.pub⟩),cls (.pub "client".toUTF8)]) _ at a2
      rw [et,ea,erole] at a2
      exact ⟨u,a2,lt⟩
  obtain ⟨j,trans,keys,inst,ji⟩ := running
  obtain ⟨k,doneAt,ki⟩ := finished
  exact ⟨j,k,⟨⟨⟨⟨trans,keys⟩,inst⟩,doneAt⟩,ji⟩,ki⟩

#tamarin_check_axioms proof
end TLS_13_secrets.session_origin
