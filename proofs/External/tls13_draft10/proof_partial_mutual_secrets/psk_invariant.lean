import External.tls13_draft10.proof_partial_mutual_secrets.ReplaySetup
import TamarinDyLean.ProtocolProofs.StateProvenance
import TamarinDyLean.ProtocolProofs.TaggedMessage

namespace TLS_13_secrets.psk_invariant
open Tamarin.Semantics CausalPredecessor
private abbrev T := TLS_13_secrets.deep
private abbrev R := T.rules
private abbrev E := T.sig.equations
private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) E
private abbrev row (n : String) (xs : List (MsgE FV PV E)) : GFact FV PV E := ⟨n,false,xs⟩
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem different {a b : String} (h : a ≠ b) :
    cls (.pub a.toUTF8) ≠ cls (.pub b.toUTF8) := by
  let ok : TamarinDyLean.SigOK T.sig :=
    .of_fragment Replay.bytes_disjoint Replay.confluent (TamarinDyLean.parts_of_report Replay.fragment).1
  exact fun eq => h (String.toByteArray_inj.mp (Term.pub.inj (TamarinDyLean.freeMessage_injective ok rfl rfl rfl eq)))

theorem proof : TLS_13_secrets.psk_invariant := by
  intro tr adm θ _ actor _ peer _ id _ rs _ role _ auth _ i seen
  obtain ⟨ep,he,σ,u,lt,σfire,data⟩ := StateProvenance.ofAction (T := T)
    ⟨"UsePSK",false,[.arg 0,.arg 1,.arg 2,.arg 3,.arg 4,.arg 5]⟩
    [⟨"StoreClientPSK",false,[.arg 0,.arg 1,.arg 2,.arg 3,.pub "client",.arg 5]⟩,⟨"StoreServerPSK",false,[.arg 0,.arg 1,.arg 2,.arg 3,.pub "server",.arg 5]⟩]
    [(R[16],R[16].conclusions[1]), (R[17],R[17].conclusions[1]), (R[22],R[22].conclusions[0]), (R[22],R[22].conclusions[1])] (by decide +kernel) (by decide +kernel) adm.1 seen rfl
    (k := [cls actor,cls id,cls peer,cls rs,cls role,cls auth]) rfl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  all_goals rw [StateProvenance.key_inst] at data
  · change some [cls (σ ⟨"S",.pub⟩),cls (σ ⟨"psk_id",.fresh⟩),cls (σ ⟨"C",.pub⟩),cls (.app "HKDFExpand" [.app "pair" [.app "HKDF" [.app "pair" [.app "HKDF" [.app "pair" [.pub "0".toUTF8, .app "pair" [σ ⟨"ss",.msg⟩, .app "pair" [.pub "extractedSS".toUTF8, .pub "256".toUTF8]]]], .app "pair" [.app "HKDF" [.app "pair" [.pub "0".toUTF8, .app "pair" [σ ⟨"es",.msg⟩, .app "pair" [.pub "extractedES".toUTF8, .pub "256".toUTF8]]]], .app "pair" [.pub "master_secret".toUTF8, .pub "256".toUTF8]]]], .app "pair" [.pub "resumption_master_secret".toUTF8, .app "pair" [.app "h" [.app "h" [σ ⟨"messages",.msg⟩]], .pub "256".toUTF8]]]]),cls (.pub "server".toUTF8),cls (σ ⟨"auth_status",.msg⟩)] = some [cls actor,cls id,cls peer,cls rs,cls role,cls auth] at data
    simp only [Option.some.injEq,List.cons.injEq,and_true] at data
    obtain ⟨ea,ei,ep,er,erole,eauth⟩ := data
    have a3 := σfire.action R[16].actions[3] (List.getElem_mem ..)
    change tr.actionOccursAt (row "RunningPSK" [cls (σ ⟨"S",.pub⟩),cls (σ ⟨"C",.pub⟩),cls (.pub "server".toUTF8),cls (.app "pair" [σ ⟨"psk_id",.fresh⟩, .app "HKDFExpand" [.app "pair" [.app "HKDF" [.app "pair" [.app "HKDF" [.app "pair" [.pub "0".toUTF8, .app "pair" [σ ⟨"ss",.msg⟩, .app "pair" [.pub "extractedSS".toUTF8, .pub "256".toUTF8]]]], .app "pair" [.app "HKDF" [.app "pair" [.pub "0".toUTF8, .app "pair" [σ ⟨"es",.msg⟩, .app "pair" [.pub "extractedES".toUTF8, .pub "256".toUTF8]]]], .app "pair" [.pub "master_secret".toUTF8, .pub "256".toUTF8]]]], .app "pair" [.pub "resumption_master_secret".toUTF8, .app "pair" [.app "h" [.app "h" [σ ⟨"messages",.msg⟩]], .pub "256".toUTF8]]]]])]) _ at a3
    have a4 := σfire.action R[16].actions[4] (List.getElem_mem ..)
    change tr.actionOccursAt (row "AuthStatus" [cls (σ ⟨"S",.pub⟩),cls (σ ⟨"C",.pub⟩),cls (.pub "server".toUTF8),cls (σ ⟨"auth_status",.msg⟩)]) _ at a4
    have packed := pairClassCong ei er
    change cls _ = cls _ at packed
    rw [ea,ep,erole,packed] at a3
    rw [ea,ep,erole,eauth] at a4
    exact Or.inl ⟨u,⟨a3,a4⟩,lt⟩
  · change some [cls (σ ⟨"C",.pub⟩),cls (σ ⟨"psk_id",.fresh⟩),cls (σ ⟨"S",.pub⟩),cls (.app "HKDFExpand" [.app "pair" [.app "HKDF" [.app "pair" [.app "HKDF" [.app "pair" [.pub "0".toUTF8, .app "pair" [σ ⟨"ss",.msg⟩, .app "pair" [.pub "extractedSS".toUTF8, .pub "256".toUTF8]]]], .app "pair" [.app "HKDF" [.app "pair" [.pub "0".toUTF8, .app "pair" [σ ⟨"es",.msg⟩, .app "pair" [.pub "extractedES".toUTF8, .pub "256".toUTF8]]]], .app "pair" [.pub "master_secret".toUTF8, .pub "256".toUTF8]]]], .app "pair" [.pub "resumption_master_secret".toUTF8, .app "pair" [.app "h" [.app "h" [σ ⟨"messages",.msg⟩]], .pub "256".toUTF8]]]]),cls (.pub "client".toUTF8),cls (σ ⟨"auth_status",.msg⟩)] = some [cls actor,cls id,cls peer,cls rs,cls role,cls auth] at data
    simp only [Option.some.injEq,List.cons.injEq,and_true] at data
    obtain ⟨ea,ei,ep,er,erole,eauth⟩ := data
    have a3 := σfire.action R[17].actions[3] (List.getElem_mem ..)
    change tr.actionOccursAt (row "RunningPSK" [cls (σ ⟨"C",.pub⟩),cls (σ ⟨"S",.pub⟩),cls (.pub "client".toUTF8),cls (.app "pair" [σ ⟨"psk_id",.fresh⟩, .app "HKDFExpand" [.app "pair" [.app "HKDF" [.app "pair" [.app "HKDF" [.app "pair" [.pub "0".toUTF8, .app "pair" [σ ⟨"ss",.msg⟩, .app "pair" [.pub "extractedSS".toUTF8, .pub "256".toUTF8]]]], .app "pair" [.app "HKDF" [.app "pair" [.pub "0".toUTF8, .app "pair" [σ ⟨"es",.msg⟩, .app "pair" [.pub "extractedES".toUTF8, .pub "256".toUTF8]]]], .app "pair" [.pub "master_secret".toUTF8, .pub "256".toUTF8]]]], .app "pair" [.pub "resumption_master_secret".toUTF8, .app "pair" [.app "h" [.app "h" [σ ⟨"messages",.msg⟩]], .pub "256".toUTF8]]]]])]) _ at a3
    have a4 := σfire.action R[17].actions[4] (List.getElem_mem ..)
    change tr.actionOccursAt (row "AuthStatus" [cls (σ ⟨"C",.pub⟩),cls (σ ⟨"S",.pub⟩),cls (.pub "client".toUTF8),cls (σ ⟨"auth_status",.msg⟩)]) _ at a4
    have packed := pairClassCong ei er
    change cls _ = cls _ at packed
    rw [ea,ep,erole,packed] at a3
    rw [ea,ep,erole,eauth] at a4
    exact Or.inl ⟨u,⟨a3,a4⟩,lt⟩
  · change some [cls (σ ⟨"C",.pub⟩),cls (σ ⟨"psk_id",.fresh⟩),cls (σ ⟨"S",.pub⟩),cls (σ ⟨"rs",.fresh⟩),cls (.pub "client".toUTF8),cls (.pub "no_auth".toUTF8)] = some [cls actor,cls id,cls peer,cls rs,cls role,cls auth] at data
    simp only [Option.some.injEq,List.cons.injEq,and_true] at data
    obtain ⟨ea,ei,ep,er,erole,eauth⟩ := data
    have a0 := σfire.action R[22].actions[0] (List.getElem_mem ..)
    change tr.actionOccursAt (row "GenPSK" [cls (σ ⟨"S",.pub⟩),cls (.pub "server".toUTF8)]) _ at a0
    have a1 := σfire.action R[22].actions[1] (List.getElem_mem ..)
    change tr.actionOccursAt (row "GenPSK" [cls (σ ⟨"C",.pub⟩),cls (.pub "client".toUTF8)]) _ at a1
    have a2 := σfire.action R[22].actions[2] (List.getElem_mem ..)
    change tr.actionOccursAt (row "FreshPSK" [cls (σ ⟨"psk_id",.fresh⟩),cls (σ ⟨"rs",.fresh⟩)]) _ at a2
    rw [ea,erole] at a1
    rw [ep] at a0
    rw [ei,er] at a2
    exact Or.inr ⟨u,.pub "server".toUTF8,.pub _,⟨⟨⟨⟨a2,a1⟩,a0⟩,lt⟩,
      fun eq => different (a := "server") (b := "client") (by decide) ((Msg.cls_eq_iff.mpr eq).trans erole.symm)⟩,
      Msg.cls_eq_iff.mp eauth.symm⟩
  · change some [cls (σ ⟨"S",.pub⟩),cls (σ ⟨"psk_id",.fresh⟩),cls (σ ⟨"C",.pub⟩),cls (σ ⟨"rs",.fresh⟩),cls (.pub "server".toUTF8),cls (.pub "no_auth".toUTF8)] = some [cls actor,cls id,cls peer,cls rs,cls role,cls auth] at data
    simp only [Option.some.injEq,List.cons.injEq,and_true] at data
    obtain ⟨ea,ei,ep,er,erole,eauth⟩ := data
    have a0 := σfire.action R[22].actions[0] (List.getElem_mem ..)
    change tr.actionOccursAt (row "GenPSK" [cls (σ ⟨"S",.pub⟩),cls (.pub "server".toUTF8)]) _ at a0
    have a1 := σfire.action R[22].actions[1] (List.getElem_mem ..)
    change tr.actionOccursAt (row "GenPSK" [cls (σ ⟨"C",.pub⟩),cls (.pub "client".toUTF8)]) _ at a1
    have a2 := σfire.action R[22].actions[2] (List.getElem_mem ..)
    change tr.actionOccursAt (row "FreshPSK" [cls (σ ⟨"psk_id",.fresh⟩),cls (σ ⟨"rs",.fresh⟩)]) _ at a2
    rw [ea,erole] at a0
    rw [ep] at a1
    rw [ei,er] at a2
    exact Or.inr ⟨u,.pub "client".toUTF8,.pub _,⟨⟨⟨⟨a2,a0⟩,a1⟩,lt⟩,
      fun eq => different (a := "client") (b := "server") (by decide) ((Msg.cls_eq_iff.mpr eq).trans erole.symm)⟩,
      Msg.cls_eq_iff.mp eauth.symm⟩

#tamarin_check_axioms proof
end TLS_13_secrets.psk_invariant
