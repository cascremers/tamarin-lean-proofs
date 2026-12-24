import External.saml_sso.Shared.TLS
import TamarinDyLean.ProtocolProofs.ActionArguments

open SAML_signed_norelaystate_weakid

namespace SAML_signed_norelaystate_weakid_ClientSP.https_typing
open Tamarin.Semantics GroundExecution Envelope TLS

theorem proof : SAML_signed_norelaystate_weakid_ClientSP.https_typing := by
  intro tr adm θ _
  constructor
  · intro msg _ t seen
    obtain ⟨ep,he,σ,σfire,actEq⟩ := T.firing_of_action adm.1 seen
    change ep ∈ [(R[14],R[14].actions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    replace actEq := congrArg (fun f : GFact FV PV E => f.args) actEq
    have field := (List.cons.inj actEq).1
    change cls (.app "https_response" [σ ⟨"tls_session_id",.fresh⟩, σ ⟨"message",.msg⟩]) = cls msg at field
    obtain ⟨ep,he,τ,u,lt,τfire,emitted⟩ := responseOrigin σfire R[14].premises[1] (List.getElem_mem ..) [σ ⟨"tls_session_id",.fresh⟩, σ ⟨"message",.msg⟩] rfl
    change ep ∈ [(R[16],R[16].conclusions[0].args[0]), (R[18],R[18].conclusions[1].args[0]), (R[20],R[20].conclusions[0].args[0]), (R[21],R[21].conclusions[1].args[0]), (R[22],R[22].conclusions[1].args[0]), (R[23],R[23].conclusions[0].args[0])] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      have session := subEq emitted [0] (x := τ ⟨"tls_session_id",.fresh⟩) (y := σ ⟨"tls_session_id",.fresh⟩) rfl rfl
      obtain ⟨ep,he,w,wTime,wLt,wfire,wEq⟩ := σfire.origin R[14].premises[0] (List.getElem_mem ..)
      change ep ∈ [(R[13],R[13].conclusions[1])] at he
      obtain rfl := List.mem_singleton.mp he
      replace wEq := congrArg (fun f : GFact FV PV E => f.args) wEq
      change [cls (w ⟨"tls_session_id",.fresh⟩)] = [cls (σ ⟨"tls_session_id",.fresh⟩)] at wEq
      simp only [List.cons.injEq,and_true] at wEq
      have cl := client wfire R[13].premises[1] (List.getElem_mem ..) rfl rfl
      have corruptC := compromised wfire R[13].premises[2] (List.getElem_mem ..) rfl rfl
      obtain ⟨_,sv⟩ := server τfire R[16].premises[2] (List.getElem_mem ..) rfl rfl
      have corruptS := compromised τfire R[16].premises[1] (List.getElem_mem ..) rfl rfl
      change Start (tr := tr) _ (cls (τ ⟨"Agent",.pub⟩)) (cls (τ ⟨"tls_session_id",.fresh⟩)) at sv
      rw [session,← wEq] at sv
      have serverEq := (endpoints adm.1 cl sv).2
      change Comp (tr := tr) (cls (τ ⟨"Agent",.pub⟩)) at corruptS
      rw [← serverEq] at corruptS
      exact oneHonest adm (c := (⟨w ⟨"Agent",.pub⟩, T.built_term (by intro h; contradiction) wfire.sorted (.var ⟨"Agent",.pub⟩) (by decide +kernel)⟩ : Value T.sig)) (s := (⟨w ⟨"Server",.pub⟩, T.built_term (by intro h; contradiction) wfire.sorted (.var ⟨"Server",.pub⟩) (by decide +kernel)⟩ : Value T.sig)) (id := (⟨w ⟨"tls_session_id",.fresh⟩, T.built_term (by intro h; contradiction) wfire.sorted (.var ⟨"tls_session_id",.fresh⟩) (by decide +kernel)⟩ : Value T.sig)) cl corruptC corruptS
    · have reported := τfire.action R[18].actions[2] (List.getElem_mem ..)
      change tr.actionOccursAt (row "Https_Response" [cls ((R[18].conclusions[1].args[0]).inst τ)]) u at reported
      rw [emitted,field] at reported
      exact ⟨u,reported,lt⟩
    · have reported := τfire.action R[20].actions[4] (List.getElem_mem ..)
      change tr.actionOccursAt (row "Https_Response" [cls ((R[20].conclusions[0].args[0]).inst τ)]) u at reported
      rw [emitted,field] at reported
      exact ⟨u,reported,lt⟩
    · have reported := τfire.action R[21].actions[1] (List.getElem_mem ..)
      change tr.actionOccursAt (row "Https_Response" [cls ((R[21].conclusions[1].args[0]).inst τ)]) u at reported
      rw [emitted,field] at reported
      exact ⟨u,reported,lt⟩
    · have reported := τfire.action R[22].actions[1] (List.getElem_mem ..)
      change tr.actionOccursAt (row "Https_Response" [cls ((R[22].conclusions[1].args[0]).inst τ)]) u at reported
      rw [emitted,field] at reported
      exact ⟨u,reported,lt⟩
    · have reported := τfire.action R[23].actions[3] (List.getElem_mem ..)
      change tr.actionOccursAt (row "Https_Response" [cls ((R[23].conclusions[0].args[0]).inst τ)]) u at reported
      rw [emitted,field] at reported
      exact ⟨u,reported,lt⟩
  · intro msg _ t seen
    obtain ⟨ep,he,σ,σfire,actEq⟩ := T.firing_of_action adm.1 seen
    change ep ∈ [(R[15],R[15].actions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    replace actEq := congrArg (fun f : GFact FV PV E => f.args) actEq
    have field := (List.cons.inj actEq).1
    change cls (.app "https_request" [σ ⟨"Agent",.pub⟩, σ ⟨"tls_session_id",.fresh⟩, σ ⟨"message",.msg⟩]) = cls msg at field
    obtain ⟨ep,he,τ,u,lt,τfire,emitted⟩ := requestOrigin σfire R[15].premises[0] (List.getElem_mem ..) [σ ⟨"Agent",.pub⟩, σ ⟨"tls_session_id",.fresh⟩, σ ⟨"message",.msg⟩] rfl
    change ep ∈ [(R[13],R[13].conclusions[0].args[0]), (R[19],R[19].conclusions[1].args[0]), (R[24],R[24].conclusions[1].args[0]), (R[25],R[25].conclusions[1].args[0]), (R[26],R[26].conclusions[1].args[0]), (R[27],R[27].conclusions[1].args[0])] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      have target := subEq emitted [0] (x := τ ⟨"Server",.pub⟩) (y := σ ⟨"Agent",.pub⟩) rfl rfl
      have cl := client τfire R[13].premises[1] (List.getElem_mem ..) rfl rfl
      have corruptC := compromised τfire R[13].premises[2] (List.getElem_mem ..) rfl rfl
      have corruptS := compromised σfire R[15].premises[1] (List.getElem_mem ..) rfl rfl
      change Comp (tr := tr) (cls (σ ⟨"Agent",.pub⟩)) at corruptS
      rw [← target] at corruptS
      exact oneHonest adm (c := (⟨τ ⟨"Agent",.pub⟩, T.built_term (by intro h; contradiction) τfire.sorted (.var ⟨"Agent",.pub⟩) (by decide +kernel)⟩ : Value T.sig)) (s := (⟨τ ⟨"Server",.pub⟩, T.built_term (by intro h; contradiction) τfire.sorted (.var ⟨"Server",.pub⟩) (by decide +kernel)⟩ : Value T.sig)) (id := (⟨τ ⟨"tls_session_id",.fresh⟩, T.built_term (by intro h; contradiction) τfire.sorted (.var ⟨"tls_session_id",.fresh⟩) (by decide +kernel)⟩ : Value T.sig)) cl corruptC corruptS
    · have reported := τfire.action R[19].actions[2] (List.getElem_mem ..)
      change tr.actionOccursAt (row "Https_Request" [cls ((R[19].conclusions[1].args[0]).inst τ)]) u at reported
      rw [emitted,field] at reported
      exact ⟨u,reported,lt⟩
    · have reported := τfire.action R[24].actions[2] (List.getElem_mem ..)
      change tr.actionOccursAt (row "Https_Request" [cls ((R[24].conclusions[1].args[0]).inst τ)]) u at reported
      rw [emitted,field] at reported
      exact ⟨u,reported,lt⟩
    · have reported := τfire.action R[25].actions[0] (List.getElem_mem ..)
      change tr.actionOccursAt (row "Https_Request" [cls ((R[25].conclusions[1].args[0]).inst τ)]) u at reported
      rw [emitted,field] at reported
      exact ⟨u,reported,lt⟩
    · have reported := τfire.action R[26].actions[0] (List.getElem_mem ..)
      change tr.actionOccursAt (row "Https_Request" [cls ((R[26].conclusions[1].args[0]).inst τ)]) u at reported
      rw [emitted,field] at reported
      exact ⟨u,reported,lt⟩
    · have reported := τfire.action R[27].actions[1] (List.getElem_mem ..)
      change tr.actionOccursAt (row "Https_Request" [cls ((R[27].conclusions[1].args[0]).inst τ)]) u at reported
      rw [emitted,field] at reported
      exact ⟨u,reported,lt⟩

#tamarin_check_axioms proof
end SAML_signed_norelaystate_weakid_ClientSP.https_typing
