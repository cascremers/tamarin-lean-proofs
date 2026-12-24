import External._5g_prose_cp_aka_fix2._5G_ProSe_CP_AKA_fix2.Path
import TamarinDyLean.ProtocolProofs.ActionArguments

namespace CP_5G_Prose_authentication_protocol.weakagreement_SN_relay_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev_noAllchanRev
open Tamarin.Semantics TupleTags CP_5G_Prose_authentication_protocol.Path

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem proof : CP_5G_Prose_authentication_protocol.weakagreement_SN_relay_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev_noAllchanRev := by
  intro tr adm θ _ msg_a _ msg_b _ msg_t _ time_i seen
  by_cases broken : Revealed tr
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (broken))))))
  apply Or.inl
  obtain ⟨ep, he, σ1, fire1, args1⟩ := Theory.taggedEmission adm.1 signature seen
    [⟨2, [.left], "SN"⟩, ⟨2, [.right, .left], "relay"⟩]
    (by
      intro tag member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl | rfl
      · change some (field [.left] (cls (pair (lit "SN") (pair (lit "relay") msg_t)))) = some (cls (lit "SN"))
        simp only [field,fstPair,sndPair]
      · change some (field [.right, .left] (cls (pair (lit "SN") (pair (lit "relay") msg_t)))) = some (cls (lit "relay"))
        simp only [field,fstPair,sndPair])
  change ep ∈ [(sourceTheory.rules[37], sourceTheory.rules[37].actions[4]), (sourceTheory.rules[37], sourceTheory.rules[37].actions[5]), (sourceTheory.rules[37], sourceTheory.rules[37].actions[6])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl
  · obtain ⟨ep,member,σ2,t2,lt2,fire2,fact2⟩ := fire1.origin sourceTheory.rules[37].premises[0] (List.getElem_mem ..)
    change ep ∈ [(sourceTheory.rules[31], sourceTheory.rules[31].conclusions[0])] at member
    obtain rfl := List.mem_singleton.mp member
    have args2 := congrArg (fun f : GFact FV PV E => f.args) fact2
    obtain ⟨ep,member,σ3,t3,lt3,fire3,fact3⟩ := fire2.origin sourceTheory.rules[31].premises[0] (List.getElem_mem ..)
    change ep ∈ [(sourceTheory.rules[28], sourceTheory.rules[28].conclusions[0])] at member
    obtain rfl := List.mem_singleton.mp member
    have args3 := congrArg (fun f : GFact FV PV E => f.args) fact3
    obtain ⟨ep, member, σ4, t4, lt4, fire4, args4⟩ := transmission broken fire3 sourceTheory.rules[28].premises[1] (List.getElem_mem ..) rfl
      "relayauthresponse" (pair (σ3 ⟨"XRES", .msg⟩) (σ3 ⟨"AT_MAC_UE", .msg⟩)) rfl
    change ep ∈ [(sourceTheory.rules[26], sourceTheory.rules[26].conclusions[1])] at member
    obtain rfl := List.mem_singleton.mp member
    have eq0 : cls (σ1 ⟨"idSN", .fresh⟩) = cls msg_a := (List.cons.inj args1).1
    have eq1 : cls (σ1 ⟨"supi_relay", .msg⟩) = cls msg_b := (List.cons.inj (List.cons.inj args1).2).1
    have eq6 : cls (σ2 ⟨"idSN", .fresh⟩) = cls (σ1 ⟨"idSN", .fresh⟩) := (List.cons.inj (List.cons.inj args2).2).1
    have eq8 : cls (σ2 ⟨"supi_relay", .msg⟩) = cls (σ1 ⟨"supi_relay", .msg⟩) := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj args2).2).2).2).1
    have eq18 : cls (σ3 ⟨"idSN", .fresh⟩) = cls (σ2 ⟨"idSN", .fresh⟩) := (List.cons.inj (List.cons.inj args3).2).1
    have eq20 : cls (σ3 ⟨"supi_relay", .msg⟩) = cls (σ2 ⟨"supi_relay", .msg⟩) := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj args3).2).2).2).1
    have eq27 : cls (σ4 ⟨"supi_relay", .fresh⟩) = cls (σ3 ⟨"supi_relay", .msg⟩) := (List.cons.inj (List.cons.inj args4).2).1
    have eq28 : cls (σ4 ⟨"idSN", .fresh⟩) = cls (σ3 ⟨"idSN", .fresh⟩) := (List.cons.inj (List.cons.inj (List.cons.inj args4).2).2).1
    have witness := fire4.action sourceTheory.rules[26].actions[1] (List.getElem_mem ..)
    change tr.actionOccursAt ⟨"Running",false,[cls (σ4 ⟨"supi_relay", .fresh⟩), cls (σ4 ⟨"idSN", .fresh⟩), cls (pair (lit "SN") (pair (lit "relay") (pair (lit "RSC") (σ4 ⟨"RSC", .fresh⟩))))]⟩ t4 at witness
    have arg0 : cls (σ4 ⟨"supi_relay", .fresh⟩) = cls msg_b := (((eq27.trans eq20).trans eq8).trans eq1)
    have arg1 : cls (σ4 ⟨"idSN", .fresh⟩) = cls msg_a := (((eq28.trans eq18).trans eq6).trans eq0)
    have argsEq : [cls (σ4 ⟨"supi_relay", .fresh⟩), cls (σ4 ⟨"idSN", .fresh⟩), cls (pair (lit "SN") (pair (lit "relay") (pair (lit "RSC") (σ4 ⟨"RSC", .fresh⟩))))] = [cls msg_b, cls msg_a, cls (pair (lit "SN") (pair (lit "relay") (pair (lit "RSC") (σ4 ⟨"RSC", .fresh⟩))))] := (congr (congrArg List.cons arg0) (congr (congrArg List.cons arg1) (congr (congrArg List.cons rfl) rfl)))
    rw [argsEq] at witness
    exact ⟨(pair (lit "SN") (pair (lit "relay") (pair (lit "RSC") (σ4 ⟨"RSC", .fresh⟩)))), sourceTheory.built_term (by intro h; contradiction) fire4.sorted (.app "pair" [(.pub "SN"), (.app "pair" [(.pub "relay"), (.app "pair" [(.pub "RSC"), (.var ⟨"RSC", .fresh⟩)])])]) (by decide +kernel), t4, witness⟩
  · obtain ⟨ep,member,σ2,t2,lt2,fire2,fact2⟩ := fire1.origin sourceTheory.rules[37].premises[0] (List.getElem_mem ..)
    change ep ∈ [(sourceTheory.rules[31], sourceTheory.rules[31].conclusions[0])] at member
    obtain rfl := List.mem_singleton.mp member
    have args2 := congrArg (fun f : GFact FV PV E => f.args) fact2
    obtain ⟨ep,member,σ3,t3,lt3,fire3,fact3⟩ := fire2.origin sourceTheory.rules[31].premises[0] (List.getElem_mem ..)
    change ep ∈ [(sourceTheory.rules[28], sourceTheory.rules[28].conclusions[0])] at member
    obtain rfl := List.mem_singleton.mp member
    have args3 := congrArg (fun f : GFact FV PV E => f.args) fact3
    obtain ⟨ep, member, σ4, t4, lt4, fire4, args4⟩ := transmission broken fire3 sourceTheory.rules[28].premises[1] (List.getElem_mem ..) rfl
      "relayauthresponse" (pair (σ3 ⟨"XRES", .msg⟩) (σ3 ⟨"AT_MAC_UE", .msg⟩)) rfl
    change ep ∈ [(sourceTheory.rules[26], sourceTheory.rules[26].conclusions[1])] at member
    obtain rfl := List.mem_singleton.mp member
    have eq0 : cls (σ1 ⟨"idSN", .fresh⟩) = cls msg_a := (List.cons.inj args1).1
    have eq1 : cls (σ1 ⟨"supi_relay", .msg⟩) = cls msg_b := (List.cons.inj (List.cons.inj args1).2).1
    have eq6 : cls (σ2 ⟨"idSN", .fresh⟩) = cls (σ1 ⟨"idSN", .fresh⟩) := (List.cons.inj (List.cons.inj args2).2).1
    have eq8 : cls (σ2 ⟨"supi_relay", .msg⟩) = cls (σ1 ⟨"supi_relay", .msg⟩) := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj args2).2).2).2).1
    have eq18 : cls (σ3 ⟨"idSN", .fresh⟩) = cls (σ2 ⟨"idSN", .fresh⟩) := (List.cons.inj (List.cons.inj args3).2).1
    have eq20 : cls (σ3 ⟨"supi_relay", .msg⟩) = cls (σ2 ⟨"supi_relay", .msg⟩) := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj args3).2).2).2).1
    have eq27 : cls (σ4 ⟨"supi_relay", .fresh⟩) = cls (σ3 ⟨"supi_relay", .msg⟩) := (List.cons.inj (List.cons.inj args4).2).1
    have eq28 : cls (σ4 ⟨"idSN", .fresh⟩) = cls (σ3 ⟨"idSN", .fresh⟩) := (List.cons.inj (List.cons.inj (List.cons.inj args4).2).2).1
    have witness := fire4.action sourceTheory.rules[26].actions[1] (List.getElem_mem ..)
    change tr.actionOccursAt ⟨"Running",false,[cls (σ4 ⟨"supi_relay", .fresh⟩), cls (σ4 ⟨"idSN", .fresh⟩), cls (pair (lit "SN") (pair (lit "relay") (pair (lit "RSC") (σ4 ⟨"RSC", .fresh⟩))))]⟩ t4 at witness
    have arg0 : cls (σ4 ⟨"supi_relay", .fresh⟩) = cls msg_b := (((eq27.trans eq20).trans eq8).trans eq1)
    have arg1 : cls (σ4 ⟨"idSN", .fresh⟩) = cls msg_a := (((eq28.trans eq18).trans eq6).trans eq0)
    have argsEq : [cls (σ4 ⟨"supi_relay", .fresh⟩), cls (σ4 ⟨"idSN", .fresh⟩), cls (pair (lit "SN") (pair (lit "relay") (pair (lit "RSC") (σ4 ⟨"RSC", .fresh⟩))))] = [cls msg_b, cls msg_a, cls (pair (lit "SN") (pair (lit "relay") (pair (lit "RSC") (σ4 ⟨"RSC", .fresh⟩))))] := (congr (congrArg List.cons arg0) (congr (congrArg List.cons arg1) (congr (congrArg List.cons rfl) rfl)))
    rw [argsEq] at witness
    exact ⟨(pair (lit "SN") (pair (lit "relay") (pair (lit "RSC") (σ4 ⟨"RSC", .fresh⟩)))), sourceTheory.built_term (by intro h; contradiction) fire4.sorted (.app "pair" [(.pub "SN"), (.app "pair" [(.pub "relay"), (.app "pair" [(.pub "RSC"), (.var ⟨"RSC", .fresh⟩)])])]) (by decide +kernel), t4, witness⟩
  · obtain ⟨ep,member,σ2,t2,lt2,fire2,fact2⟩ := fire1.origin sourceTheory.rules[37].premises[0] (List.getElem_mem ..)
    change ep ∈ [(sourceTheory.rules[31], sourceTheory.rules[31].conclusions[0])] at member
    obtain rfl := List.mem_singleton.mp member
    have args2 := congrArg (fun f : GFact FV PV E => f.args) fact2
    obtain ⟨ep,member,σ3,t3,lt3,fire3,fact3⟩ := fire2.origin sourceTheory.rules[31].premises[0] (List.getElem_mem ..)
    change ep ∈ [(sourceTheory.rules[28], sourceTheory.rules[28].conclusions[0])] at member
    obtain rfl := List.mem_singleton.mp member
    have args3 := congrArg (fun f : GFact FV PV E => f.args) fact3
    obtain ⟨ep, member, σ4, t4, lt4, fire4, args4⟩ := transmission broken fire3 sourceTheory.rules[28].premises[1] (List.getElem_mem ..) rfl
      "relayauthresponse" (pair (σ3 ⟨"XRES", .msg⟩) (σ3 ⟨"AT_MAC_UE", .msg⟩)) rfl
    change ep ∈ [(sourceTheory.rules[26], sourceTheory.rules[26].conclusions[1])] at member
    obtain rfl := List.mem_singleton.mp member
    have eq0 : cls (σ1 ⟨"idSN", .fresh⟩) = cls msg_a := (List.cons.inj args1).1
    have eq1 : cls (σ1 ⟨"supi_relay", .msg⟩) = cls msg_b := (List.cons.inj (List.cons.inj args1).2).1
    have eq6 : cls (σ2 ⟨"idSN", .fresh⟩) = cls (σ1 ⟨"idSN", .fresh⟩) := (List.cons.inj (List.cons.inj args2).2).1
    have eq8 : cls (σ2 ⟨"supi_relay", .msg⟩) = cls (σ1 ⟨"supi_relay", .msg⟩) := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj args2).2).2).2).1
    have eq18 : cls (σ3 ⟨"idSN", .fresh⟩) = cls (σ2 ⟨"idSN", .fresh⟩) := (List.cons.inj (List.cons.inj args3).2).1
    have eq20 : cls (σ3 ⟨"supi_relay", .msg⟩) = cls (σ2 ⟨"supi_relay", .msg⟩) := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj args3).2).2).2).1
    have eq27 : cls (σ4 ⟨"supi_relay", .fresh⟩) = cls (σ3 ⟨"supi_relay", .msg⟩) := (List.cons.inj (List.cons.inj args4).2).1
    have eq28 : cls (σ4 ⟨"idSN", .fresh⟩) = cls (σ3 ⟨"idSN", .fresh⟩) := (List.cons.inj (List.cons.inj (List.cons.inj args4).2).2).1
    have witness := fire4.action sourceTheory.rules[26].actions[1] (List.getElem_mem ..)
    change tr.actionOccursAt ⟨"Running",false,[cls (σ4 ⟨"supi_relay", .fresh⟩), cls (σ4 ⟨"idSN", .fresh⟩), cls (pair (lit "SN") (pair (lit "relay") (pair (lit "RSC") (σ4 ⟨"RSC", .fresh⟩))))]⟩ t4 at witness
    have arg0 : cls (σ4 ⟨"supi_relay", .fresh⟩) = cls msg_b := (((eq27.trans eq20).trans eq8).trans eq1)
    have arg1 : cls (σ4 ⟨"idSN", .fresh⟩) = cls msg_a := (((eq28.trans eq18).trans eq6).trans eq0)
    have argsEq : [cls (σ4 ⟨"supi_relay", .fresh⟩), cls (σ4 ⟨"idSN", .fresh⟩), cls (pair (lit "SN") (pair (lit "relay") (pair (lit "RSC") (σ4 ⟨"RSC", .fresh⟩))))] = [cls msg_b, cls msg_a, cls (pair (lit "SN") (pair (lit "relay") (pair (lit "RSC") (σ4 ⟨"RSC", .fresh⟩))))] := (congr (congrArg List.cons arg0) (congr (congrArg List.cons arg1) (congr (congrArg List.cons rfl) rfl)))
    rw [argsEq] at witness
    exact ⟨(pair (lit "SN") (pair (lit "relay") (pair (lit "RSC") (σ4 ⟨"RSC", .fresh⟩)))), sourceTheory.built_term (by intro h; contradiction) fire4.sorted (.app "pair" [(.pub "SN"), (.app "pair" [(.pub "relay"), (.app "pair" [(.pub "RSC"), (.var ⟨"RSC", .fresh⟩)])])]) (by decide +kernel), t4, witness⟩

#tamarin_check_axioms proof
end CP_5G_Prose_authentication_protocol.weakagreement_SN_relay_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev_noAllchanRev
