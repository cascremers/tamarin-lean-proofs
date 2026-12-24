import External._5g_prose_cp_aka_fix2._5G_ProSe_CP_AKA_fix2.Path
import TamarinDyLean.ProtocolProofs.ActionArguments

namespace CP_5G_Prose_authentication_protocol.weakagreement_relay_SN_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev_noAllchanRev
open Tamarin.Semantics TupleTags CP_5G_Prose_authentication_protocol.Path

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem proof : CP_5G_Prose_authentication_protocol.weakagreement_relay_SN_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev_noAllchanRev := by
  intro tr adm θ _ msg_a _ msg_b _ msg_t _ time_i seen
  by_cases broken : Revealed tr
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (broken))))))
  apply Or.inl
  obtain ⟨ep, he, σ1, fire1, args1⟩ := Theory.taggedEmission adm.1 signature seen
    [⟨2, [.left], "relay"⟩, ⟨2, [.right, .left], "SN"⟩]
    (by
      intro tag member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl | rfl
      · change some (field [.left] (cls (pair (lit "relay") (pair (lit "SN") msg_t)))) = some (cls (lit "relay"))
        simp only [field,fstPair,sndPair]
      · change some (field [.right, .left] (cls (pair (lit "relay") (pair (lit "SN") msg_t)))) = some (cls (lit "SN"))
        simp only [field,fstPair,sndPair])
  change ep ∈ [(sourceTheory.rules[35], sourceTheory.rules[35].actions[10]), (sourceTheory.rules[35], sourceTheory.rules[35].actions[11]), (sourceTheory.rules[35], sourceTheory.rules[35].actions[12])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl
  · obtain ⟨ep,member,σ2,t2,lt2,fire2,fact2⟩ := fire1.origin sourceTheory.rules[35].premises[0] (List.getElem_mem ..)
    change ep ∈ [(sourceTheory.rules[32], sourceTheory.rules[32].conclusions[0])] at member
    obtain rfl := List.mem_singleton.mp member
    have args2 := congrArg (fun f : GFact FV PV E => f.args) fact2
    obtain ⟨ep, member, σ3, t3, lt3, fire3, args3⟩ := transmission broken fire2 sourceTheory.rules[32].premises[2] (List.getElem_mem ..) rfl
      "relaykeyresponse" (pair (σ2 ⟨"CP_PRUKID", .msg⟩) (pair (σ2 ⟨"K_NRprose", .msg⟩) (σ2 ⟨"Nonce2", .fresh⟩))) rfl
    change ep ∈ [(sourceTheory.rules[31], sourceTheory.rules[31].conclusions[1])] at member
    obtain rfl := List.mem_singleton.mp member
    obtain ⟨ep,member,σ4,t4,lt4,fire4,fact4⟩ := fire3.origin sourceTheory.rules[31].premises[0] (List.getElem_mem ..)
    change ep ∈ [(sourceTheory.rules[28], sourceTheory.rules[28].conclusions[0])] at member
    obtain rfl := List.mem_singleton.mp member
    have args4 := congrArg (fun f : GFact FV PV E => f.args) fact4
    have eq0 : cls (σ1 ⟨"supi_relay", .fresh⟩) = cls msg_a := (List.cons.inj args1).1
    have eq1 : cls (σ1 ⟨"idSN", .fresh⟩) = cls msg_b := (List.cons.inj (List.cons.inj args1).2).1
    have eq9 : cls (σ2 ⟨"idSN", .fresh⟩) = cls (σ1 ⟨"idSN", .fresh⟩) := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj args2).2).2).2).2).1
    have eq11 : cls (σ2 ⟨"supi_relay", .fresh⟩) = cls (σ1 ⟨"supi_relay", .fresh⟩) := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj args2).2).2).2).2).2).2).1
    have eq26 : cls (σ3 ⟨"idSN", .fresh⟩) = cls (σ2 ⟨"idSN", .fresh⟩) := (List.cons.inj (List.cons.inj args3).2).1
    have eq27 : cls (σ3 ⟨"supi_relay", .msg⟩) = cls (σ2 ⟨"supi_relay", .fresh⟩) := (List.cons.inj (List.cons.inj (List.cons.inj args3).2).2).1
    have eq35 : cls (σ4 ⟨"idSN", .fresh⟩) = cls (σ3 ⟨"idSN", .fresh⟩) := (List.cons.inj (List.cons.inj args4).2).1
    have eq37 : cls (σ4 ⟨"supi_relay", .msg⟩) = cls (σ3 ⟨"supi_relay", .msg⟩) := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj args4).2).2).2).1
    have witness := fire4.action sourceTheory.rules[28].actions[2] (List.getElem_mem ..)
    change tr.actionOccursAt ⟨"Running",false,[cls (σ4 ⟨"idSN", .fresh⟩), cls (σ4 ⟨"supi_relay", .msg⟩), cls (pair (lit "relay") (pair (lit "SN") (pair (lit "supi_relay") (σ4 ⟨"supi_relay", .msg⟩))))]⟩ t4 at witness
    have arg0 : cls (σ4 ⟨"idSN", .fresh⟩) = cls msg_b := (((eq35.trans eq26).trans eq9).trans eq1)
    have arg1 : cls (σ4 ⟨"supi_relay", .msg⟩) = cls msg_a := (((eq37.trans eq27).trans eq11).trans eq0)
    have argsEq : [cls (σ4 ⟨"idSN", .fresh⟩), cls (σ4 ⟨"supi_relay", .msg⟩), cls (pair (lit "relay") (pair (lit "SN") (pair (lit "supi_relay") (σ4 ⟨"supi_relay", .msg⟩))))] = [cls msg_b, cls msg_a, cls (pair (lit "relay") (pair (lit "SN") (pair (lit "supi_relay") (σ4 ⟨"supi_relay", .msg⟩))))] := (congr (congrArg List.cons arg0) (congr (congrArg List.cons arg1) (congr (congrArg List.cons rfl) rfl)))
    rw [argsEq] at witness
    exact ⟨(pair (lit "relay") (pair (lit "SN") (pair (lit "supi_relay") (σ4 ⟨"supi_relay", .msg⟩)))), sourceTheory.built_term (by intro h; contradiction) fire4.sorted (.app "pair" [(.pub "relay"), (.app "pair" [(.pub "SN"), (.app "pair" [(.pub "supi_relay"), (.var ⟨"supi_relay", .msg⟩)])])]) (by decide +kernel), t4, witness⟩
  · obtain ⟨ep,member,σ2,t2,lt2,fire2,fact2⟩ := fire1.origin sourceTheory.rules[35].premises[0] (List.getElem_mem ..)
    change ep ∈ [(sourceTheory.rules[32], sourceTheory.rules[32].conclusions[0])] at member
    obtain rfl := List.mem_singleton.mp member
    have args2 := congrArg (fun f : GFact FV PV E => f.args) fact2
    obtain ⟨ep, member, σ3, t3, lt3, fire3, args3⟩ := transmission broken fire2 sourceTheory.rules[32].premises[2] (List.getElem_mem ..) rfl
      "relaykeyresponse" (pair (σ2 ⟨"CP_PRUKID", .msg⟩) (pair (σ2 ⟨"K_NRprose", .msg⟩) (σ2 ⟨"Nonce2", .fresh⟩))) rfl
    change ep ∈ [(sourceTheory.rules[31], sourceTheory.rules[31].conclusions[1])] at member
    obtain rfl := List.mem_singleton.mp member
    obtain ⟨ep,member,σ4,t4,lt4,fire4,fact4⟩ := fire3.origin sourceTheory.rules[31].premises[0] (List.getElem_mem ..)
    change ep ∈ [(sourceTheory.rules[28], sourceTheory.rules[28].conclusions[0])] at member
    obtain rfl := List.mem_singleton.mp member
    have args4 := congrArg (fun f : GFact FV PV E => f.args) fact4
    have eq0 : cls (σ1 ⟨"supi_relay", .fresh⟩) = cls msg_a := (List.cons.inj args1).1
    have eq1 : cls (σ1 ⟨"idSN", .fresh⟩) = cls msg_b := (List.cons.inj (List.cons.inj args1).2).1
    have eq9 : cls (σ2 ⟨"idSN", .fresh⟩) = cls (σ1 ⟨"idSN", .fresh⟩) := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj args2).2).2).2).2).1
    have eq11 : cls (σ2 ⟨"supi_relay", .fresh⟩) = cls (σ1 ⟨"supi_relay", .fresh⟩) := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj args2).2).2).2).2).2).2).1
    have eq26 : cls (σ3 ⟨"idSN", .fresh⟩) = cls (σ2 ⟨"idSN", .fresh⟩) := (List.cons.inj (List.cons.inj args3).2).1
    have eq27 : cls (σ3 ⟨"supi_relay", .msg⟩) = cls (σ2 ⟨"supi_relay", .fresh⟩) := (List.cons.inj (List.cons.inj (List.cons.inj args3).2).2).1
    have eq35 : cls (σ4 ⟨"idSN", .fresh⟩) = cls (σ3 ⟨"idSN", .fresh⟩) := (List.cons.inj (List.cons.inj args4).2).1
    have eq37 : cls (σ4 ⟨"supi_relay", .msg⟩) = cls (σ3 ⟨"supi_relay", .msg⟩) := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj args4).2).2).2).1
    have witness := fire4.action sourceTheory.rules[28].actions[2] (List.getElem_mem ..)
    change tr.actionOccursAt ⟨"Running",false,[cls (σ4 ⟨"idSN", .fresh⟩), cls (σ4 ⟨"supi_relay", .msg⟩), cls (pair (lit "relay") (pair (lit "SN") (pair (lit "supi_relay") (σ4 ⟨"supi_relay", .msg⟩))))]⟩ t4 at witness
    have arg0 : cls (σ4 ⟨"idSN", .fresh⟩) = cls msg_b := (((eq35.trans eq26).trans eq9).trans eq1)
    have arg1 : cls (σ4 ⟨"supi_relay", .msg⟩) = cls msg_a := (((eq37.trans eq27).trans eq11).trans eq0)
    have argsEq : [cls (σ4 ⟨"idSN", .fresh⟩), cls (σ4 ⟨"supi_relay", .msg⟩), cls (pair (lit "relay") (pair (lit "SN") (pair (lit "supi_relay") (σ4 ⟨"supi_relay", .msg⟩))))] = [cls msg_b, cls msg_a, cls (pair (lit "relay") (pair (lit "SN") (pair (lit "supi_relay") (σ4 ⟨"supi_relay", .msg⟩))))] := (congr (congrArg List.cons arg0) (congr (congrArg List.cons arg1) (congr (congrArg List.cons rfl) rfl)))
    rw [argsEq] at witness
    exact ⟨(pair (lit "relay") (pair (lit "SN") (pair (lit "supi_relay") (σ4 ⟨"supi_relay", .msg⟩)))), sourceTheory.built_term (by intro h; contradiction) fire4.sorted (.app "pair" [(.pub "relay"), (.app "pair" [(.pub "SN"), (.app "pair" [(.pub "supi_relay"), (.var ⟨"supi_relay", .msg⟩)])])]) (by decide +kernel), t4, witness⟩
  · obtain ⟨ep,member,σ2,t2,lt2,fire2,fact2⟩ := fire1.origin sourceTheory.rules[35].premises[0] (List.getElem_mem ..)
    change ep ∈ [(sourceTheory.rules[32], sourceTheory.rules[32].conclusions[0])] at member
    obtain rfl := List.mem_singleton.mp member
    have args2 := congrArg (fun f : GFact FV PV E => f.args) fact2
    obtain ⟨ep, member, σ3, t3, lt3, fire3, args3⟩ := transmission broken fire2 sourceTheory.rules[32].premises[2] (List.getElem_mem ..) rfl
      "relaykeyresponse" (pair (σ2 ⟨"CP_PRUKID", .msg⟩) (pair (σ2 ⟨"K_NRprose", .msg⟩) (σ2 ⟨"Nonce2", .fresh⟩))) rfl
    change ep ∈ [(sourceTheory.rules[31], sourceTheory.rules[31].conclusions[1])] at member
    obtain rfl := List.mem_singleton.mp member
    obtain ⟨ep,member,σ4,t4,lt4,fire4,fact4⟩ := fire3.origin sourceTheory.rules[31].premises[0] (List.getElem_mem ..)
    change ep ∈ [(sourceTheory.rules[28], sourceTheory.rules[28].conclusions[0])] at member
    obtain rfl := List.mem_singleton.mp member
    have args4 := congrArg (fun f : GFact FV PV E => f.args) fact4
    have eq0 : cls (σ1 ⟨"supi_relay", .fresh⟩) = cls msg_a := (List.cons.inj args1).1
    have eq1 : cls (σ1 ⟨"idSN", .fresh⟩) = cls msg_b := (List.cons.inj (List.cons.inj args1).2).1
    have eq9 : cls (σ2 ⟨"idSN", .fresh⟩) = cls (σ1 ⟨"idSN", .fresh⟩) := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj args2).2).2).2).2).1
    have eq11 : cls (σ2 ⟨"supi_relay", .fresh⟩) = cls (σ1 ⟨"supi_relay", .fresh⟩) := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj args2).2).2).2).2).2).2).1
    have eq26 : cls (σ3 ⟨"idSN", .fresh⟩) = cls (σ2 ⟨"idSN", .fresh⟩) := (List.cons.inj (List.cons.inj args3).2).1
    have eq27 : cls (σ3 ⟨"supi_relay", .msg⟩) = cls (σ2 ⟨"supi_relay", .fresh⟩) := (List.cons.inj (List.cons.inj (List.cons.inj args3).2).2).1
    have eq35 : cls (σ4 ⟨"idSN", .fresh⟩) = cls (σ3 ⟨"idSN", .fresh⟩) := (List.cons.inj (List.cons.inj args4).2).1
    have eq37 : cls (σ4 ⟨"supi_relay", .msg⟩) = cls (σ3 ⟨"supi_relay", .msg⟩) := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj args4).2).2).2).1
    have witness := fire4.action sourceTheory.rules[28].actions[2] (List.getElem_mem ..)
    change tr.actionOccursAt ⟨"Running",false,[cls (σ4 ⟨"idSN", .fresh⟩), cls (σ4 ⟨"supi_relay", .msg⟩), cls (pair (lit "relay") (pair (lit "SN") (pair (lit "supi_relay") (σ4 ⟨"supi_relay", .msg⟩))))]⟩ t4 at witness
    have arg0 : cls (σ4 ⟨"idSN", .fresh⟩) = cls msg_b := (((eq35.trans eq26).trans eq9).trans eq1)
    have arg1 : cls (σ4 ⟨"supi_relay", .msg⟩) = cls msg_a := (((eq37.trans eq27).trans eq11).trans eq0)
    have argsEq : [cls (σ4 ⟨"idSN", .fresh⟩), cls (σ4 ⟨"supi_relay", .msg⟩), cls (pair (lit "relay") (pair (lit "SN") (pair (lit "supi_relay") (σ4 ⟨"supi_relay", .msg⟩))))] = [cls msg_b, cls msg_a, cls (pair (lit "relay") (pair (lit "SN") (pair (lit "supi_relay") (σ4 ⟨"supi_relay", .msg⟩))))] := (congr (congrArg List.cons arg0) (congr (congrArg List.cons arg1) (congr (congrArg List.cons rfl) rfl)))
    rw [argsEq] at witness
    exact ⟨(pair (lit "relay") (pair (lit "SN") (pair (lit "supi_relay") (σ4 ⟨"supi_relay", .msg⟩)))), sourceTheory.built_term (by intro h; contradiction) fire4.sorted (.app "pair" [(.pub "relay"), (.app "pair" [(.pub "SN"), (.app "pair" [(.pub "supi_relay"), (.var ⟨"supi_relay", .msg⟩)])])]) (by decide +kernel), t4, witness⟩

#tamarin_check_axioms proof
end CP_5G_Prose_authentication_protocol.weakagreement_relay_SN_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev_noAllchanRev
