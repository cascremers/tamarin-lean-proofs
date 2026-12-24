import External._5g_prose_cp_aka_fix2._5G_ProSe_CP_AKA_fix2.Path
import TamarinDyLean.ProtocolProofs.ActionArguments

namespace CP_5G_Prose_authentication_protocol.weakagreement_HN_SN_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev_noAllchanRev
open Tamarin.Semantics TupleTags CP_5G_Prose_authentication_protocol.Path

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem proof : CP_5G_Prose_authentication_protocol.weakagreement_HN_SN_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev_noAllchanRev := by
  intro tr adm θ _ msg_a _ msg_b _ msg_t _ time_i seen
  by_cases broken : Revealed tr
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (broken))))))
  apply Or.inl
  obtain ⟨ep, he, σ1, fire1, args1⟩ := Theory.taggedEmission adm.1 signature seen
    [⟨2, [.left], "HN"⟩, ⟨2, [.right, .left], "SN"⟩]
    (by
      intro tag member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl | rfl
      · change some (field [.left] (cls (pair (lit "HN") (pair (lit "SN") msg_t)))) = some (cls (lit "HN"))
        simp only [field,fstPair,sndPair]
      · change some (field [.right, .left] (cls (pair (lit "HN") (pair (lit "SN") msg_t)))) = some (cls (lit "SN"))
        simp only [field,fstPair,sndPair])
  change ep ∈ [(sourceTheory.rules[38], sourceTheory.rules[38].actions[11])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl
  obtain ⟨ep,member,σ2,t2,lt2,fire2,fact2⟩ := fire1.origin sourceTheory.rules[38].premises[0] (List.getElem_mem ..)
  change ep ∈ [(sourceTheory.rules[30], sourceTheory.rules[30].conclusions[0])] at member
  obtain rfl := List.mem_singleton.mp member
  have args2 := congrArg (fun f : GFact FV PV E => f.args) fact2
  obtain ⟨ep, member, σ3, t3, lt3, fire3, args3⟩ := transmission broken fire2 sourceTheory.rules[30].premises[1] (List.getElem_mem ..) rfl
    "ProseAuthenticateRequest2" _ rfl
  change ep ∈ [(sourceTheory.rules[28], sourceTheory.rules[28].conclusions[1])] at member
  obtain rfl := List.mem_singleton.mp member
  have eq0 : cls (σ1 ⟨"idHN", .fresh⟩) = cls msg_a := (List.cons.inj args1).1
  have eq1 : cls (σ1 ⟨"idSN", .msg⟩) = cls msg_b := (List.cons.inj (List.cons.inj args1).2).1
  have eq5 : cls (σ2 ⟨"idHN", .fresh⟩) = cls (σ1 ⟨"idHN", .fresh⟩) := (List.cons.inj args2).1
  have eq8 : cls (σ2 ⟨"idSN", .msg⟩) = cls (σ1 ⟨"idSN", .msg⟩) := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj args2).2).2).2).1
  have eq22 : cls (σ3 ⟨"idSN", .fresh⟩) = cls (σ2 ⟨"idSN", .msg⟩) := (List.cons.inj (List.cons.inj args3).2).1
  have eq23 : cls (σ3 ⟨"idHN", .msg⟩) = cls (σ2 ⟨"idHN", .fresh⟩) := (List.cons.inj (List.cons.inj (List.cons.inj args3).2).2).1
  have witness := fire3.action sourceTheory.rules[28].actions[1] (List.getElem_mem ..)
  change tr.actionOccursAt ⟨"Running",false,[cls (σ3 ⟨"idSN", .fresh⟩), cls (σ3 ⟨"idHN", .msg⟩), cls (pair (lit "HN") (pair (lit "SN") (pair (lit "RSC") (σ3 ⟨"RSC", .msg⟩))))]⟩ t3 at witness
  have arg0 : cls (σ3 ⟨"idSN", .fresh⟩) = cls msg_b := ((eq22.trans eq8).trans eq1)
  have arg1 : cls (σ3 ⟨"idHN", .msg⟩) = cls msg_a := ((eq23.trans eq5).trans eq0)
  have argsEq : [cls (σ3 ⟨"idSN", .fresh⟩), cls (σ3 ⟨"idHN", .msg⟩), cls (pair (lit "HN") (pair (lit "SN") (pair (lit "RSC") (σ3 ⟨"RSC", .msg⟩))))] = [cls msg_b, cls msg_a, cls (pair (lit "HN") (pair (lit "SN") (pair (lit "RSC") (σ3 ⟨"RSC", .msg⟩))))] := (congr (congrArg List.cons arg0) (congr (congrArg List.cons arg1) (congr (congrArg List.cons rfl) rfl)))
  rw [argsEq] at witness
  exact ⟨(pair (lit "HN") (pair (lit "SN") (pair (lit "RSC") (σ3 ⟨"RSC", .msg⟩)))), sourceTheory.built_term (by intro h; contradiction) fire3.sorted (.app "pair" [(.pub "HN"), (.app "pair" [(.pub "SN"), (.app "pair" [(.pub "RSC"), (.var ⟨"RSC", .msg⟩)])])]) (by decide +kernel), t3, witness⟩

#tamarin_check_axioms proof
end CP_5G_Prose_authentication_protocol.weakagreement_HN_SN_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev_noAllchanRev
