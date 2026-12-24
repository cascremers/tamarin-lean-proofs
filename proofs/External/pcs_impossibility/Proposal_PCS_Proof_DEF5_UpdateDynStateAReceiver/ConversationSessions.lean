import External.pcs_impossibility.Proposal_PCS_Proof_DEF5_UpdateDynStateAReceiver.CompromiseHistory
import TamarinDyLean.ProtocolProofs.FreshDetermines
import TamarinDyLean.ProtocolProofs.ActionArguments

namespace Proposal.ConversationSessions
open Tamarin.Semantics GroundExecution CausalPredecessor ConversationKeys MarkedRoots
set_option maxHeartbeats 2000000
abbrev time (i : Nat) : Rat := ((i+1 : Nat) : Rat)
abbrev sid (σ : GSubst FV PV) := cls (fr σ "sid")
abbrev session (σ : GSubst FV PV) := sid σ :: parties σ
abbrev creation (σ : GSubst FV PV) := row "CreateDynamicState" (session σ ++ [cls (initial σ)])

inductive Init where | honest | copiedB | copiedA
def Init.rule : Init → Rule | .honest => R[2] | .copiedB => R[8] | .copiedA => R[9]
structure Start (ex : Exe) where
  kind : Init
  index : Nat
  env : GSubst FV PV
  fire : Execution.Fired T ex index kind.rule env

theorem Start.seen {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (c : Start ex) :
    ex.trace.actionOccursAt (creation c.env) (time c.index) := by
  cases c with | mk k i σ fire =>
  cases k with
  | honest => exact (fire.firingAt valid).action R[2].actions[0] (List.getElem_mem ..)
  | copiedB => exact (fire.firingAt valid).action R[8].actions[0] (List.getElem_mem ..)
  | copiedA => exact (fire.firingAt valid).action R[9].actions[0] (List.getElem_mem ..)

theorem Start.sameSid {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (a b : Start ex)
    (eq : a.index = b.index) : sid a.env = sid b.env := by
  have seen := a.seen valid
  rw [eq] at seen
  have e := Theory.sameTimeAction (T := T) ⟨ex,valid,rfl⟩ "CreateDynamicState" (by decide +kernel) rfl rfl seen (b.seen valid)
  exact Option.some.inj (field e 0)

inductive Side where | a | b
def Side.state : Side → String | .a => "DynamicStateA" | .b => "DynamicStateB"
def Side.sender : Side → String | .a => "UpdateDynamicStateA_Sender" | .b => "UpdateDynamicStateB_Sender"

inductive Update where | aSend | bReceive | bSend | aReceive
def Update.rule : Update → Rule | .aSend => R[3] | .bReceive => R[4] | .bSend => R[5] | .aReceive => R[6]
def Update.side : Update → Side | .aSend | .aReceive => .a | _ => .b
def Update.premise (u : Update) := u.rule.premises[0]?.getD ⟨"",false,[]⟩
def Update.mode : Update → String | .aSend | .bSend => "HonestSendStep" | _ => "HonestReceiveStep"

structure Occurrence (ex : Exe) where
  kind : Update
  index : Nat
  env : GSubst FV PV
  fire : Execution.Fired T ex index kind.rule env

theorem Occurrence.mode {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (u : Occurrence ex) :
    ex.trace.actionOccursAt (row u.kind.mode (session u.env ++ [cls (next u.env)])) (time u.index) := by
  cases u with | mk k i σ fire =>
  cases k with
  | aSend => exact (fire.firingAt valid).action R[3].actions[5] (List.getElem_mem ..)
  | bReceive => exact (fire.firingAt valid).action R[4].actions[5] (List.getElem_mem ..)
  | bSend => exact (fire.firingAt valid).action R[5].actions[5] (List.getElem_mem ..)
  | aReceive => exact (fire.firingAt valid).action R[6].actions[5] (List.getElem_mem ..)

private def views : List TermProjection :=
  [⟨"DynamicStateA",false,[.arg 0,.arg 1,.arg 2,.arg 3,.arg 4]⟩,⟨"DynamicStateB",false,[.arg 0,.arg 1,.arg 2,.arg 3,.arg 4]⟩]

theorem Occurrence.created {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (u : Occurrence ex) :
    ∃ c : Start ex, c.index < u.index ∧ sid c.env = sid u.env ∧ parties c.env = parties u.env := by
  obtain ⟨ep,he,τ,j,lt,src,data⟩ := StateProvenance.originIn views
    [(R[2],R[2].conclusions[0]),(R[2],R[2].conclusions[1]),(R[8],R[8].conclusions[0]),(R[9],R[9].conclusions[0])]
    (by decide +kernel) valid u.fire u.kind.premise (by cases u.kind <;> decide +kernel)
    (k := session u.env) (by cases u.kind <;> rfl)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨⟨.honest,j,τ,src⟩,lt,List.cons.inj (Option.some.inj data)⟩
  · exact ⟨⟨.honest,j,τ,src⟩,lt,List.cons.inj (Option.some.inj data)⟩
  · exact ⟨⟨.copiedB,j,τ,src⟩,lt,List.cons.inj (Option.some.inj data)⟩
  · exact ⟨⟨.copiedA,j,τ,src⟩,lt,List.cons.inj (Option.some.inj data)⟩

theorem Occurrence.ofAction {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {t args}
    (seen : ex.trace.actionOccursAt (row "ReceiveOrSend" args) t) :
    ∃ u : Occurrence ex, t = time u.index ∧ args = session u.env ++ [cls (old u.env),cls (next u.env)] := by
  obtain ⟨ep,he,σ,i,fire,tm,e⟩ := Execution.fired_of_action valid seen
  change ep ∈ [(R[3],R[3].actions[1]),(R[4],R[4].actions[1]),(R[5],R[5].actions[1]),(R[6],R[6].actions[1])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨⟨.aSend,i,σ,fire⟩,tm,(congrArg Fact.args e).symm⟩
  · exact ⟨⟨.bReceive,i,σ,fire⟩,tm,(congrArg Fact.args e).symm⟩
  · exact ⟨⟨.bSend,i,σ,fire⟩,tm,(congrArg Fact.args e).symm⟩
  · exact ⟨⟨.aReceive,i,σ,fire⟩,tm,(congrArg Fact.args e).symm⟩

end Proposal.ConversationSessions
