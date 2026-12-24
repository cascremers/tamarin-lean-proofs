import External.imessage_pq3.model.ChainHalf
import External.imessage_pq3.model.RatchetConnection

namespace iMessagePQ3.SendingRatchet
open Tamarin.Semantics GroundExecution SessionIndex SignatureViews SignedPackets RegisteredKeys
open RatchetKeys (Material)
open SessionEvents (T R Q row)
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

inductive Kind where | initial | withKem | withoutKem
def Kind.send : Kind → Send | .initial => .start | .withKem => .withKem | .withoutKem => .withoutKem
def Kind.ratchet (k : Kind) := (k.send.rule.actions.find? (·.name == "PublicKeyRatchet")).getD k.send.event
def Kind.info (k : Kind) := (k.send.rule.actions.find? (·.name == "SessionInfo")).getD k.send.event
def Kind.material {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (k : Kind) {i σ}
    (fire : Execution.Fired T ex i k.send.rule σ) : Material := match k with
  | .initial => RatchetKeys.material12 (fire.firingAt valid)
  | .withKem => RatchetKeys.material18 (fire.firingAt valid)
  | .withoutKem => RatchetKeys.material19 (fire.firingAt valid)

def secret (s : Send) (i : Nat) (σ : GSubst FV PV) := ((s.secrets.args[i]?.getD (.pub "")).inst σ)
def frame (s : Send) (σ : GSubst FV PV) := [cls (fr σ "id"),cls (pub σ "Me"),cls (pub σ "Them"),
  cls (secret s 0 σ),cls (secret s 1 σ),cls (secret s 2 σ),cls (secret s 3 σ),cls (secret s 4 σ)]

private theorem ofSender {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {time : Rat}
    (toSender : ex.trace.actionOccursAt (row "ToSender" []) time) :
    ∃ k : Kind, ∃ i σ, Execution.Fired T ex i k.send.rule σ ∧ time = ((i+1 : Nat) : Rat) := by
  obtain ⟨ep,he,σ,i,fire,tm,_⟩ := Execution.fired_of_action valid toSender
  change ep ∈ [(R[12],R[12].actions[6]),(R[18],R[18].actions[4]),(R[19],R[19].actions[4])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl
  · exact ⟨.initial,i,σ,fire,tm⟩
  · exact ⟨.withKem,i,σ,fire,tm⟩
  · exact ⟨.withoutKem,i,σ,fire,tm⟩

theorem origin {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (s : Send) {i σ}
    (send : Execution.Fired T ex i s.rule σ) :
    ∃ k : Kind, ∃ j τ, j ≤ i ∧ Execution.Fired T ex j k.send.rule τ ∧ frame k.send τ = frame s σ := by
  cases s with
  | start => exact ⟨.initial,i,σ,Nat.le_refl _,send,rfl⟩
  | withKem => exact ⟨.withKem,i,σ,Nat.le_refl _,send,rfl⟩
  | withoutKem => exact ⟨.withoutKem,i,σ,Nat.le_refl _,send,rfl⟩
  | symmetric =>
    obtain ⟨index,_,t,info,ratchet,dir,lt,_⟩ := RatchetConnection.sender (send.firingAt valid)
    obtain ⟨k,j,τ,issue,rfl⟩ := ofSender valid dir
    have earlier := Rat.natCast_lt_natCast.mp lt
    have f := issue.firingAt valid
    have session := f.identify_action "SessionInfo" rfl k.info (by cases k <;> rfl) info
    have keys := f.identify_action "PublicKeyRatchet" rfl k.ratchet (by cases k <;> rfl) ratchet
    refine ⟨k,j,τ,by omega,issue,?_⟩
    unfold frame
    simp only [List.cons.injEq,and_true]
    cases k <;> exact ⟨Option.some.inj (field session 0),Option.some.inj (field session 2),Option.some.inj (field session 3),
      Option.some.inj (field keys 1),Option.some.inj (field keys 2),Option.some.inj (field keys 7),
      Option.some.inj (field keys 8),Option.some.inj (field keys 9)⟩

theorem root {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (k : Kind) {i σ}
    (fire : Execution.Fired T ex i k.send.rule σ) : secret k.send 4 σ = (RatchetKeys.left (k.material valid fire).seed).term := by
  cases k <;> rfl

end iMessagePQ3.SendingRatchet
