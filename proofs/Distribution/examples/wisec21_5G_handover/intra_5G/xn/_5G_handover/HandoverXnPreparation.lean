import Distribution.examples.wisec21_5G_handover.intra_5G.xn._5G_handover.HandoverXnPreparationChannel
import TamarinDyLean.ProtocolProofs.IndexedBudget

namespace «5G_xn_handover».KeySecurity
open Tamarin.Semantics GroundExecution
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

def Preparation.mode : Preparation → Handover | .horizontal => .horizontal | .vertical => .vertical

structure Prepared (ex : Exe) (σ : GSubst FV PV) where
  branch : Preparation
  subst : GSubst FV PV
  time : Nat
  sent : Execution.Fired T ex time branch.rule subst
  ack : GSubst FV PV
  ackTime : Nat
  received : Execution.Fired T ex ackTime R[18] ack
  channel : cls (subst cid) = cls (ack cid)
  source : cls (subst sran) = cls (σ sran)
  sourceAck : cls (ack sran) = cls (σ sran)
  targetAck : cls (ack target) = cls (σ target)
  old : cls (msg subst "K_gNB") = cls (msg σ "K_gNB")
  counter : cls (branch.mode.counter (count subst)) = cls (count σ)
  dest : cls (subst target) = cls (σ target)

theorem preparation {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (used : Execution.Fired T ex i R[19] σ) : Nonempty (Prepared ex σ) := by
  obtain ⟨ep,found,τ,u,_,ack,eq⟩ := used.origin valid R[19].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[18],R[18].conclusions[0])] at found
  obtain rfl := List.mem_singleton.mp found
  have col (i : Nat) := congrArg (fun p : GFact FV PV E => p.args[i]?) eq
  obtain ⟨ep,found,ρ,j,_,step,eq2⟩ := ack.origin valid R[18].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[15],R[15].conclusions[0]),(R[16],R[16].conclusions[0])] at found
  simp only [List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl|rfl
  all_goals have atStart (i : Nat) := congrArg (fun p : GFact FV PV E => p.args[i]?) eq2
  all_goals
    first | refine ⟨⟨.horizontal,ρ,j,step,τ,u,ack,?_,?_,?_,?_,?_,?_,?_⟩⟩ | refine ⟨⟨.vertical,ρ,j,step,τ,u,ack,?_,?_,?_,?_,?_,?_,?_⟩⟩
    all_goals first
      | exact Option.some.inj (atStart 6)
      | exact Option.some.inj (col 0)
      | exact Option.some.inj (col 3)
      | exact (Option.some.inj (atStart 0)).trans (Option.some.inj (col 0))
      | exact (Option.some.inj (atStart 1)).trans (Option.some.inj (col 1))
      | exact (Option.some.inj (atStart 5)).trans (Option.some.inj (col 5))
      | exact (Option.some.inj (atStart 3)).trans (Option.some.inj (col 3))

private theorem channelFields {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (l n : Preparation) {i j σ τ}
    (f : Execution.Fired T ex i l.rule σ) (g : Execution.Fired T ex j n.rule τ)
    (same : cls (σ cid) = cls (τ cid)) : cls (l.child σ) = cls (n.child τ) ∧ cls (σ sid) = cls (τ sid) := by
  have slot (l : Preparation) : Execution.freshSlot cid ∈ l.rule.premises := by cases l <;> decide +kernel
  have eq := f.sameAllocation g valid clean same (List.mem_map_of_mem (f := Fact.inst E σ) (slot l))
    (List.mem_map_of_mem (f := Fact.inst E τ) (slot n))
  have raw := congrArg (fun r : GroundRuleInstance FV PV E => r.conclusions[1]?.bind (fun p => p.args[3]?)) eq
  cases l <;> cases n
  all_goals
    have parts := pairParts (pairParts (tagParts (s := "ho_req") (t := "ho_req") (Option.some.inj raw)).2).2
    exact ⟨parts.1,(pairParts (pairParts parts.2).2).2⟩

/-- An authentic acknowledgment and request on the allocated Xn channel
identify a single preparation. The peer therefore reports the same target
key and PDU identifier the serving RAN sent on that channel. -/
theorem preparationPeer {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {σ}
    (p : Prepared ex σ) (targetQuiet : ¬ ChannelRelease ex (cls (σ target)))
    (sourceQuiet : ¬ ChannelRelease ex (cls (σ sran))) :
    ∃ τ j, Execution.Fired T ex j R[17] τ ∧ cls (τ target) = cls (σ target) ∧
      cls (p.branch.child p.subst) = cls (star τ) ∧ cls (p.subst sid) = cls (τ sid) := by
  obtain ⟨τ,j,peer,channel,node,sender⟩ := ackSource valid p.received (p.targetAck.symm ▸ targetQuiet)
  obtain ⟨l,ρ,k,req,id,session,key⟩ := requestSource valid peer ((sender.trans p.sourceAck).symm ▸ sourceQuiet)
  obtain ⟨child,pdu⟩ := channelFields valid p.branch l p.sent req (p.channel.trans (channel.symm.trans id.symm))
  exact ⟨τ,j,peer,node.trans p.targetAck,child.trans key,pdu.trans session⟩

theorem oneUserHandover {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i j σ τ} (l n : Handover)
    (f : Execution.Fired T ex i l.rule σ) (g : Execution.Fired T ex j n.rule τ) (equal : cls (σ seed) = cls (τ seed)) : i = j := by
  let outputs : IndexedBudget.Fields := [("St_2_UE",3)]
  let states : IndexedBudget.Fields := [("St_1_UE",3)]
  have out (m : Handover) {i σ} (f : Execution.Fired T ex i m.rule σ) :
      (m.rule.conclusions[0]'(by cases m <;> decide)).inst E σ ∈ (ex.seq[i]'f.within).1.conclusions := by
    rw [f.same]; apply List.mem_map_of_mem; exact List.getElem_mem ..
  have field (m : Handover) (σ : GSubst FV PV) : IndexedBudget.field outputs
      ((m.rule.conclusions[0]'(by cases m <;> decide)).inst E σ) = some (cls (σ seed)) := by cases m <;> rfl
  exact IndexedBudget.uniqueOutput valid states outputs (by decide +kernel) clean (cls (σ seed)) f.within g.within
    (out l f) (out n g) (field l σ) ((field n τ).trans (congrArg some equal.symm))

end «5G_xn_handover».KeySecurity
