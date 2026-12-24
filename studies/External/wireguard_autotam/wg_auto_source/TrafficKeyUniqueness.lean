import External.wireguard_autotam.wg_auto_source.PeerBinding
import TamarinDyLean.ProtocolProofs.ExecutionAgreement
import TamarinDyLean.ProtocolProofs.IndexedBudget

namespace Wireguard.TrafficKeyUniqueness
open Tamarin.Semantics StaticDH PacketFields
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private theorem allocation {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i j σ τ}
    (left : Execution.Fired T ex i R[2] σ) (right : Execution.Fired T ex j R[2] τ)
    (chain : cls (R[2].conclusions[1].args[13].inst σ) = cls (R[2].conclusions[1].args[13].inst τ)) :
    cls (fvar σ "sidI") = cls (fvar τ "sidI") := by
  have share : cls (dh g (fvar σ "i_ephemeral_private")) = cls (dh g (fvar τ "i_ephemeral_private")) := by
    iterate 5 replace chain := (macParts chain).1
    exact (macParts chain).2
  obtain ⟨n,one⟩ := left.sorted ⟨"i_ephemeral_private",.fresh⟩
  obtain ⟨m,two⟩ := right.sorted ⟨"i_ephemeral_private",.fresh⟩
  change fvar σ "i_ephemeral_private" = .fresh n at one
  change fvar τ "i_ephemeral_private" = .fresh m at two
  rw [one,two] at share
  have eq : n = m := Classical.byContradiction (fun h => freshPowersDistinct _ n m h share)
  have matched : cls (fvar σ "i_ephemeral_private") = cls (fvar τ "i_ephemeral_private") := by rw [one,two,eq]
  have same := left.sameAllocation right valid clean matched
    (List.mem_map_of_mem (f := Fact.inst E σ) (List.getElem_mem (l := R[2].premises) (n := 5) (by decide)))
    (List.mem_map_of_mem (f := Fact.inst E τ) (List.getElem_mem (l := R[2].premises) (n := 5) (by decide)))
  have observed := congrArg (fun (g : GroundRuleInstance FV PV E) => g.actions[0]?.bind (fun f => f.args[4]?)) same
  exact Option.some.inj observed

abbrev event := "Action_Initiator_NoCookie_to_ComputeKeys"

theorem unique {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {a b : List Q} {t u} (left : ex.trace.actionOccursAt (row event a) t) (right : ex.trace.actionOccursAt (row event b) u)
    (same : a[6]? = b[6]? ∨ a[7]? = b[7]?) : t = u := by
  obtain ⟨ep,he,σ,i,fire,_,first⟩ := Execution.fired_of_action valid left
  change ep ∈ [(R[3],R[3].actions[7])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨ep,he,τ,j,fire',_,second⟩ := Execution.fired_of_action valid right
  change ep ∈ [(R[3],R[3].actions[7])] at he
  obtain rfl := List.mem_singleton.mp he
  have chain : cls (v σ "i_chaining_key") = cls (v τ "i_chaining_key") := by
    rcases same with hi | hr
    · have h := Option.some.inj ((col first 6).trans (hi.trans (col second 6).symm))
      iterate 10 replace h := (macParts h).1
      exact h
    · have h := Option.some.inj ((col first 7).trans (hr.trans (col second 7).symm))
      iterate 10 replace h := (macParts h).1
      exact h
  obtain ⟨ep,he,π,_,_,start,leftState⟩ := fire.origin valid R[3].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[2],R[2].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨ep,he,ρ,_,_,start',rightState⟩ := fire'.origin valid R[3].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[2],R[2].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have sid := allocation valid start start' ((Option.some.inj (col leftState 13)).trans
    (chain.trans (Option.some.inj (col rightState 13)).symm))
  have firstId : some (cls (fvar π "sidI")) = a[4]? := (col leftState 4).trans (col first 4)
  have secondId : some (cls (fvar ρ "sidI")) = b[4]? := (col rightState 4).trans (col second 4)
  exact IndexedBudget.uniqueTime (T := T) [("InitiatorNoCookie",4)] [(event,4)] (by decide +kernel) clean
    ⟨ex,valid,rfl⟩ (f := row event a) (g := row event b) (cls (fvar ρ "sidI")) (firstId.symm.trans (congrArg some sid)) secondId.symm left right

end Wireguard.TrafficKeyUniqueness
