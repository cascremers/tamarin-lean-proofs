import External.rhine.rhine_model.SignatureChecks
import TamarinDyLean.ProtocolProofs.TaggedMessage

namespace RHINE_Protocol_NSDI23_Revision.UpdateOrigin
open Tamarin.Semantics GroundExecution SignatureChecks

private theorem parts {a b c d : Message}
    (eq : cls (.app "pair" [a,b]) = cls (.app "pair" [c,d])) :
    cls a = cls c ∧ cls b = cls d := pairClassParts (by decide +kernel) (by decide +kernel) eq

private def field (f : GFact FV PV E) (i : Nat) := f.args[i]?

/-- The child retains its signed update request in linear state until acceptance.
The accepted child, both keys, CA and loggers therefore match the earlier request. -/
theorem requested {tr : Trace FV PV E} (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    {t xs} (updated : tr.actionOccursAt (row "ChildZoneUpdated" xs) t) :
    ∃ u, tr.actionOccursAt (row "UpdateRequested" xs) u ∧ u < t := by
  obtain ⟨ep,member,σ,accept,event⟩ := T.firing_of_action valid updated
  change ep ∈ [(R[32],R[32].actions[6])] at member
  obtain rfl := List.mem_singleton.mp member
  obtain ⟨src,mem,τ,u,lt,request,state⟩ := accept.origin R[32].premises[0] (List.getElem_mem ..)
  change src ∈ [(R[25],R[25].conclusions[0])] at mem
  obtain rfl := List.mem_singleton.mp mem
  have child := Option.some.inj (congrArg (fun f => field f 0) state)
  have old := Option.some.inj (congrArg (fun f => field f 1) state)
  have freshKey := Option.some.inj (congrArg (fun f => field f 2) state)
  have signed := Option.some.inj (congrArg (fun f => field f 3) state)
  have tail := (parts (parts (parts (parts (parts signed).1).2).2).2).2
  obtain ⟨ca,loggers⟩ := parts tail
  obtain ⟨l1,l2⟩ := parts loggers
  refine ⟨u,?_,lt⟩
  have prior := request.action R[25].actions[6] (List.getElem_mem ..)
  have args := congrArg (fun f : GFact FV PV E => f.args) event
  change _ = xs at args
  rw [← args]
  change tr.actionOccursAt (row "UpdateRequested" [_,_,cls (σ ⟨"C",.pub⟩),cls (σ ⟨"zskC",.fresh⟩),
    cls (σ ⟨"zskC_New",.fresh⟩),cls (σ ⟨"CA",.pub⟩),cls (σ ⟨"L1",.pub⟩),cls (σ ⟨"L2",.pub⟩)]) u
  change cls (τ ⟨"C",.pub⟩) = cls (σ ⟨"C",.pub⟩) at child
  change cls (τ ⟨"zskC_Old",.fresh⟩) = cls (σ ⟨"zskC",.fresh⟩) at old
  change cls (τ ⟨"zskC_New",.fresh⟩) = cls (σ ⟨"zskC_New",.fresh⟩) at freshKey
  change cls (τ ⟨"CA",.pub⟩) = cls (σ ⟨"CA",.pub⟩) at ca
  change cls (τ ⟨"L1",.pub⟩) = cls (σ ⟨"L1",.pub⟩) at l1
  change cls (τ ⟨"L2",.pub⟩) = cls (σ ⟨"L2",.pub⟩) at l2
  rw [← child,← old,← freshKey,← ca,← l1,← l2]
  exact prior

/-- An accepted update consumes the monitor record emitted when the update was logged. -/
theorem logged {tr : Trace FV PV E} {t σ} (accept : FiringAt T tr t R[32] σ) :
    ∃ u, tr.actionOccursAt (row "UpdateLogged"
      [cls (.app "epoch" [.pub "T1".toUTF8]),cls (.app "zone" [.pub "ChildX".toUTF8])]) u ∧ u < t := by
  obtain ⟨ep,mem,τ,u,lt,source,eq⟩ := accept.origin R[32].premises[5] (List.getElem_mem ..)
  change ep ∈ [(R[34],R[34].conclusions[2]),(R[35],R[35].conclusions[1]),(R[36],R[36].conclusions[1])] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact (distinctMessages (.pub "Setup".toUTF8) (.pub "Update".toUTF8) (by decide)
      (Option.some.inj (congrArg (fun f => field f 1) eq))).elim
  · exact (distinctMessages (.pub "Setup".toUTF8) (.pub "Update".toUTF8) (by decide)
      (Option.some.inj (congrArg (fun f => field f 1) eq))).elim
  · exact ⟨u,source.action R[36].actions[10] (List.getElem_mem ..),lt⟩

end RHINE_Protocol_NSDI23_Revision.UpdateOrigin
