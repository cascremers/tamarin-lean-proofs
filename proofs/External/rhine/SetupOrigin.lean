import External.rhine.rhine_model.SignatureChecks
import TamarinDyLean.ProtocolProofs.TaggedMessage

namespace RHINE_Protocol_NSDI23_Revision.SetupOrigin
open Tamarin.Semantics GroundExecution SignatureChecks

private theorem parts {a b c d : Message}
    (eq : cls (.app "pair" [a,b]) = cls (.app "pair" [c,d])) :
    cls a = cls c ∧ cls b = cls d := pairClassParts (by decide +kernel) (by decide +kernel) eq

private def field (f : GFact FV PV E) (i : Nat) := f.args[i]?

/-- A delegated child previously requested a certificate for the exact same
epoch, zone, parent, child, key, CA, and pair of loggers. -/
theorem requested {tr : Trace FV PV E} (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    {t xs} (delegated : tr.actionOccursAt (row "ChildZoneDelegated" xs) t) :
    ∃ u, tr.actionOccursAt (row "ChildRCertRequested" xs) u ∧ u < t := by
  obtain ⟨ep,member,σ,accept,event⟩ := T.firing_of_action valid delegated
  change ep ∈ [(R[21],R[21].actions[6])] at member
  obtain rfl := List.mem_singleton.mp member
  obtain ⟨src,mem,τ,u,lt,request,state⟩ := accept.origin R[21].premises[0] (List.getElem_mem ..)
  change src ∈ [(R[12],R[12].conclusions[0])] at mem
  obtain rfl := List.mem_singleton.mp mem
  have child := Option.some.inj (congrArg (fun f => field f 0) state)
  have key := Option.some.inj (congrArg (fun f => field f 1) state)
  have signed := Option.some.inj (congrArg (fun f => field f 2) state)
  obtain ⟨epoch,afterEpoch⟩ := parts (parts (parts signed).1).2
  obtain ⟨zone,afterZone⟩ := parts afterEpoch
  obtain ⟨parent,afterParent⟩ := parts (parts (parts afterZone).2).2
  obtain ⟨ca,loggers⟩ := parts afterParent
  obtain ⟨l1,l2⟩ := parts loggers
  refine ⟨u,?_,lt⟩
  have args := congrArg (fun f : GFact FV PV E => f.args) event
  change _ = xs at args
  rw [← args]
  change tr.actionOccursAt (row "ChildRCertRequested" [cls (σ ⟨"epoch",.msg⟩),cls (σ ⟨"zone",.msg⟩),
    cls (σ ⟨"P",.pub⟩),cls (σ ⟨"C",.pub⟩),cls (σ ⟨"zskC",.fresh⟩),cls (σ ⟨"CA",.pub⟩),
    cls (σ ⟨"L1",.pub⟩),cls (σ ⟨"L2",.pub⟩)]) u
  change cls (τ ⟨"epoch",.msg⟩) = cls (σ ⟨"epoch",.msg⟩) at epoch
  change cls (τ ⟨"zone",.msg⟩) = cls (σ ⟨"zone",.msg⟩) at zone
  change cls (τ ⟨"P",.pub⟩) = cls (σ ⟨"P",.pub⟩) at parent
  change cls (τ ⟨"C",.pub⟩) = cls (σ ⟨"C",.pub⟩) at child
  change cls (τ ⟨"zskC",.fresh⟩) = cls (σ ⟨"zskC",.fresh⟩) at key
  change cls (τ ⟨"CA",.pub⟩) = cls (σ ⟨"CA",.pub⟩) at ca
  change cls (τ ⟨"L1",.pub⟩) = cls (σ ⟨"L1",.pub⟩) at l1
  change cls (τ ⟨"L2",.pub⟩) = cls (σ ⟨"L2",.pub⟩) at l2
  rw [← epoch,← zone,← parent,← child,← key,← ca,← l1,← l2]
  exact request.action R[12].actions[0] (List.getElem_mem ..)

/-- At T0 the setup monitor's digest comes from the first aggregation rule.
Later epochs and updates use distinct monitor records. -/
theorem firstAggregation {tr : Trace FV PV E} {t σ} (accept : FiringAt T tr t R[21] σ)
    (epoch : cls (σ ⟨"epoch",.msg⟩) = cls (.app "epoch" [.pub "T0".toUTF8])) :
    ∃ u τ, u < t ∧ FiringAt T tr u R[34] τ ∧
      cls (τ ⟨"htbs",.msg⟩) = cls (σ ⟨"logged_htbs",.msg⟩) := by
  obtain ⟨ep,mem,τ,u,lt,source,eq⟩ := accept.origin R[21].premises[5] (List.getElem_mem ..)
  change ep ∈ [(R[34],R[34].conclusions[2]),(R[35],R[35].conclusions[1]),(R[36],R[36].conclusions[1])] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact ⟨u,τ,lt,source,Option.some.inj (congrArg (fun f => field f 2) eq)⟩
  all_goals
    have e : cls (.app "epoch" [.pub "T1".toUTF8]) = cls (σ ⟨"epoch",.msg⟩) :=
      Option.some.inj (congrArg (fun f => field f 0) eq)
    exact (distinctMessages _ _ (by decide +kernel) (e.trans epoch)).elim

end RHINE_Protocol_NSDI23_Revision.SetupOrigin
