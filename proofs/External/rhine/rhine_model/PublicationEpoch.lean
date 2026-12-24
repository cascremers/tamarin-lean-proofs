import External.rhine.rhine_model.SignatureChecks

namespace RHINE_Protocol_NSDI23_Revision.SignatureChecks
open Tamarin.Semantics GroundExecution

/-- All publishable epochs are introduced as an epoch constructor, including
the two possible publication epochs of a child delegated at T0. -/
theorem publicationEpoch {tr : Trace FV PV E} {t σ} (fire : FiringAt T tr t R[40] σ) :
    ∃ a, model.eval (σ ⟨"epoch",.msg⟩) = .app "epoch" [a] := by
  obtain ⟨ep,he,τ,u,_,before,eq⟩ := fire.origin R[40].premises[2] (List.getElem_mem ..)
  change ep ∈ [(R[39],R[39].conclusions[2])] at he
  obtain rfl := List.mem_singleton.mp he
  have epoch := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[5]?) eq)
  change cls (τ ⟨"epoch",.msg⟩) = cls (σ ⟨"epoch",.msg⟩) at epoch
  have ne := congrArg (model.onClass respects) epoch
  change model.eval (τ ⟨"epoch",.msg⟩) = model.eval (σ ⟨"epoch",.msg⟩) at ne
  rw [← ne]
  obtain ⟨src,mem,ρ,v,_,_,same⟩ := before.origin R[39].premises[0] (List.getElem_mem ..)
  change src ∈ [(R[4],R[4].conclusions[4]),(R[4],R[4].conclusions[5]),(R[4],R[4].conclusions[6]),
    (R[22],R[22].conclusions[0]),(R[22],R[22].conclusions[1]),(R[23],R[23].conclusions[0]),
    (R[32],R[32].conclusions[0])] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    have key := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) same)
    exact ⟨_,(congrArg (model.onClass respects) key).symm⟩

end RHINE_Protocol_NSDI23_Revision.SignatureChecks
