import External.marmot.distributed_convergence_v0.Theory
import TamarinDyLean.ProtocolProofs.ActionArguments
import TamarinDyLean.Replay.Kernel

namespace distributed_convergence_v0
open Tamarin.Semantics CausalPredecessor

theorem selected_branches_require_loaded_policy.proof : selected_branches_require_loaded_policy := by
  intro tr admissible θ _ run _ client _ branch _ reason _ time_i event
  let cls (m : Msg FV PV) := m.cls distributed_convergence_v0.deep.sig.equations
  obtain ⟨prior, xs, built, ⟨occurred, same⟩, earlier⟩ :=
    priorArguments distributed_convergence_v0.deep ⟨"PolicyLoaded", false, some [0]⟩ ⟨"Selected", false, some [0]⟩
      [⟨"ThreeView", false, some [0]⟩,
      ⟨"EligibleState", true, some [0]⟩] 3
      (by decide +kernel) (by decide +kernel)
      (by intro enabled; first | contradiction | intro n; exact ⟨rfl, rfl⟩)
      admissible.1 event (k := [cls run]) rfl
  change some [cls (xs 0)] = some [cls run] at same
  simp only [Option.some.injEq, List.cons.injEq, and_true] at same
  change tr.actionOccursAt ⟨"PolicyLoaded", false, [cls (xs 0), cls (xs 1), cls (xs 2)]⟩ prior at occurred
  rw [same] at occurred
  exact ⟨xs 1, built 1, xs 2, built 2, prior, occurred⟩

#tamarin_check_axioms selected_branches_require_loaded_policy.proof
end distributed_convergence_v0
