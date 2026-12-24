import External.marmot.distributed_convergence_v0.Theory
import TamarinDyLean.ProtocolProofs.ActionArguments
import TamarinDyLean.Replay.Kernel

namespace distributed_convergence_v0
open Tamarin.Semantics CausalPredecessor

theorem selected_branches_are_eligible.proof : selected_branches_are_eligible := by
  intro tr admissible θ _ run _ client _ branch _ reason _ time_i event
  let cls (m : Msg FV PV) := m.cls distributed_convergence_v0.deep.sig.equations
  obtain ⟨prior, xs, built, ⟨occurred, same⟩, earlier⟩ :=
    priorArguments distributed_convergence_v0.deep ⟨"Eligible", false, some [0, 1]⟩ ⟨"Selected", false, some [0, 2]⟩
      [⟨"ThreeView", false, some [0, 2]⟩,
      ⟨"ThreeView", false, some [0, 3]⟩,
      ⟨"ThreeView", false, some [0, 4]⟩,
      ⟨"EligibleState", true, some [0, 1]⟩] 2
      (by decide +kernel) (by decide +kernel)
      (by intro enabled; first | contradiction | intro n; exact ⟨rfl, rfl⟩)
      admissible.1 event (k := [cls run, cls branch]) rfl
  change some [cls (xs 0), cls (xs 1)] = some [cls run, cls branch] at same
  simp only [Option.some.injEq, List.cons.injEq, and_true] at same
  obtain ⟨h0, h1⟩ := same
  change tr.actionOccursAt ⟨"Eligible", false, [cls (xs 0), cls (xs 1)]⟩ prior at occurred
  rw [h0, h1] at occurred
  exact ⟨prior, occurred⟩

#tamarin_check_axioms selected_branches_are_eligible.proof
end distributed_convergence_v0
