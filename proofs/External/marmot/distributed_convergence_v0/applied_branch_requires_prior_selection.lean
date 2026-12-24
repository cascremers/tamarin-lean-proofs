import External.marmot.distributed_convergence_v0.Theory
import TamarinDyLean.ProtocolProofs.ActionArguments
import TamarinDyLean.Replay.Kernel

namespace distributed_convergence_v0
open Tamarin.Semantics CausalPredecessor

theorem applied_branch_requires_prior_selection.proof : applied_branch_requires_prior_selection := by
  intro tr admissible θ _ run _ client _ branch _ time_i event
  let cls (m : Msg FV PV) := m.cls distributed_convergence_v0.deep.sig.equations
  obtain ⟨prior, xs, built, ⟨occurred, same⟩, earlier⟩ :=
    priorArguments distributed_convergence_v0.deep ⟨"Selected", false, some [0, 1, 2]⟩ ⟨"AppliedCanonicalBranch", false, some [0, 1, 2]⟩
      [⟨"Done", false, some [0, 1, 2]⟩] 4
      (by decide +kernel) (by decide +kernel)
      (by intro enabled; first | contradiction | intro n; exact ⟨rfl, rfl⟩)
      admissible.1 event (k := [cls run, cls client, cls branch]) rfl
  change some [cls (xs 0), cls (xs 1), cls (xs 2)] = some [cls run, cls client, cls branch] at same
  simp only [Option.some.injEq, List.cons.injEq, and_true] at same
  obtain ⟨h0, h1, h2⟩ := same
  change tr.actionOccursAt ⟨"Selected", false, [cls (xs 0), cls (xs 1), cls (xs 2), cls (xs 3)]⟩ prior at occurred
  rw [h0, h1, h2] at occurred
  exact ⟨xs 3, built 3, prior, occurred, earlier⟩

#tamarin_check_axioms applied_branch_requires_prior_selection.proof
end distributed_convergence_v0
