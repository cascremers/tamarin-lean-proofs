import External.marmot.distributed_convergence_v0.Theory
import TamarinDyLean.ProtocolProofs.TermProjection
import TamarinDyLean.Replay.Kernel

namespace distributed_convergence_v0
open Tamarin.Semantics CausalPredecessor

theorem accepted_app_output_requires_applied_branch.proof : accepted_app_output_requires_applied_branch := by
  intro tr admissible θ _ run _ client _ app _ branch _ time_i event0
  let cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) distributed_convergence_v0.deep.sig.equations
  obtain ⟨prior0, xs0, built0, ⟨occurred0, same0⟩, earlier0⟩ :=
    priorTermArguments distributed_convergence_v0.deep ⟨"AppliedCanonicalBranch", false, [.arg 0, .arg 1, .arg 2]⟩ ⟨"AcceptedAppOutput", false, [.arg 0, .arg 1, .arg 3]⟩
      [⟨"AppliedCanonicalBranchState", true, [.arg 0, .arg 1, .arg 2]⟩] 3
      (by decide +kernel) (by decide +kernel)
      (by intro enabled; first | contradiction | intro n; exact ⟨rfl, rfl⟩)
      admissible.1 event0 (k := [cls run, cls client, cls branch]) (by first | rfl | simp only [cls, Msg.cls_app, List.map_cons, List.map_nil]; rfl)
  change some [cls (xs0 0), cls (xs0 1), cls (xs0 2)] = some [cls run, cls client, cls branch] at same0
  simp only [Option.some.injEq, List.cons.injEq, and_true] at same0
  obtain ⟨h0_0, h0_1, h0_2⟩ := same0
  change tr.actionOccursAt ⟨"AppliedCanonicalBranch", false, [cls (xs0 0), cls (xs0 1), cls (xs0 2)]⟩ prior0 at occurred0
  rw [h0_0, h0_1, h0_2] at occurred0
  obtain ⟨prior1, xs1, built1, ⟨occurred1, same1⟩, earlier1⟩ :=
    priorTermArguments distributed_convergence_v0.deep ⟨"AppDecryptsOnBranch", false, [.arg 0, .arg 1, .arg 2]⟩ ⟨"AcceptedAppOutput", false, [.arg 0, .arg 2, .arg 3]⟩
      [⟨"AppDecryptsOnBranchState", true, [.arg 0, .arg 1, .arg 2]⟩] 3
      (by decide +kernel) (by decide +kernel)
      (by intro enabled; first | contradiction | intro n; exact ⟨rfl, rfl⟩)
      admissible.1 event0 (k := [cls run, cls app, cls branch]) (by first | rfl | simp only [cls, Msg.cls_app, List.map_cons, List.map_nil]; rfl)
  change some [cls (xs1 0), cls (xs1 1), cls (xs1 2)] = some [cls run, cls app, cls branch] at same1
  simp only [Option.some.injEq, List.cons.injEq, and_true] at same1
  obtain ⟨h1_0, h1_1, h1_2⟩ := same1
  change tr.actionOccursAt ⟨"AppDecryptsOnBranch", false, [cls (xs1 0), cls (xs1 1), cls (xs1 2)]⟩ prior1 at occurred1
  rw [h1_0, h1_1, h1_2] at occurred1
  exact ⟨prior0, prior1, occurred0, occurred1, earlier0⟩

#tamarin_check_axioms accepted_app_output_requires_applied_branch.proof
end distributed_convergence_v0
