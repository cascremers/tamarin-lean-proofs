import External.pcs_impossibility.Proposal_PCS_Proof_DEF5_UpdateDynStateAReceiver.Theory
import TamarinDyLean.ProtocolProofs.ActionArguments
import TamarinDyLean.Replay.Kernel

namespace Proposal
open Tamarin.Semantics CausalPredecessor

theorem PROVE_HonestStepBWellfounded.proof : PROVE_HonestStepBWellfounded := by
  intro tr admissible θ _ sid _ uidA _ idA _ uidB _ idB _ rk _ time_i event
  let cls (m : Msg FV PV) := m.cls Proposal.deep.sig.equations
  obtain ⟨prior, xs, built, ⟨occurred, same⟩, earlier⟩ :=
    priorArguments Proposal.deep ⟨"CreateDynamicState", false, some [0, 1, 2, 3, 4]⟩ ⟨"HonestStepB", false, some [0, 1, 2, 3, 4]⟩
      [⟨"CompromisedDynamicStateA", false, some [1, 2, 3, 4, 5]⟩,
      ⟨"DynamicStateA", false, some [0, 1, 2, 3, 4]⟩,
      ⟨"DynamicStateB", false, some [0, 1, 2, 3, 4]⟩,
      ⟨"UpdateDynamicStateB", true, some [0, 1, 2, 3, 4]⟩] 6
      (by decide +kernel) (by decide +kernel)
      (by intro enabled; first | contradiction | intro n; exact ⟨rfl, rfl⟩)
      admissible.1 event (k := [cls sid, cls uidA, cls idA, cls uidB, cls idB]) rfl
  change some [cls (xs 0), cls (xs 1), cls (xs 2), cls (xs 3), cls (xs 4)] = some [cls sid, cls uidA, cls idA, cls uidB, cls idB] at same
  simp only [Option.some.injEq, List.cons.injEq, and_true] at same
  obtain ⟨h0, h1, h2, h3, h4⟩ := same
  change tr.actionOccursAt ⟨"CreateDynamicState", false, [cls (xs 0), cls (xs 1), cls (xs 2), cls (xs 3), cls (xs 4), cls (xs 5)]⟩ prior at occurred
  rw [h0, h1, h2, h3, h4] at occurred
  exact ⟨xs 5, built 5, prior, earlier, occurred⟩

#tamarin_check_axioms PROVE_HonestStepBWellfounded.proof
end Proposal
