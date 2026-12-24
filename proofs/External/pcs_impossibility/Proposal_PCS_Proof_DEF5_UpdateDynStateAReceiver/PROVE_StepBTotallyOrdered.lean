import External.pcs_impossibility.Proposal_PCS_Proof_DEF5_UpdateDynStateAReceiver.Theory
import TamarinDyLean.ProtocolProofs.ActionArguments
import TamarinDyLean.ProtocolProofs.FreshDetermines
import TamarinDyLean.Replay.Kernel

namespace Proposal
open Tamarin.Semantics CausalPredecessor

theorem PROVE_StepBTotallyOrdered.proof : PROVE_StepBTotallyOrdered := by
  intro tr adm θ _ sid _ uidA1 _ uidA2 _ idA1 _ idA2 _ uidB1 _ uidB2 _ idB1 _ idB2 _ rk1 _ rk2 _ i j ⟨⟨a, b⟩, different⟩
  have times : i ≠ j := by
    rintro rfl
    have same := Theory.sameTimeAction adm.1 "StepB" (by decide +kernel) rfl rfl a b
    exact different (Msg.cls_eq_iff.mp (congrArg (fun f => f.args[5]?) same |> Option.some.inj))
  rcases (Rat.le_total (a := i) (b := j)) with h | h
  · exact Or.inl (Rat.lt_of_le_of_ne h times)
  · exact Or.inr (Rat.lt_of_le_of_ne h (Ne.symm times))

#tamarin_check_axioms PROVE_StepBTotallyOrdered.proof
end Proposal
