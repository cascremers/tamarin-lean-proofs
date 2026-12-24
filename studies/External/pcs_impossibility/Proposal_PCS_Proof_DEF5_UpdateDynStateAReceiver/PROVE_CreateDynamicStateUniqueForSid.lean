import External.pcs_impossibility.Proposal_PCS_Proof_DEF5_UpdateDynStateAReceiver.Theory
import TamarinDyLean.ProtocolProofs.FreshAction
import TamarinDyLean.Replay.Kernel

namespace Proposal
open Tamarin.Semantics

theorem PROVE_CreateDynamicStateUniqueForSid.proof : PROVE_CreateDynamicStateUniqueForSid := by
  intro tr admissible θ _ sid _ uidA1 _ uidA2 _ idA1 _ idA2 _ uidB1 _ uidB2 _ idB1 _ idB2 _ rk1 _ rk2 _ time_i time_j h
  obtain ⟨event0, event1⟩ := h
  exact Theory.fresh_action_time admissible.1 (by decide +kernel)
    0 0 (by simp only [Fact.inst]; decide +kernel) (by simp only [Fact.inst]; decide +kernel) rfl rfl event0 event1

#tamarin_check_axioms PROVE_CreateDynamicStateUniqueForSid.proof
end Proposal
