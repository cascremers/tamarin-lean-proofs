import External.oauth_wim.OAuth_proof.Theory
import TamarinDyLean.ProtocolProofs.FreshAction
import TamarinDyLean.Replay.Kernel

namespace OAuth
open Tamarin.Semantics

theorem aux_redirnonce_unique.proof : aux_redirnonce_unique := by
  intro tr admissible θ _ browser _ nonce _ body _ otherbody _ dom _ otherdom _ scheme _ otherscheme _ msgnonce _ othermsgnonce _ time_i time_j h
  obtain ⟨event0, event1⟩ := h
  exact Theory.fresh_action_time admissible.1 (by decide +kernel)
    1 1 (by simp only [Fact.inst]; decide +kernel) (by simp only [Fact.inst]; decide +kernel) rfl rfl event1 event0

#tamarin_check_axioms aux_redirnonce_unique.proof
end OAuth
