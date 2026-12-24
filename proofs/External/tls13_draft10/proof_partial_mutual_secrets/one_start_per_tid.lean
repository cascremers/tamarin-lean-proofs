import External.tls13_draft10.proof_partial_mutual_secrets.Theory
import TamarinDyLean.ProtocolProofs.FreshAction
import TamarinDyLean.Replay.Kernel

namespace TLS_13_secrets
open Tamarin.Semantics

theorem one_start_per_tid.proof : one_start_per_tid := by
  intro tr admissible θ _ tid _ actor _ actor2 _ role _ role2 _ time_i time_j h
  obtain ⟨event0, event1⟩ := h
  exact Theory.fresh_action_time admissible.1 (by decide +kernel)
    0 0 (by simp only [Fact.inst]; decide +kernel) (by simp only [Fact.inst]; decide +kernel) rfl rfl event0 event1

#tamarin_check_axioms one_start_per_tid.proof
end TLS_13_secrets
