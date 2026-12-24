import External.tls13_draft10.proof_partial_mutual_secrets.Theory
import TamarinDyLean.ProtocolProofs.ActionArguments
import TamarinDyLean.Replay.Kernel

namespace TLS_13_secrets
open Tamarin.Semantics CausalPredecessor

theorem server_config_origin.proof : server_config_origin := by
  intro tr admissible θ _ actor _ y _ config_hash _ time_i event
  let cls (m : Msg FV PV) := m.cls TLS_13_secrets.deep.sig.equations
  obtain ⟨prior, xs, built, ⟨occurred, same⟩, earlier⟩ :=
    priorArguments TLS_13_secrets.deep ⟨"UseServerDH", false, some [0, 1]⟩ ⟨"UseServerConfig", false, some [0, 1]⟩
      [⟨"ServerConfig", false, some [0, 1]⟩,
      ⟨"ServerDH", false, some [0, 1]⟩] 2
      (by decide +kernel) (by decide +kernel)
      (by intro enabled; first | contradiction | intro n; exact ⟨rfl, rfl⟩)
      admissible.1 event (k := [cls actor, cls y]) rfl
  change some [cls (xs 0), cls (xs 1)] = some [cls actor, cls y] at same
  simp only [Option.some.injEq, List.cons.injEq, and_true] at same
  obtain ⟨h0, h1⟩ := same
  change tr.actionOccursAt ⟨"UseServerDH", false, [cls (xs 0), cls (xs 1)]⟩ prior at occurred
  rw [h0, h1] at occurred
  exact ⟨prior, occurred, earlier⟩

#tamarin_check_axioms server_config_origin.proof
end TLS_13_secrets
