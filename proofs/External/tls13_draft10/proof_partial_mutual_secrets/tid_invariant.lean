import External.tls13_draft10.proof_partial_mutual_secrets.Theory
import TamarinDyLean.ProtocolProofs.TermProjection
import TamarinDyLean.Replay.Kernel

namespace TLS_13_secrets
open Tamarin.Semantics CausalPredecessor

theorem tid_invariant.proof : tid_invariant := by
  intro tr admissible θ _ tid _ actor _ role _ time_i event0
  let cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) TLS_13_secrets.deep.sig.equations
  obtain ⟨prior0, xs0, built0, ⟨occurred0, same0⟩, earlier0⟩ :=
    priorTermArguments TLS_13_secrets.deep ⟨"Start", false, [.arg 0, .arg 1, .arg 2]⟩ ⟨"Instance", false, [.arg 0, .arg 1, .arg 2]⟩
      [⟨"F_St_C_1_init_KC", false, [.arg 0, .arg 1, .pub "client"]⟩,
        ⟨"F_St_C_1_init_PSK", false, [.arg 0, .arg 1, .pub "client"]⟩,
        ⟨"F_St_S_1a_init_PSK", false, [.arg 0, .arg 4, .pub "server"]⟩,
        ⟨"L_St_C_loop", false, [.arg 0, .arg 1, .pub "client"]⟩,
        ⟨"L_St_S_loop", false, [.arg 0, .arg 4, .pub "server"]⟩,
        ⟨"St_C_1_init", false, [.arg 0, .arg 1, .pub "client"]⟩,
        ⟨"St_C_2_init", false, [.arg 0, .arg 1, .pub "client"]⟩,
        ⟨"St_C_2a_init", false, [.arg 0, .arg 1, .pub "client"]⟩,
        ⟨"St_S_1_init", false, [.arg 0, .arg 4, .pub "server"]⟩,
        ⟨"St_S_1a_init", false, [.arg 0, .arg 4, .pub "server"]⟩,
        ⟨"St_S_2_init", false, [.arg 0, .arg 4, .pub "server"]⟩] 3
      (by decide +kernel) (by decide +kernel)
      (by intro enabled; first | contradiction | intro n; exact ⟨rfl, rfl⟩)
      admissible.1 event0 (k := [cls tid, cls actor, cls role]) (by first | rfl | simp only [cls, Msg.cls_app, List.map_cons, List.map_nil]; rfl)
  change some [cls (xs0 0), cls (xs0 1), cls (xs0 2)] = some [cls tid, cls actor, cls role] at same0
  simp only [Option.some.injEq, List.cons.injEq, and_true] at same0
  obtain ⟨h0_0, h0_1, h0_2⟩ := same0
  change tr.actionOccursAt ⟨"Start", false, [cls (xs0 0), cls (xs0 1), cls (xs0 2)]⟩ prior0 at occurred0
  rw [h0_0, h0_1, h0_2] at occurred0
  exact ⟨prior0, occurred0, earlier0⟩

#tamarin_check_axioms tid_invariant.proof
end TLS_13_secrets
