import External.double_ratchet_clone_detection.double_ratchet.Theory
import TamarinDyLean.ProtocolProofs.ActionArguments
import TamarinDyLean.Replay.Kernel

namespace double_ratchet
open Tamarin.Semantics CausalPredecessor

theorem step_must_be_preceded_by_associate.proof : step_must_be_preceded_by_associate := by
  intro tr admissible θ _ senderThread _ sender _ receiver _ time_i event
  let cls (m : Msg FV PV) := m.cls double_ratchet.deep.sig.equations
  obtain ⟨prior, xs, built, ⟨occurred, same⟩, earlier⟩ :=
    priorArguments double_ratchet.deep ⟨"AssociateUsers", false, some [0, 1]⟩ ⟨"Step", false, some [1, 2]⟩
      [⟨"StartUser", false, some [0, 1]⟩,
      ⟨"UserData", false, some [1, 2]⟩,
      ⟨"UserState", false, some [1, 2]⟩] 2
      (by decide +kernel) (by decide +kernel)
      (by intro enabled; first | contradiction | intro n; exact ⟨rfl, rfl⟩)
      admissible.1 event (k := [cls sender, cls receiver]) rfl
  change some [cls (xs 0), cls (xs 1)] = some [cls sender, cls receiver] at same
  simp only [Option.some.injEq, List.cons.injEq, and_true] at same
  obtain ⟨h0, h1⟩ := same
  change tr.actionOccursAt ⟨"AssociateUsers", false, [cls (xs 0), cls (xs 1)]⟩ prior at occurred
  rw [h0, h1] at occurred
  exact ⟨prior, earlier, occurred⟩

#tamarin_check_axioms step_must_be_preceded_by_associate.proof
end double_ratchet
