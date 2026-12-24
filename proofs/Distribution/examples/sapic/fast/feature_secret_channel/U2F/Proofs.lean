import Distribution.examples.sapic.fast.feature_secret_channel.U2F.Theory
import TamarinDyLean.ProtocolProofs.ActionArguments

namespace U2F
open Tamarin.Semantics CausalPredecessor

/-- Without a user initiation, no role can put the first message on a private
    channel. Each listed process state inherits that dependency from a premise. -/
private def afterInitiation : List Projection :=
  ["Let_111111111111111",
    "Let_111111111111111111",
    "Let_111111111111211",
    "Let_11111111111121111",
    "Let_1111111111112111111",
    "Let_11111111111211",
    "Let_1111111111121111",
    "Let_1111111111211111111",
    "Message",
    "State_111111111111111",
    "State_1111111111111111",
    "State_111111111111111111",
    "State_1111111111111111111",
    "State_11111111111111111111",
    "State_111111111111111111111",
    "State_111111111111211",
    "State_11111111111121111",
    "State_1111111111112111111",
    "State_11111111111211",
    "State_1111111111121111",
    "State_111111111121111",
    "State_1111111111211111",
    "State_11111111112111111",
    "State_1111111111211111111"].map fun name => ⟨name, false, some []⟩

set_option maxHeartbeats 1500000 in
theorem auth_proof : auth := by
  intro tr adm θ _ i cnt _ accepted
  obtain ⟨j, xs, built, ⟨seen, _⟩, _⟩ := priorArguments deep
    ⟨"UserInit", false, some []⟩ ⟨"ServerAccept", false, some []⟩ afterInitiation 1
    (by decide +kernel) (by decide +kernel)
    (by intro enabled; first | contradiction | intro n; exact ⟨rfl, rfl⟩)
    adm.1 accepted (k := []) rfl
  exact ⟨j, xs 0, built 0, seen⟩

end U2F
