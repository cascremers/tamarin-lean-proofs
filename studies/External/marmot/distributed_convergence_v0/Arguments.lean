import External.marmot.distributed_convergence_v0.Theory
import TamarinDyLean.ProtocolProofs.PairingModel
import TamarinDyLean.ProtocolProofs.PremiseArguments
import TamarinDyLean.Replay.Kernel

namespace distributed_convergence_v0
open Tamarin.Semantics

private theorem pairing_respects : (EquationModel.pairing FV PV).Respects deep.sig.equations := by
  intro e he θ
  change e ∈ [deep.sig.equations[0], deep.sig.equations[1]] at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;> rfl

theorem different_tags (s t : String) (different : s.toUTF8 ≠ t.toUTF8) :
    Msg.cls deep.sig.equations (.pub s.toUTF8 : Msg FV PV) ≠ Msg.cls deep.sig.equations (.pub t.toUTF8) := by
  intro eq
  have obs := congrArg ((EquationModel.pairing FV PV).onClass pairing_respects) eq
  exact different (Term.pub.inj obs)

end distributed_convergence_v0
