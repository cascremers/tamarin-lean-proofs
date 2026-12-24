import External.pcs_impossibility.Proposal_PCS_Proof_DEF5_UpdateDynStateAReceiver.Theory
import TamarinDyLean.ProtocolProofs.GroundBindings
import TamarinDyLean.ProtocolProofs.GroundFreshness
import TamarinDyLean.ProtocolProofs.GroundRows
import TamarinDyLean.ProtocolProofs.PairingModel
import TamarinDyLean.Replay.Kernel

namespace Proposal
open Tamarin.Semantics GroundExecution

theorem pairing_respects : (EquationModel.pairing FV PV).Respects deep.sig.equations := by
  intro e he θ
  change e ∈ [deep.sig.equations[0], deep.sig.equations[1], deep.sig.equations[2], deep.sig.equations[3]] at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> rfl

private theorem freshInj {i j : Nat} (h : Msg.cls deep.sig.equations (.fresh i : Message) =
    Msg.cls deep.sig.equations (.fresh j : Message)) : i = j :=
  Term.fresh.inj (congrArg ((EquationModel.pairing FV PV).onClass pairing_respects) h)

theorem distinctMessages (a b : Message)
    (different : (EquationModel.pairing FV PV).eval a ≠ (EquationModel.pairing FV PV).eval b) :
    Msg.cls deep.sig.equations a ≠ Msg.cls deep.sig.equations b :=
  fun h => different (congrArg ((EquationModel.pairing FV PV).onClass pairing_respects) h)

theorem literal_injective (a b : String) (same :
    Msg.cls deep.sig.equations (.pub a.toUTF8 : Message) = Msg.cls deep.sig.equations (.pub b.toUTF8 : Message)) :
    a = b :=
  String.toByteArray_inj.mp (Term.pub.inj (congrArg ((EquationModel.pairing FV PV).onClass pairing_respects) same))

theorem scenarioTrace (steps : List (Application deep))
    (run : GroundExecution.executable [] steps = true) (distinct : freshCheck steps) :
    IsTrace deep.sig deep.protocolAndDeductionRules (actionsTrace steps) :=
  isTrace_distinctFresh run distinct freshInj

end Proposal
