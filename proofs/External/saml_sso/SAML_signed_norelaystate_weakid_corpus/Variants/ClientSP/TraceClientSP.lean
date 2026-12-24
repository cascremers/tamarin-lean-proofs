import External.saml_sso.Shared.Theory
import TamarinDyLean.ProtocolProofs.GroundBindings
import TamarinDyLean.ProtocolProofs.GroundFreshness
import TamarinDyLean.ProtocolProofs.GroundRows
import TamarinDyLean.ProtocolProofs.PairingModel
import TamarinDyLean.Replay.Kernel

/-! Ground-trace support for the SAML helper and Client–SP runs (`INCLUDE_HELPERS`). -/

namespace SAML_signed_norelaystate_weakid_ClientSP
open Tamarin.Semantics GroundExecution

private theorem respects : (EquationModel.pairing FV PV).Respects deep.sig.equations := by
  intro e he θ
  change e ∈ [deep.sig.equations[0], deep.sig.equations[1], deep.sig.equations[2], deep.sig.equations[3], deep.sig.equations[4]] at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem freshInj {i j : Nat} (h : Msg.cls deep.sig.equations (.fresh i : Message) =
    Msg.cls deep.sig.equations (.fresh j : Message)) : i = j :=
  Term.fresh.inj (congrArg ((EquationModel.pairing FV PV).onClass respects) h)

theorem distinctMessages (a b : Message)
    (different : (EquationModel.pairing FV PV).eval a ≠ (EquationModel.pairing FV PV).eval b) :
    Msg.cls deep.sig.equations a ≠ Msg.cls deep.sig.equations b :=
  fun h => different (congrArg ((EquationModel.pairing FV PV).onClass respects) h)

theorem scenarioTraceWith (rep : Representatives deep.sig.equations) (steps : List (Application deep))
    (run : GroundExecution.executableWith rep [] steps = true) (distinct : freshCheck steps) :
    IsTrace deep.sig deep.protocolAndDeductionRules (actionsTrace steps) :=
  isTraceWith_distinctFresh run distinct freshInj

theorem scenarioTrace (steps : List (Application deep))
    (run : GroundExecution.executable [] steps = true) (distinct : freshCheck steps) :
    IsTrace deep.sig deep.protocolAndDeductionRules (actionsTrace steps) :=
  isTrace_distinctFresh run distinct freshInj

end SAML_signed_norelaystate_weakid_ClientSP
