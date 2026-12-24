import External.ccs25_spdm_mode_switch_attack.spdm121_mode_switch_attack.ModeSwitch
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `composition_spdm.Attack_Responder_Requester_Mode_Switch` of `corpus-large/ccs25-spdm-mode-switch-attack/spdm121_mode_switch_attack.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.ccs25_spdm_mode_switch_attack.spdm121_mode_switch_attack.Attack_Responder_Requester_Mode_Switch.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.composition_spdm.deep _root_.composition_spdm.Attack_Responder_Requester_Mode_Switch.deep :=
  composition_spdm.Replay.At42.Attack_Responder_Requester_Mode_Switch.proof
#semantics_holds_axioms TamarinProofs.Large.ccs25_spdm_mode_switch_attack.spdm121_mode_switch_attack.Attack_Responder_Requester_Mode_Switch.holds via composition_spdm.Replay.At42.Attack_Responder_Requester_Mode_Switch.proof
