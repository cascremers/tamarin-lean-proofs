import External.ikev2_rfc8784_psk.IKEv2_PSK_main.RekeyChild_aliveness_I_v2
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `IKEv2PSK_main.RekeyChild_aliveness_I_v2` of `corpus-large/ikev2-rfc8784-psk/IKEv2-PSK_main.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.ikev2_rfc8784_psk.IKEv2_PSK_main.RekeyChild_aliveness_I_v2.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.IKEv2PSK_main.deep _root_.IKEv2PSK_main.RekeyChild_aliveness_I_v2.deep :=
  IKEv2PSK_main.RekeyChild_aliveness_I_v2.refutation
#semantics_holds_axioms TamarinProofs.Large.ikev2_rfc8784_psk.IKEv2_PSK_main.RekeyChild_aliveness_I_v2.fails via IKEv2PSK_main.RekeyChild_aliveness_I_v2.refutation
