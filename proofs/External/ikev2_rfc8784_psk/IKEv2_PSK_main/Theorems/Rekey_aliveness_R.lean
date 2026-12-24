import External.ikev2_rfc8784_psk.IKEv2_PSK_main.Rekey_aliveness_R
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `IKEv2PSK_main.Rekey_aliveness_R` of `corpus-large/ikev2-rfc8784-psk/IKEv2-PSK_main.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.ikev2_rfc8784_psk.IKEv2_PSK_main.Rekey_aliveness_R.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.IKEv2PSK_main.deep _root_.IKEv2PSK_main.Rekey_aliveness_R.deep :=
  IKEv2PSK_main.Rekey_aliveness_R.refutation
#semantics_holds_axioms TamarinProofs.Large.ikev2_rfc8784_psk.IKEv2_PSK_main.Rekey_aliveness_R.fails via IKEv2PSK_main.Rekey_aliveness_R.refutation
