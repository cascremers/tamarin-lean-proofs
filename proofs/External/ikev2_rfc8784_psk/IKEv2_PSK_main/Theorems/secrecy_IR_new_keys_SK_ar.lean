import External.ikev2_rfc8784_psk.IKEv2_PSK_main.secrecy_IR_new_keys_SK_ar
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `IKEv2PSK_main.secrecy_IR_new_keys_SK_ar` of `corpus-large/ikev2-rfc8784-psk/IKEv2-PSK_main.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.ikev2_rfc8784_psk.IKEv2_PSK_main.secrecy_IR_new_keys_SK_ar.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.IKEv2PSK_main.deep _root_.IKEv2PSK_main.secrecy_IR_new_keys_SK_ar.deep :=
  IKEv2PSK_main.secrecy_IR_new_keys_SK_ar.proof
#semantics_holds_axioms TamarinProofs.Large.ikev2_rfc8784_psk.IKEv2_PSK_main.secrecy_IR_new_keys_SK_ar.holds via IKEv2PSK_main.secrecy_IR_new_keys_SK_ar.proof
