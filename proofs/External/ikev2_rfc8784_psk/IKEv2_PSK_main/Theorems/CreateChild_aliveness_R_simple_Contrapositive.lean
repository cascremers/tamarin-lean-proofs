import External.ikev2_rfc8784_psk.IKEv2_PSK_main.CreateChild_aliveness_R_simple_Contrapositive
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `IKEv2PSK_main.CreateChild_aliveness_R_simple_Contrapositive` of `corpus-large/ikev2-rfc8784-psk/IKEv2-PSK_main.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.ikev2_rfc8784_psk.IKEv2_PSK_main.CreateChild_aliveness_R_simple_Contrapositive.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.IKEv2PSK_main.deep _root_.IKEv2PSK_main.CreateChild_aliveness_R_simple_Contrapositive.deep :=
  IKEv2PSK_main.CreateChild_aliveness_R_simple_Contrapositive.proof
#semantics_holds_axioms TamarinProofs.Large.ikev2_rfc8784_psk.IKEv2_PSK_main.CreateChild_aliveness_R_simple_Contrapositive.holds via IKEv2PSK_main.CreateChild_aliveness_R_simple_Contrapositive.proof
