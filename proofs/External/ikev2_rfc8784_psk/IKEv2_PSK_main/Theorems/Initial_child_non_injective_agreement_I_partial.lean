import External.ikev2_rfc8784_psk.IKEv2_PSK_main.Initial_child_non_injective_agreement_I_partial
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `IKEv2PSK_main.Initial_child_non_injective_agreement_I_partial` of `corpus-large/ikev2-rfc8784-psk/IKEv2-PSK_main.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.ikev2_rfc8784_psk.IKEv2_PSK_main.Initial_child_non_injective_agreement_I_partial.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.IKEv2PSK_main.deep _root_.IKEv2PSK_main.Initial_child_non_injective_agreement_I_partial.deep :=
  IKEv2PSK_main.Initial_child_non_injective_agreement_I_partial.proof
#semantics_holds_axioms TamarinProofs.Large.ikev2_rfc8784_psk.IKEv2_PSK_main.Initial_child_non_injective_agreement_I_partial.holds via IKEv2PSK_main.Initial_child_non_injective_agreement_I_partial.proof
