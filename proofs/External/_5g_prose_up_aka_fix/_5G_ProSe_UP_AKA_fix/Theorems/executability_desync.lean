import External._5g_prose_up_aka_fix._5G_ProSe_UP_AKA_fix.executability_desync
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `UP_5G_Prose_authentication_protocol.executability_desync` of `corpus-large/5g-prose-up-aka-fix/5G_ProSe_UP_AKA_fix.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large._5g_prose_up_aka_fix._5G_ProSe_UP_AKA_fix.executability_desync.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.UP_5G_Prose_authentication_protocol.deep _root_.UP_5G_Prose_authentication_protocol.executability_desync.deep :=
  UP_5G_Prose_authentication_protocol.executability_desync.proof
#semantics_holds_axioms TamarinProofs.Large._5g_prose_up_aka_fix._5G_ProSe_UP_AKA_fix.executability_desync.holds via UP_5G_Prose_authentication_protocol.executability_desync.proof
