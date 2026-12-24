import External._5g_prose_cp_aka_fix2._5G_ProSe_CP_AKA_fix2.executability_desync
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `CP_5G_Prose_authentication_protocol.executability_desync` of `corpus-large/5g-prose-cp-aka-fix2/5G_ProSe_CP_AKA_fix2.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large._5g_prose_cp_aka_fix2._5G_ProSe_CP_AKA_fix2.executability_desync.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.CP_5G_Prose_authentication_protocol.deep _root_.CP_5G_Prose_authentication_protocol.executability_desync.deep :=
  CP_5G_Prose_authentication_protocol.executability_desync.proof
#semantics_holds_axioms TamarinProofs.Large._5g_prose_cp_aka_fix2._5G_ProSe_CP_AKA_fix2.executability_desync.holds via CP_5G_Prose_authentication_protocol.executability_desync.proof
