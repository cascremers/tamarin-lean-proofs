import External._5g_prose_cp_aka_fix2._5G_ProSe_CP_AKA_fix2.sqn_HN_invariance
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `CP_5G_Prose_authentication_protocol.sqn_HN_invariance` of `corpus-large/5g-prose-cp-aka-fix2/5G_ProSe_CP_AKA_fix2.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large._5g_prose_cp_aka_fix2._5G_ProSe_CP_AKA_fix2.sqn_HN_invariance.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.CP_5G_Prose_authentication_protocol.deep _root_.CP_5G_Prose_authentication_protocol.sqn_HN_invariance.deep :=
  CP_5G_Prose_authentication_protocol.sqn_HN_invariance.proof
#semantics_holds_axioms TamarinProofs.Large._5g_prose_cp_aka_fix2._5G_ProSe_CP_AKA_fix2.sqn_HN_invariance.holds via CP_5G_Prose_authentication_protocol.sqn_HN_invariance.proof
