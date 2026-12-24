import Distribution.examples.related_work.AIF_Moedersheim_CCS10.Keyserver.Proofs
import Distribution.examples.related_work.AIF_Moedersheim_CCS10.Keyserver.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Keyserver.Knows_Honest_Key_imp_Revoked` of `examples/related_work/AIF_Moedersheim_CCS10/Keyserver.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.related_work.AIF_Moedersheim_CCS10.Keyserver.Knows_Honest_Key_imp_Revoked.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Keyserver.deep _root_.Keyserver.Knows_Honest_Key_imp_Revoked.deep :=
  Keyserver.Knows_Honest_Key_imp_Revoked.semantics_iff.2 Keyserver.Knows_Honest_Key_imp_Revoked_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.related_work.AIF_Moedersheim_CCS10.Keyserver.Knows_Honest_Key_imp_Revoked.holds via Keyserver.Knows_Honest_Key_imp_Revoked_proof
