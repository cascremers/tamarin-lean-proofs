import Distribution.examples.sapic.fast.MoedersheimWebService.set_abstr.Proofs
import Generated.Correspondence.Distribution.examples.sapic.fast.MoedersheimWebService.set_abstr.Theory
import TamarinDyLean.SemanticsHolds

/-- `SetAbst.Knows_Honest_Key_imp_Revoked` of `examples/sapic/fast/MoedersheimWebService/set-abstr.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.MoedersheimWebService.set_abstr.Knows_Honest_Key_imp_Revoked.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SetAbst.deep _root_.SetAbst.Knows_Honest_Key_imp_Revoked.deep :=
  SetAbst.Knows_Honest_Key_imp_Revoked.semantics_iff.2 SetAbst.Knows_Honest_Key_imp_Revoked_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.MoedersheimWebService.set_abstr.Knows_Honest_Key_imp_Revoked.holds via SetAbst.Knows_Honest_Key_imp_Revoked_proof
