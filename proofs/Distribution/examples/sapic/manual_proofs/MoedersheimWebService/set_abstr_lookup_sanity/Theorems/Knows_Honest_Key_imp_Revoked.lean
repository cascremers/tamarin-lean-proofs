import Distribution.examples.sapic.manual_proofs.MoedersheimWebService.set_abstr_lookup_sanity.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SetAbst.Knows_Honest_Key_imp_Revoked` of `examples/sapic/manual-proofs/MoedersheimWebService/set-abstr-lookup-sanity.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.manual_proofs.MoedersheimWebService.set_abstr_lookup_sanity.Knows_Honest_Key_imp_Revoked.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SetAbst.deep _root_.SetAbst.Knows_Honest_Key_imp_Revoked.deep :=
  SetAbst.Knows_Honest_Key_imp_Revoked_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.manual_proofs.MoedersheimWebService.set_abstr_lookup_sanity.Knows_Honest_Key_imp_Revoked.holds via SetAbst.Knows_Honest_Key_imp_Revoked_proof
