import Distribution.examples.sapic.manual_proofs.MoedersheimWebService.set_abstr_lookup_sanity.Replay.Honest_Revoked_Known_Reachable
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SetAbst.Honest_Revoked_Known_Reachable` of `examples/sapic/manual-proofs/MoedersheimWebService/set-abstr-lookup-sanity.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.manual_proofs.MoedersheimWebService.set_abstr_lookup_sanity.Honest_Revoked_Known_Reachable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SetAbst.deep _root_.SetAbst.Honest_Revoked_Known_Reachable.deep :=
  SetAbst.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.manual_proofs.MoedersheimWebService.set_abstr_lookup_sanity.Honest_Revoked_Known_Reachable.holds via SetAbst.Replay.proof
