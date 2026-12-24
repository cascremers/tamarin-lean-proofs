import Distribution.examples.usenix23_ens.dp3t.Proofs
import Distribution.examples.usenix23_ens.dp3t.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `DP3T.upload_auth` of `examples/usenix23-ens/dp3t.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.usenix23_ens.dp3t.upload_auth.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.DP3T.deep _root_.DP3T.upload_auth.deep :=
  DP3T.upload_auth.semantics_iff.2 DP3T.upload_auth_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.usenix23_ens.dp3t.upload_auth.holds via DP3T.upload_auth_proof
