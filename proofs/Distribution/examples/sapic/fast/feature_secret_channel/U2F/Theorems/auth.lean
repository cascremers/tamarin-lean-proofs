import Distribution.examples.sapic.fast.feature_secret_channel.U2F.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `U2F.auth` of `examples/sapic/fast/feature-secret-channel/U2F.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.feature_secret_channel.U2F.auth.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.U2F.deep _root_.U2F.auth.deep :=
  U2F.auth_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.feature_secret_channel.U2F.auth.holds via U2F.auth_proof
