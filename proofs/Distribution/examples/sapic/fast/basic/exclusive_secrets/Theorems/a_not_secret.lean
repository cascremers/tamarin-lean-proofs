import Distribution.examples.sapic.fast.basic.exclusive_secrets.Replay.a_not_secret
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ExclusiveSecrets.a_not_secret` of `examples/sapic/fast/basic/exclusive-secrets.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.basic.exclusive_secrets.a_not_secret.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ExclusiveSecrets.deep _root_.ExclusiveSecrets.a_not_secret.deep :=
  ExclusiveSecrets.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.basic.exclusive_secrets.a_not_secret.holds via ExclusiveSecrets.Replay.proof
