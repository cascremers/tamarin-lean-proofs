import Distribution.examples.sapic.fast.basic.exclusive_secrets.Proofs
import Distribution.examples.sapic.fast.basic.exclusive_secrets.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ExclusiveSecrets.exclusive_secrets` of `examples/sapic/fast/basic/exclusive-secrets.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.basic.exclusive_secrets.exclusive_secrets.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ExclusiveSecrets.deep _root_.ExclusiveSecrets.exclusive_secrets.deep :=
  ExclusiveSecrets.exclusive_secrets.semantics_iff.2 ExclusiveSecrets.exclusive_secrets_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.basic.exclusive_secrets.exclusive_secrets.holds via ExclusiveSecrets.exclusive_secrets_proof
