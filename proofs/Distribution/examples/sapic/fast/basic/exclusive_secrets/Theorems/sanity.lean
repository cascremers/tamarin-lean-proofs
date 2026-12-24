import Distribution.examples.sapic.fast.basic.exclusive_secrets.Proofs
import Distribution.examples.sapic.fast.basic.exclusive_secrets.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ExclusiveSecrets.sanity` of `examples/sapic/fast/basic/exclusive-secrets.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.basic.exclusive_secrets.sanity.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ExclusiveSecrets.deep _root_.ExclusiveSecrets.sanity.deep :=
  ExclusiveSecrets.sanity.semantics_iff.2 ExclusiveSecrets.sanity_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.basic.exclusive_secrets.sanity.holds via ExclusiveSecrets.sanity_proof
