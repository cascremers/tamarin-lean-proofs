import Distribution.examples.sapic.fast.feature_locking_restriction.locking_restriction.Proofs
import Distribution.examples.sapic.fast.feature_locking_restriction.locking_restriction.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `LockingRestriction.ANotReachable` of `examples/sapic/fast/feature-locking-restriction/locking-restriction.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.feature_locking_restriction.locking_restriction.ANotReachable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.LockingRestriction.deep _root_.LockingRestriction.ANotReachable.deep :=
  LockingRestriction.ANotReachable.semantics_iff.2 LockingRestriction.ANotReachable_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.feature_locking_restriction.locking_restriction.ANotReachable.holds via LockingRestriction.ANotReachable_proof
