import Distribution.examples.sapic.fast.basic.no_replication.Proofs
import Distribution.examples.sapic.fast.basic.no_replication.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `NoReplication.onlyOneSecret` of `examples/sapic/fast/basic/no-replication.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.basic.no_replication.onlyOneSecret.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.NoReplication.deep _root_.NoReplication.onlyOneSecret.deep :=
  NoReplication.onlyOneSecret.semantics_iff.2 NoReplication.onlyOneSecret_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.basic.no_replication.onlyOneSecret.holds via NoReplication.onlyOneSecret_proof
