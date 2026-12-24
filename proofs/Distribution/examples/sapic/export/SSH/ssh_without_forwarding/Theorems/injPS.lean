import Distribution.examples.sapic.export.SSH.ssh_without_forwarding.Proofs
import Distribution.examples.sapic.export.SSH.ssh_without_forwarding.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `temp.injPS` of `examples/sapic/export/SSH/ssh-without-forwarding.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.export.SSH.ssh_without_forwarding.injPS.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.temp.deep _root_.temp.injPS.deep :=
  temp.injPS.semantics_iff.2 temp.injPS_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.export.SSH.ssh_without_forwarding.injPS.holds via temp.injPS_proof
