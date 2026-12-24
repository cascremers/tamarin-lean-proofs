import Distribution.examples.sapic.export.SSH.ssh_without_forwarding.Proofs
import Distribution.examples.sapic.export.SSH.ssh_without_forwarding.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `temp.injSP` of `examples/sapic/export/SSH/ssh-without-forwarding.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.export.SSH.ssh_without_forwarding.injSP.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.temp.deep _root_.temp.injSP.deep :=
  temp.injSP.semantics_iff.2 temp.injSP_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.export.SSH.ssh_without_forwarding.injSP.holds via temp.injSP_proof
