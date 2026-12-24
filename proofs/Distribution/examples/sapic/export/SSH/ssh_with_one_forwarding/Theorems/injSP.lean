import Distribution.examples.sapic.export.SSH.ssh_with_one_forwarding.SshForwardingClientAgreementProofs
import Distribution.examples.sapic.export.SSH.ssh_with_one_forwarding.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SSH.injSP` of `examples/sapic/export/SSH/ssh-with-one-forwarding.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.export.SSH.ssh_with_one_forwarding.injSP.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SSH.deep _root_.SSH.injSP.deep :=
  SSH.injSP.semantics_iff.2 SSH.injSP_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.export.SSH.ssh_with_one_forwarding.injSP.holds via SSH.injSP_proof
