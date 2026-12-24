import Distribution.examples.sapic.export.SSH.ssh_with_forwarding_bounded.SshBoundedClientAgreementProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SSH.injSP` of `examples/sapic/export/SSH/ssh-with-forwarding-bounded.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.export.SSH.ssh_with_forwarding_bounded.injSP.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SSH.deep _root_.SSH.injSP.deep :=
  SSH.injSP_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.export.SSH.ssh_with_forwarding_bounded.injSP.holds via SSH.injSP_proof
