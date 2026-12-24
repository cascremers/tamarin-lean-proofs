import Distribution.examples.sapic.export.SSH.ssh_with_forwarding_bounded.SshBoundedServerAgreementProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SSH.injPS` of `examples/sapic/export/SSH/ssh-with-forwarding-bounded.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.export.SSH.ssh_with_forwarding_bounded.injPS.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SSH.deep _root_.SSH.injPS.deep :=
  SSH.injPS_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.export.SSH.ssh_with_forwarding_bounded.injPS.holds via SSH.injPS_proof
