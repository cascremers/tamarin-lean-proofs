import Distribution.examples.sapic.export.SSH.ssh_with_one_forwarding.SapicSshForwardingSourceProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SSH.reach` of `examples/sapic/export/SSH/ssh-with-one-forwarding.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.export.SSH.ssh_with_one_forwarding.reach.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SSH.deep _root_.SSH.reach.deep :=
  SSH.Replay.reach_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.export.SSH.ssh_with_one_forwarding.reach.holds via SSH.Replay.reach_proof
