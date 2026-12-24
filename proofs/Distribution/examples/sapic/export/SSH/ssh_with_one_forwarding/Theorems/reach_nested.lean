import Distribution.examples.sapic.export.SSH.ssh_with_one_forwarding.SapicSshForwardingNestedProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SSH.reach_nested` of `examples/sapic/export/SSH/ssh-with-one-forwarding.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.export.SSH.ssh_with_one_forwarding.reach_nested.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SSH.deep _root_.SSH.reach_nested.deep :=
  SSH.Replay.reach_nested_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.export.SSH.ssh_with_one_forwarding.reach_nested.holds via SSH.Replay.reach_nested_proof
