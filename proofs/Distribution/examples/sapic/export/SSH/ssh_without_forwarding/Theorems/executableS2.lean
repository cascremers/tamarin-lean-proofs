import Distribution.examples.sapic.export.SSH.ssh_without_forwarding.Replay.executableS2
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `temp.executableS2` of `examples/sapic/export/SSH/ssh-without-forwarding.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.export.SSH.ssh_without_forwarding.executableS2.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.temp.deep _root_.temp.executableS2.deep :=
  temp.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.export.SSH.ssh_without_forwarding.executableS2.fails via temp.Replay.refutation
