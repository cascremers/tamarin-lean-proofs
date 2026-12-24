import Distribution.examples.accountability.masters_thesis_morio.CentralizedMonitor.MonitorDVerifNonemptyProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `CentralizedMonitor.acc_invalidReqD_verif_nonempty` of `examples/accountability/masters-thesis-morio/CentralizedMonitor.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.accountability.masters_thesis_morio.CentralizedMonitor.acc_invalidReqD_verif_nonempty.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.CentralizedMonitor.deep _root_.CentralizedMonitor.acc_invalidReqD_verif_nonempty.deep :=
  CentralizedMonitor.acc_invalidReqD_verif_nonempty_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.accountability.masters_thesis_morio.CentralizedMonitor.acc_invalidReqD_verif_nonempty.holds via CentralizedMonitor.acc_invalidReqD_verif_nonempty_proof
