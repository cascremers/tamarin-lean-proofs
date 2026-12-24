import Distribution.examples.accountability.masters_thesis_morio.CentralizedMonitor.Replay.acc_invalidReqDC_single
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `CentralizedMonitor.acc_invalidReqDC_single` of `examples/accountability/masters-thesis-morio/CentralizedMonitor.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.accountability.masters_thesis_morio.CentralizedMonitor.acc_invalidReqDC_single.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.CentralizedMonitor.deep _root_.CentralizedMonitor.acc_invalidReqDC_single.deep :=
  CentralizedMonitor.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.accountability.masters_thesis_morio.CentralizedMonitor.acc_invalidReqDC_single.holds via CentralizedMonitor.Replay.proof
