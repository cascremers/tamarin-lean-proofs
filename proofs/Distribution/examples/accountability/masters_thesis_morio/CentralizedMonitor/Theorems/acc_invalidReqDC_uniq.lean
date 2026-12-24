import Distribution.examples.accountability.masters_thesis_morio.CentralizedMonitor.MonitorDCUniqProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `CentralizedMonitor.acc_invalidReqDC_uniq` of `examples/accountability/masters-thesis-morio/CentralizedMonitor.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.accountability.masters_thesis_morio.CentralizedMonitor.acc_invalidReqDC_uniq.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.CentralizedMonitor.deep _root_.CentralizedMonitor.acc_invalidReqDC_uniq.deep :=
  CentralizedMonitor.acc_invalidReqDC_uniq_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.accountability.masters_thesis_morio.CentralizedMonitor.acc_invalidReqDC_uniq.holds via CentralizedMonitor.acc_invalidReqDC_uniq_proof
