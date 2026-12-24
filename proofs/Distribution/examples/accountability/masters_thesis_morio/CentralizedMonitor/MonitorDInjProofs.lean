import Distribution.examples.accountability.masters_thesis_morio.CentralizedMonitor.ReplayModel

namespace CentralizedMonitor
open Tamarin.Semantics

theorem acc_invalidReqD_inj_proof : acc_invalidReqD_inj := by
  intro tr _ θ _
  exact True.intro

end CentralizedMonitor
