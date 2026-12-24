import Distribution.examples.accountability.masters_thesis_morio.CentralizedMonitor.ReplayModel

namespace CentralizedMonitor
open Tamarin.Semantics

theorem acc_invalidReqDC_inj_proof : acc_invalidReqDC_inj := by
  intro tr _ θ _ x _ y _ a _ id _ i j ⟨⟨⟨_, different⟩, _⟩, _⟩
  exact ⟨different, fun same => different (EqE.symm same)⟩

end CentralizedMonitor
