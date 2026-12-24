import Distribution.examples.accountability.masters_thesis_morio.CentralizedMonitor.ReplayModel

namespace CentralizedMonitor
open Tamarin.Semantics

theorem acc_invalidReqD_min_proof : acc_invalidReqD_min := by
  intro tr _ θ _ x _ a _ id _ i j _
  constructor
  · rintro ⟨z, _, _, _, _, _, _, _, _, same, different⟩
    exact different (EqE.symm same)
  · rintro ⟨z, _, _, _, _, _, _, _, _, _, _, ⟨same, _⟩, different, _⟩
    exact different (EqE.symm same)

end CentralizedMonitor
