import Distribution.examples.accountability.masters_thesis_morio.CentralizedMonitor.ReplayModel

namespace CentralizedMonitor
open Tamarin.Semantics

theorem acc_invalidReqDC_verif_nonempty_proof : acc_invalidReqDC_verif_nonempty := by
  intro tr _ θ _ x _ y _ a ha id hid i j ⟨⟨⟨⟨_, executed⟩, _⟩, invalid⟩, _⟩ valid
  exact invalid (valid a ha id hid j executed)

end CentralizedMonitor
