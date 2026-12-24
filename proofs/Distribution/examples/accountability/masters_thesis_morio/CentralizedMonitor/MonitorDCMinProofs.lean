import Distribution.examples.accountability.masters_thesis_morio.CentralizedMonitor.ReplayModel
import Distribution.examples.accountability.masters_thesis_morio.CentralizedMonitor.MonitorLog

namespace CentralizedMonitor
open Tamarin.Semantics
set_option maxHeartbeats 6000000

theorem acc_invalidReqDC_min_proof : acc_invalidReqDC_min := by
  intro tr adm θ _ x _ y _ a _ id _ i j ⟨⟨⟨⟨log, _⟩, _⟩, _⟩, minimal⟩
  constructor
  · rintro ⟨z, hz, b, hb, n, hn, s, t, ⟨bad, _⟩, eq, _⟩
    exact minimal ⟨z, hz, b, hb, n, hn, s, t, ⟨bad,
      MonitorLog.leftNotPair adm (x := x) (y := y) (a := a) (id := id) (i := i) log⟩, eq⟩
  · rintro ⟨u, _, v, _, _, _, _, _, _, _, ⟨⟨⟨_, neq⟩, _⟩, _⟩, ⟨hu, hv⟩, miss⟩
    rcases hu with ux | uy <;> rcases hv with vx | vy
    · exact neq (EqE.trans ux (EqE.symm vx))
    · exact miss.elim (fun h => h.1 (EqE.symm ux)) (fun h => h.2 (EqE.symm vy))
    · exact miss.elim (fun h => h.2 (EqE.symm vx)) (fun h => h.1 (EqE.symm uy))
    · exact neq (EqE.trans uy (EqE.symm vy))

end CentralizedMonitor
