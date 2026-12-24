import Distribution.examples.accountability.masters_thesis_morio.CentralizedMonitor.ReplayModel
import Distribution.examples.accountability.masters_thesis_morio.CentralizedMonitor.MonitorInvariant

namespace CentralizedMonitor
open Tamarin.Semantics MonitorLog Authorization
set_option maxHeartbeats 6000000

theorem acc_invalidReqDC_uniq_proof : acc_invalidReqDC_uniq := by
  intro tr adm θ ht x _ y _ a _ id _ i j ⟨⟨⟨⟨log, _⟩, _⟩, invalid⟩, _⟩
  have h (p : C) (honest : ¬ ∃ t, tr.actionOccursAt ⟨"Corrupted",false,[p]⟩ t) :
      Both p (Q x) (Q y) (Q a) := by
    have fact := log_invariant adm θ ht p honest
      (i := i) (f := ⟨"Log",false,[Q (.app "pair" [x,y]), Q a,Q id]⟩) log
    change logged p (Q (.app "pair" [x,y])) (Q a) at fact
    unfold logged at fact
    rw [pairView] at fact
    exact fact
  constructor
  · apply Classical.byContradiction
    intro honest
    exact invalid (((h (Q x) honest).1 rfl).imp Msg.cls_eq_iff.mp Msg.cls_eq_iff.mp)
  · apply Classical.byContradiction
    intro honest
    exact invalid (((h (Q y) honest).2 rfl).imp Msg.cls_eq_iff.mp Msg.cls_eq_iff.mp)

end CentralizedMonitor
