import Distribution.examples.accountability.masters_thesis_morio.CentralizedMonitor.ReplayModel
import Distribution.examples.accountability.masters_thesis_morio.CentralizedMonitor.MonitorInvariant

namespace CentralizedMonitor
open Tamarin.Semantics MonitorLog Authorization
set_option maxHeartbeats 6000000

theorem acc_invalidReqD_uniq_proof : acc_invalidReqD_uniq := by
  intro tr adm θ ht x _ a _ id _ i j ⟨⟨⟨log, _⟩, invalid⟩, nopair⟩
  apply Classical.byContradiction
  intro honest
  have fact := log_invariant adm θ ht (Q x) honest
    (i := i) (f := ⟨"Log",false,[Q x,Q a,Q id]⟩) log
  change logged (Q x) (Q x) (Q a) at fact
  obtain ⟨pat, mem, σ, typed, hit⟩ := Theory.action_origin adm.1
    (f := ⟨"Log",false,[Q x,Q a,Q id]⟩) (t := i) log
  change pat ∈ [
    ⟨"Log", false, [.var ⟨"x.3",.pub⟩, .var ⟨"a.3",.msg⟩, .var ⟨"id.1",.msg⟩]⟩,
    ⟨"Log", false, [.app "pair" [.var ⟨"x.3",.pub⟩, .var ⟨"y.2",.pub⟩],
      .var ⟨"a.4",.msg⟩, .var ⟨"id.2",.msg⟩]⟩] at mem
  obtain ⟨u, hu⟩ := typed ⟨"x.3",.pub⟩
  obtain ⟨v, hv⟩ := typed ⟨"y.2",.pub⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · have eq : Q (σ ⟨"x.3",.pub⟩) = Q x := (List.cons.inj (congrArg Fact.args hit)).1
    rw [hu] at eq
    rw [← eq] at fact
    exact invalid ((fact rfl).imp Msg.cls_eq_iff.mp Msg.cls_eq_iff.mp)
  · have eq : Q (.app "pair" [σ ⟨"x.3",.pub⟩, σ ⟨"y.2",.pub⟩]) = Q x :=
      (List.cons.inj (congrArg Fact.args hit)).1
    rw [hu, hv] at eq
    exact nopair ⟨.pub u, .pub _, .pub v, .pub _, Msg.cls_eq_iff.mp eq.symm⟩

end CentralizedMonitor
