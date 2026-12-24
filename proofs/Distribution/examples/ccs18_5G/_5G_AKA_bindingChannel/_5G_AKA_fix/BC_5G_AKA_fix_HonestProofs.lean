import Distribution.examples.ccs18_5G._5G_AKA_bindingChannel._5G_AKA_fix.ReplayModel
import Distribution.examples.ccs18_5G._5G_AKA_bindingChannel._5G_AKA_fix.Replay.executability_keyConf_honest

namespace «5G_aka_fix».Replay
open DY Tamarin

theorem prove_executability_honest : executability_honest := by
  apply (semantics_iff executability_honest.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2
  exact ⟨s27, reachable, linear, restrictions_hold,
    TamarinDyLean.ev_true (actionAt_iff s27) (by native_decide)⟩

end «5G_aka_fix».Replay
