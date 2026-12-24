import Distribution.examples.sapic.export.LAKE.lake_edhoc_DHmode_FS_KCI.Theory
import TamarinDyLean.Replay.Semantics
import Distribution.examples.sapic.export.LAKE.lake_edhoc_DHmode_FS_KCI.LakeEdhocDhIProofs

set_option tamarin.corpusLemmas true

namespace edhoc.Replay
open DY Tamarin

theorem executableR1_proof : executableR1 := by
  apply (semantics_iff executableR1.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2
  exact ⟨s54, reachable, linear, restrictions_hold,
    TamarinDyLean.ev_true (actionAt_iff s54) (by native_decide)⟩

end edhoc.Replay
