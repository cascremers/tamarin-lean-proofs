import Distribution.examples.jcs19_xor.LD07_proof_recentalive_tag_bounded.Jcs19LD07RecentAlive
import TamarinDyLean.Replay.Semantics
import Distribution.examples.jcs19_xor.Shared.Jcs19LD07Steps

set_option tamarin.corpusLemmas true

#tamarin_dylean LD07_proof_recentalive_tag_bounded.deep as LD07_proof_recentalive_tag_bounded.Replay
namespace LD07_proof_recentalive_tag_bounded.Replay
open DY Tamarin

#replay_Jcs19LD07

#tamarin_model_correspondence

theorem restrictions_hold : theoryData.restrictionsHold s8 :=
  TamarinDyLean.Replay.restrictions _ _ (by native_decide)

theorem executable_proof : executable := by
  apply (semantics_iff executable.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2
  exact ⟨s8, reachable, linear, restrictions_hold,
    TamarinDyLean.ev_true (actionAt_iff s8) (by native_decide)⟩

end LD07_proof_recentalive_tag_bounded.Replay
