import Distribution.examples.jcs19_xor.LD07_proof_recentalive_tag_bounded.Jcs19LD07RecentAlive
import TamarinDyLean.Replay.Semantics
import Distribution.examples.jcs19_xor.Shared.Jcs19LD07AttackSteps

set_option tamarin.corpusLemmas true

#tamarin_dylean LD07_proof_recentalive_tag_bounded.deep as LD07_proof_recentalive_tag_bounded.Attack
namespace LD07_proof_recentalive_tag_bounded.Attack
open DY Tamarin
set_option maxRecDepth 8192

#replay_Jcs19LD07Attack

#tamarin_model_correspondence

theorem linear5 : Linear TamarinDyLean.DFact s5 := linear_of_nodup s5 (by native_decide)
theorem restrictions5 : theoryData.restrictionsHold s5 :=
  TamarinDyLean.Replay.restrictions _ _ (by native_decide)

theorem recentalive_reader_refutation : ¬ recentalive_reader := fun h =>
  TamarinDyLean.ev_false (actionAt_iff s5) (by native_decide)
    (((semantics_iff recentalive_reader.deep
      (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h)
      s5 r5 linear5 restrictions5)

theorem linear15 : Linear TamarinDyLean.DFact s15 := linear_of_nodup s15 (by native_decide)
theorem restrictions15 : theoryData.restrictionsHold s15 :=
  TamarinDyLean.Replay.restrictions _ _ (by native_decide)

theorem WA_tag_refutation : ¬ WA_tag := fun h =>
  TamarinDyLean.ev_false (actionAt_iff s15) (by native_decide)
    (((semantics_iff WA_tag.deep
      (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h)
      s15 r15 linear15 restrictions15)

end LD07_proof_recentalive_tag_bounded.Attack
