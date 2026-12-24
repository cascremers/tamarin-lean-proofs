import ProofReuse.NoiseIK.ResponderDishonestRe
import Distribution.examples.features.noise.secrecy_2_IK_proof.Theory
import Distribution.examples.features.noise.secrecy_2_IK_proof.NoiseSecrecy2IKPrintedExecutableProofs
import Distribution.Shared.ReplaySteps

set_option tamarin.corpusLemmas true
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

namespace secrecy_2_IK.Replay
open DY Tamarin

namespace DishonestRe

run_cmd ReplaySteps.elaborate (ProofReuse.NoiseIK.ResponderDishonestRe.source)

theorem reachable : s16.Reachable transition := r16
theorem linear : Linear TamarinDyLean.DFact s16 := linear_of_nodup s16 (by native_decide)
theorem restrictions_hold : theoryData.restrictionsHold s16 :=
  TamarinDyLean.Replay.restrictions _ _ (by native_decide)

end DishonestRe

theorem refute_Secrecy_IK_2_for_Responder_unless_dishonest_rs_or_reveal_e_AnyTime_or_reveal_re_AnyTime_or_reveal_rs_Before_end :
    ¬ Secrecy_IK_2_for_Responder_unless_dishonest_rs_or_reveal_e_AnyTime_or_reveal_re_AnyTime_or_reveal_rs_Before_end := fun h =>
  TamarinDyLean.ev_false (actionAt_iff DishonestRe.s16) (by native_decide)
    (((semantics_iff Secrecy_IK_2_for_Responder_unless_dishonest_rs_or_reveal_e_AnyTime_or_reveal_re_AnyTime_or_reveal_rs_Before_end.deep
      (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h)
      DishonestRe.s16 DishonestRe.reachable DishonestRe.linear DishonestRe.restrictions_hold)

end secrecy_2_IK.Replay
