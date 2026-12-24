import Distribution.examples.features.noise.secrecy_2_IK_proof.Theory
import Distribution.examples.features.noise.secrecy_2_IK_proof.NoiseIKPrintedReveal

set_option tamarin.corpusLemmas true
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
namespace secrecy_2_IK.Replay
open DY Tamarin

theorem refute_Secrecy_IK_2_for_Responder_unless_dishonest_re_or_dishonest_rs_or_reveal_e_Before_or_reveal_s_Before_or_reveal_re_AnyTime_or_reveal_rs_AnyTime_end : ¬ Secrecy_IK_2_for_Responder_unless_dishonest_re_or_dishonest_rs_or_reveal_e_Before_or_reveal_s_Before_or_reveal_re_AnyTime_or_reveal_rs_AnyTime_end := by
  intro valid
  have holds := (semantics_iff Secrecy_IK_2_for_Responder_unless_dishonest_re_or_dishonest_rs_or_reveal_e_Before_or_reveal_s_Before_or_reveal_re_AnyTime_or_reveal_rs_AnyTime_end.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1
    valid sIkR3 rIkR3 linearIkR3 restrictionsIkR3
  exact TamarinDyLean.ev_false (actionAt_iff sIkR3) (by native_decide) holds

end secrecy_2_IK.Replay
