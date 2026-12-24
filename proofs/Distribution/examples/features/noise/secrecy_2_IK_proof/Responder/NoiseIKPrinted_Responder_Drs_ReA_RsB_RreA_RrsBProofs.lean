import Distribution.examples.features.noise.secrecy_2_IK_proof.Theory
import Distribution.examples.features.noise.secrecy_2_IK_proof.Responder.NoiseIKPrintedResponderForwardSecrecy

namespace secrecy_2_IK
open Tamarin.Semantics Security
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem Secrecy_IK_2_for_Responder_unless_dishonest_rs_or_reveal_e_AnyTime_or_reveal_s_Before_or_reveal_re_AnyTime_or_reveal_rs_Before_end_proof :
    Secrecy_IK_2_for_Responder_unless_dishonest_rs_or_reveal_e_AnyTime_or_reveal_s_Before_or_reveal_re_AnyTime_or_reveal_rs_Before_end := by
  classical
  intro tr adm θ ht msg _ e _ me _ re _ peer _ t claim
  obtain ⟨ex,ok,rfl⟩ := adm.1
  by_cases own : Seen ex "RevealEk" (cls e)
  · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr own))))
  by_cases honest : Seen ex "HonestPk" (cls peer)
  · by_cases early : SeenBefore ex "RevealLtk" (cls peer) t
    · exact Or.inr (Or.inr early)
    by_cases late : Seen ex "RevealEk" (cls re)
    · exact Or.inr (Or.inl (Or.inr late))
    by_cases staticLeak : SeenBefore ex "RevealLtk" (cls me) t
    · exact Or.inr (Or.inl (Or.inl (Or.inr staticLeak)))
    exact Or.inl (responderThroughAcceptance ok claim (Or.inl own) false staticLeak honest early late)
  · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl honest))))

end secrecy_2_IK
