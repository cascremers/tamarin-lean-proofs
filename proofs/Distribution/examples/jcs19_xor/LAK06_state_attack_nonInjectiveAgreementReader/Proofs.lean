import Distribution.examples.jcs19_xor.LAK06_state_attack_nonInjectiveAgreementReader.ReplayModel
import TamarinDyLean.Replay.Semantics
import Distribution.Shared.Csf18XorLak06StateSteps

set_option tamarin.corpusLemmas true

namespace LAK06_state_attack_niagree_Reader.Replay
open DY Tamarin

#replay_Csf18XorLak06State

#tamarin_model_correspondence

theorem restrictions_hold : theoryData.restrictionsHold s8 :=
  TamarinDyLean.Replay.restrictions _ _ (by native_decide)

theorem executable_proof : executable := by
  apply (semantics_iff executable.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2
  exact ⟨s8, reachable, linear, restrictions_hold,
    TamarinDyLean.ev_true (actionAt_iff s8) (by native_decide)⟩

end LAK06_state_attack_niagree_Reader.Replay
