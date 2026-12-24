import External.double_ratchet_clone_detection.double_ratchet.ReceiveObservations
import External.double_ratchet_clone_detection.double_ratchet.EpochOrigin
import External.double_ratchet_clone_detection.double_ratchet.EpochBudget

namespace double_ratchet.chain_step_precedes_detect_clone_for_epoch_key
open Tamarin.Semantics ThreadOrigin
theorem proof : double_ratchet.chain_step_precedes_detect_clone_for_epoch_key := by
  intro tr adm θ sorted th ht a ha b hb e _ s _ n _ number _ mac _ i j ⟨step,detect,noClone,_⟩
  by_cases earlier : j < i
  · obtain ⟨x,_,also⟩ := ReceiveObservations.detect adm.1 detect
    obtain ⟨q,qi,init,gap⟩ := (EpochOrigin.latest adm θ sorted step).resolve_right
      (fun ⟨k,lt,copy⟩ => noClone ⟨k,Or.inl lt,copy⟩)
    obtain ⟨v,vj,prior⟩ := (EpochOrigin.chain adm θ sorted also).resolve_right
      (fun ⟨k,lt,copy⟩ => noClone ⟨k,Or.inr lt,copy⟩)
    have same := EpochBudget.unique adm θ sorted th a b e ht ha hb init prior
    obtain rfl := same
    rcases vj with atDetect | before
    · change q = j at atDetect
      subst j
      exact False.elim (Theory.exclusive_actions adm.1 "Initialized" "DetectClone" rfl rfl
        (by decide +kernel) init detect)
    · exact False.elim (gap detect rfl before earlier)
  · change i = j ∨ i < j
    grind

#tamarin_check_axioms proof
end double_ratchet.chain_step_precedes_detect_clone_for_epoch_key
