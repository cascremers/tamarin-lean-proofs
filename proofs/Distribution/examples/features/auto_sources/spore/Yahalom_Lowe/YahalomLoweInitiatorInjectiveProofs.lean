import Shared.Inputs.YahalomUniquenessInputs
import Distribution.Shared.SharedProofCommands
import Distribution.examples.features.auto_sources.spore.Yahalom_Lowe.Theory
import Distribution.examples.features.auto_sources.spore.Yahalom_Lowe.YahalomLoweInitiatorAgreementProofs
import TamarinDyLean.Traces.Origin

open DY Tamarin
open Tamarin.Notation

namespace YahalomLowe.InitiatorUniqueness

set_option hygiene false in
local macro "select_state_rule" : tactic =>
  `(tactic| (
  rcases mem_rules step.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Init, Reveal_Longterm_Key, Reveal_Shortterm_Key, A_1, B_1, S_1, S_2, A_2, B_2] at hm; done)))

run_cmd do
  let [_, tail] := YahalomUniquenessInputs.proof.splitOn "#tamarin_disjointness" | throwError "expected the uniqueness proof"
  let [body, _] := tail.splitOn "end Yahalom.InitiatorUniqueness" | throwError "expected the end of the uniqueness proof"
  SharedProofCommands.check "YahalomInitiatorInjectiveProofs.lean" ("#tamarin_disjointness" ++ body)

end YahalomLowe.InitiatorUniqueness

namespace YahalomLowe

theorem injectiveagreement_A_proof : injectiveagreement_A := by
  intro tr hr lin res A B t i hi
  rcases noninjectiveagreement_A_proof tr hr lin res A B t i hi with ⟨j, run, lt⟩ | compromised
  · refine .inl ⟨j, run, lt, ?_⟩
    rintro ⟨C,D,k,hk,ne⟩
    obtain ⟨es,rfl,hes⟩ := build_of_reachable InitiatorUniqueness.trace_disjoint hr
    exact ne (InitiatorUniqueness.unique hes ((linear_build InitiatorUniqueness.trace_disjoint es).1 lin) hk hi)
  · exact .inr compromised

end YahalomLowe
