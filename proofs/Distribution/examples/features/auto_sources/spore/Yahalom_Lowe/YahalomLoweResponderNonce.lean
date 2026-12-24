import Distribution.examples.features.auto_sources.spore.Yahalom_Lowe.YahalomResponderCommands
import Distribution.examples.features.auto_sources.spore.Yahalom_Lowe.Theory
import Distribution.examples.features.auto_sources.spore.Yahalom_Lowe.YahalomLoweInitiatorAgreementProofs
import TamarinDyLean.Traces.Origin

open DY Tamarin
open Tamarin.Notation

namespace YahalomLowe.ResponderNonce

set_option hygiene false in
local macro "select_origin " h:term : tactic =>
  `(tactic| (
  rcases mem_rules $h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Init, Reveal_Longterm_Key, Reveal_Shortterm_Key, A_1, B_1, S_1, S_2, A_2, B_2] at hm; done)))

run_cmd YahalomResponderCommands.reuse YahalomResponderInputs.nonceProof "YahalomResponderNonce.lean" "#tamarin_disjointness" "end Yahalom.ResponderNonce"

end YahalomLowe.ResponderNonce
