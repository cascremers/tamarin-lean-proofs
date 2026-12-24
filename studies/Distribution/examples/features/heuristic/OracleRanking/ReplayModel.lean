-- The theory of `examples/features/heuristic/OracleRanking.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `OracleRanking.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory OracleRanking

begin

heuristic: o "./oracle-default"

rule test:
  [ Fr(~x) ]--[ A(~x) ]->[ Out(~x) ]

lemma default:
  exists-trace
  "Ex x #i. A(x)@i"

lemma oracle1 [heuristic=o "./oracle-1"]:
  exists-trace
  "Ex x #i. A(x)@i"

lemma oracle2 [heuristic=O "./oracle-2"]:
  exists-trace
  "Ex x #i. A(x)@i"

end
#end_spthy

#tamarin_dylean OracleRanking.deep as OracleRanking.Replay
