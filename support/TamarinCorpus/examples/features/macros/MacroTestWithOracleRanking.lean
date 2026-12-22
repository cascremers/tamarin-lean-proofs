-- The theory of `examples/features/macros/MacroTestWithOracleRanking.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `MacroTestWithOracleRanking.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory OracleRanking

begin

/*
 * Initial Protocol:    features/heuristic/OracleRanking.spthy     
 * Modeler:             Thiebaux Valentin
 * Date:                July 2023
 *
 * Status: 	            working
 * Used to test macros with heuristic.
*/

heuristic: o "../heuristic/oracle-default"

macros: test() = ~x

rule test:
  [ Fr(test()) ]--[ A(test()) ]->[ Out(test()) ]

lemma default:
  exists-trace
  "Ex x #i. A(x)@i"

lemma oracle1 [heuristic=o "../heuristic/oracle-1"]:
  exists-trace
  "Ex x #i. A(x)@i"

lemma oracle2 [heuristic=O "../heuristic/oracle-2"]:
  exists-trace
  "Ex x #i. A(x)@i"

end
#end_spthy

#tamarin_dylean OracleRanking.deep as OracleRanking.Replay
