-- The theory of `examples/regression/trace/defaultoracle.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `defaultoracle.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory DefaultOracle
begin

heuristic: osopo
rule Rule:
  []--[A()]->[]

lemma Test1 [heuristic=soioo]:
  exists-trace
  " Ex #i. A()@i"

lemma Test2:
  exists-trace
  " Ex #i #j. A()@i & A()@j"

end
#end_spthy

#tamarin_dylean DefaultOracle.deep as DefaultOracle.Replay
