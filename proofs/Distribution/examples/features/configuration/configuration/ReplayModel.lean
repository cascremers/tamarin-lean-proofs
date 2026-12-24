-- The theory of `examples/features/configuration/configuration.spthy` for the modules of its replayed lemmas in `Replay/`.
/- The spthy file from `configuration.spthy`, verbatim. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory TestConfiguration
configuration: "--auto-sources --stop-on-trace=BFS"
begin
rule Testing:
  [ Fr(x) ]
--[ Test(x) ]->
  [ F1(x) ]

lemma test_lemma:
  exists-trace
  "Ex x #i. Test(x) @ i"

end

#end_spthy

#tamarin_dylean TestConfiguration.deep as TestConfiguration.Replay
