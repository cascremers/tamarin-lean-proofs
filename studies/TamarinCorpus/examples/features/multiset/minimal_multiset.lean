-- The theory of `examples/features/multiset/minimal_multiset.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `minimal_multiset.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory minimal_multiset begin

builtins: multiset

rule A:
  [ Fr(~x) ] --[]-> [ Out(~x + $A), S(~x) ]

rule B:
  [ S(~x), In(~x) ] --[ Reach() ]-> []

lemma Reachable:
  exists-trace
  "Ex #i. Reach() @ i"


end

#end_spthy

#tamarin_dylean minimal_multiset.deep as minimal_multiset.Replay
