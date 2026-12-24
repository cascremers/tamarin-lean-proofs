-- The theory of `examples/regression/trace/guarded-connectives.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `guarded-connectives.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

/*
 * Substitution makes the alternatives identical. Collapsing the disjunction
 * must preserve its obligations and must not repeatedly create witnesses
 * while the solver merges duplicate Start nodes.
 */
theory GuardedConnectives
begin

rule Start:
  [ Fr(~x) ] --[ A(~x, ~x) ]-> [ Pending(~x) ]

rule Finish:
  [ Pending(x) ] --[ B(x), C('public') ]-> []

restriction repeated_obligation:
  "All x y #i. A(x,y)@i ==>
    ((Ex #j. B(x)@j & i < j) | (Ex #j. B(y)@j & i < j))"

lemma collapsed_disjunction_reachable:
  exists-trace
  "Ex x y #i. A(x,y)@i &
    ((Ex #j. B(x)@j & i < j) | (Ex #j. B(y)@j & i < j))"

lemma collapsed_disjunction_wrong_action:
  exists-trace
  "Ex x y #i. A(x,y)@i &
    ((Ex #j. C(x)@j & i < j) | (Ex #j. C(y)@j & i < j))"

lemma collapsed_disjunction_wrong_order:
  exists-trace
  "Ex x y #i. A(x,y)@i &
    ((Ex #j. B(x)@j & j < i) | (Ex #j. B(y)@j & j < i))"

lemma restriction_applies:
  "All x y #i. A(x,y)@i ==> Ex #j. B(x)@j & i < j"

end
#end_spthy

#tamarin_dylean GuardedConnectives.deep as GuardedConnectives.Replay
