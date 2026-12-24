-- The theory of `examples/features/macros/MacroInLemmasAndRestrictions.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `MacroInLemmasAndRestrictions.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory MacrosInLemmasAndRestrictions

begin

macros:
  m(x) = x, m2(x,y)= <x,y>, m3(x) = x

rule A:
  [ In(x) ] --[ A(m(x)) ]-> [ ]

rule B:
  [ In(x), In(y) ] --[ B(m2(x,y)) ]-> [ ]

rule C:
  [ In(x) ] --[ C(x) ]-> [ ]

restriction OnlyValidProcessing:
  "All x #i. A(m(m3(x)))@i ==> Ex y. x = y"

lemma M:
  exists-trace
  "Ex x #i. A(m(x))@i"

end
#end_spthy

#tamarin_dylean MacrosInLemmasAndRestrictions.deep as MacrosInLemmasAndRestrictions.Replay
