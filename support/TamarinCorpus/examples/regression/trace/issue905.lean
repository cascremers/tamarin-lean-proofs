-- The theory of `examples/regression/trace/issue905.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `issue905.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

// Regression for issue #905: user-declared em/3 is an ordinary function.
theory Em3A
begin
functions: em/3

rule Test:
  [ ] --[ Test(em('g', 'h', 'k')) ]-> [ ]

// The issue's formula used to crash when viewing a ternary EMap.
lemma L1: "All #i. Test(em('g', 'h', 'k')) @ #i ==> F"
end
#end_spthy

#tamarin_dylean Em3A.deep as Em3A.Replay
