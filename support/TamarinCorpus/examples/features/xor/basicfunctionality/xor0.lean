-- The theory of `examples/features/xor/basicfunctionality/xor0.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `xor0.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory xor0
begin

builtins: xor

rule challenge:
  [Fr(~a), Fr(~b) ]
--[ Challenge(~a ⊕ ~b)]->
  [ Out(<~a, ~b>) ]


rule receive [no_derivcheck]:
 [ In(~a  ⊕ ~b) ]
--[ Response(~a ⊕ ~b) ]->
 []

// FINDS EXPECTED TRACE AUTOMATICALLY (2017-03-22)
lemma crworks:
  exists-trace
  "Ex x #i #j. Challenge(x)@i & Response(x)@j"

end
#end_spthy

#tamarin_dylean xor0.deep as xor0.Replay
