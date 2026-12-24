-- The theory of `examples/features/xor/xorplusdh.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `xorplusdh.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory XorPlusDHTest
begin

builtins: xor, diffie-hellman

rule Test:
  [ Fr(~x), Fr(~y) ]
  --[ Secret(~x) ]->
  [ Out(~x XOR ~y), Out(~y) ]

lemma Secret:
  " All x #i. ( Secret(x) @ #i ==> not ( Ex #j. K(x) @ #j )) " 
  
end
#end_spthy

#tamarin_dylean XorPlusDHTest.deep as XorPlusDHTest.Replay
