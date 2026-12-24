-- The theory of `examples/features/xor/xor.spthy` for the modules of its replayed lemmas in `Replay/`.
/- The spthy file from `xor.spthy`, verbatim. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory XorTest
begin

builtins: xor

rule Test:
  [ Fr(~x), Fr(~y) ]
  --[ Secret(~x) ]->
  [ Out(~x XOR ~y), Out(~y) ]

lemma Secret:
  " All x #i. ( Secret(x) @ #i ==> not ( Ex #j. K(x) @ #j )) " 
  
end
#end_spthy

#tamarin_dylean XorTest.deep as XorTest.Replay
