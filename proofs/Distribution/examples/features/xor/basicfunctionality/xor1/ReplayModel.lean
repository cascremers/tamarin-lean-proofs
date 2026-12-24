-- The theory of `examples/features/xor/basicfunctionality/xor1.spthy` for the modules of its replayed lemmas in `Replay/`.
/- The spthy file from `xor1.spthy`, verbatim. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory xor1
begin

builtins: xor

//  ⊕ or XOR for exclusive-or


rule testsend:
  [ Fr(~x), Fr(~y)]
--[ OnlyOnce()
  , Secret(~x) ]->
  [ Out(<~x XOR ~y, ~y>)]

restriction unique:
  "All #i #j. OnlyOnce() @i & OnlyOnce() @j ==> #i = #j"

// this secrecy lemma should be broken!
// FINDS ATTACK AUTOMATICALLY (2017-03-22)
lemma secrecybroken:
  "All x #i. Secret(x) @i ==> not (Ex #j. K(x) @j)"



end
#end_spthy

#tamarin_dylean xor1.deep as xor1.Replay
