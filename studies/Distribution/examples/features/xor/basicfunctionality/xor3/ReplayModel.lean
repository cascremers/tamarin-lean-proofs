-- The theory of `examples/features/xor/basicfunctionality/xor3.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `xor3.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory xor3
begin

builtins: xor

//  ⊕ or XOR


rule testsend:
  [ Fr(~a), Fr(~b), Fr(~c)]
--[ OnlyOnce()
  , Secret(~a XOR ~b) ]->
  [ Out(<~a XOR ~c, ~b XOR ~c>)]


restriction unique:
  "All #i #j. OnlyOnce() @i & OnlyOnce() @j ==> #i = #j"

// this secrecy lemma should be broken!
// FINDS ATTACK AUTOMATICALLY (2017-03-22)
lemma secrecybroken:
  "All x #i. Secret(x) @i ==> not (Ex #j. K(x) @j)"



end
#end_spthy

#tamarin_dylean xor3.deep as xor3.Replay
