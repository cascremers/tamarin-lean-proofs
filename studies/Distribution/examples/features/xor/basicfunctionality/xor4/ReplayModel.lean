-- The theory of `examples/features/xor/basicfunctionality/xor4.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `xor4.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory xor4
begin

builtins: xor

//  ⊕ or XOR


rule testsend:
  [ Fr(~a), Fr(~b), Fr(~c), Fr(~d), Fr(~e)]
--[ OnlyOnce()
  , Secret(~a) ]->
  [ Out(<~a XOR ~b, ~b XOR ~c, ~c XOR ~d XOR ~e, ~d XOR ~e>)]

restriction unique:
  "All #i #j. OnlyOnce() @i & OnlyOnce() @j ==> #i = #j"

// this secrecy lemma should be broken!
// FINDS ATTACK AUTOMATICALLY (2017-03-22)
lemma secrecybroken:
  "All x #i. Secret(x) @i ==> not (Ex #j. K(x) @j)"



end
#end_spthy

#tamarin_dylean xor4.deep as xor4.Replay
