-- The theory of `examples/regression/trace/issue193.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `issue193.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory RevealingSignatures
begin

builtins: hashing, revealing-signing

rule ONE:
  let
    pk = pk( ~sk )
    tSig = revealSign( ~random, ~sk )
  in
    [
        Fr( ~sk )
      , Fr( ~random )
    ]
  --[  ]->
    [ Out( tSig ), Key(~sk) ]

rule TWO:
  let
    m = getMessage( sig )
    pk = pk( ~sk )
  in
    [
        In( sig )
      , Key( ~sk )
    ]
  --[ Equality(revealVerify(sig,m,pk),true), A() ]->
    [  ]

lemma debug: exists-trace
  "
    Ex #i . A() @ i
  "

restriction equality:
  " All x y #i. Equality(x,y)@i ==> x = y "

end
#end_spthy

#tamarin_dylean RevealingSignatures.deep as RevealingSignatures.Replay
