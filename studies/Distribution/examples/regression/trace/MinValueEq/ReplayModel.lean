-- The theory of `examples/regression/trace/MinValueEq.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `MinValueEq.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory MinValueEq
begin

rule AttackerMsg:
    [ In(x) ]
  --[ Value(x) ]->
    [ ]

// should fail
lemma WrongEquality:
"All a b #i #j. Value(a)@i & Value(b)@j ⇒ a=b"


end
#end_spthy

#tamarin_dylean MinValueEq.deep as MinValueEq.Replay
