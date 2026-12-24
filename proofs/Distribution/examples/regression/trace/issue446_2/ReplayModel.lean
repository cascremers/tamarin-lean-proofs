-- The theory of `examples/regression/trace/issue446-2.spthy` for the modules of its replayed lemmas in `Replay/`.
/- The spthy file from `issue446-2.spthy`, verbatim. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory MinValueEq
begin

/*
* Author: Philip Lukert
* Date: November 2021
* Comment: minimal counterexample for issue 329
*/

rule AttackerMsg:
    [ In(x) ]
  --[ Value(x) ]->
    [ ]

// should fail
lemma WrongEquality:
"All a b #i #j. Value(a)@i & Value(b)@j ==> a=b"


end
#end_spthy

#tamarin_dylean MinValueEq.deep as MinValueEq.Replay
