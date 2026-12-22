/- The spthy file from `issue326.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import Tamarin.DSL

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory MINIMAL

begin

/*
* Author: Cas Cremers
* Date: October 2020
* Comment: minimal example for issue 326
*/

rule X:
    [ NotProduced() ]
  --[ Never() ]->
    []

lemma notrace_ofcourse:
    exists-trace
    "Ex #i . Never()@i "

lemma notrace_maybe:
    exists-trace
    "Ex #i . Never()@i "
SOLVED

end
#end_spthy
