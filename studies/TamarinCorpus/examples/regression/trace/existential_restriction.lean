-- The theory of `examples/regression/trace/existential-restriction.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `existential-restriction.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

/*
 * An existential restriction without a disjunction also used to loop:
 * instantiating it before node merging settled created a new Finish witness
 * whenever the Pending premise was solved.
 */
theory ExistentialRestriction
begin

rule Start:
  [ Fr(~x) ] --[ A(~x) ]-> [ Pending(~x) ]

rule Finish:
  [ Pending(x) ] --[ B(x) ]-> []

restriction finish_after_start:
  "All x #i. A(x)@i ==> Ex #j. B(x)@j & i < j"

lemma reachable:
  exists-trace
  "Ex x #i. A(x)@i & (Ex #j. B(x)@j & i < j)"

lemma restriction_applies:
  "All x #i. A(x)@i ==> Ex #j. B(x)@j & i < j"

end
#end_spthy

#tamarin_dylean ExistentialRestriction.deep as ExistentialRestriction.Replay
