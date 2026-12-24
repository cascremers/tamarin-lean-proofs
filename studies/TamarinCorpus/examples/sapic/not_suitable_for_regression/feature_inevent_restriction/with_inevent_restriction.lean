-- The theory of `examples/sapic/not-suitable-for-regression/feature-inevent-restriction/with-inevent-restriction.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `with-inevent-restriction.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory WithInEventRestriction
begin


// The following lemmas are not well formed and cannot be proven. They should
// only ensure that in_event is added.

// L+ & not L-
lemma lplus_notlminus_all:
  all-traces
  "Ex x #i. K(x)@i"

// not L+ & L-
lemma notlplus_lminus_ex:
  exists-trace
  "Ex x #i. not K(x)@i"

end
#end_spthy

#tamarin_dylean WithInEventRestriction.deep as WithInEventRestriction.Replay
