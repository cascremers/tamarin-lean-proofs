-- The theory of `examples/regression/trace/negated-equivalence.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `negated-equivalence.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory NegatedEquivalence
begin

rule Step:
  [] --[ Step() ]-> []

// All four lemmas must verify. Negating an equivalence must disjoin,
// rather than conjoin, the negations of its two implication arms.
lemma negated_equivalence:
  "not (T <=> F)"

lemma expanded_equivalent:
  "(T & not F) | (not T & F)"

lemma exists_negated_equivalence:
  exists-trace "not (T <=> F)"

lemma exists_expanded_equivalent:
  exists-trace "(T & not F) | (not T & F)"

end
#end_spthy

#tamarin_dylean NegatedEquivalence.deep as NegatedEquivalence.Replay
