-- The theory of `examples/regression/trace/partial-evaluation-collision.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `partial-evaluation-collision.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory PartialEvaluationCollision
begin
builtins: symmetric-encryption

// A generated variant of Dec has the same name as the independent Marker rule.
// Retaining Dec on export must not erase the other rule's refinement.
rule Dec:
  [ In(x) ] --> [ Out(sdec(x,'k')) ]
rule Dec___VARIANT_2:
  [] --[ Marker() ]-> []

lemma reachable: exists-trace "Ex #i. Marker() @ i"
lemma false_safety: "not (Ex #i. Marker() @ i)"
end
#end_spthy

#tamarin_dylean PartialEvaluationCollision.deep as PartialEvaluationCollision.Replay
