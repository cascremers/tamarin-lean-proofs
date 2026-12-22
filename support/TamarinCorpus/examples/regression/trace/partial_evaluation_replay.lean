-- The theory of `examples/regression/trace/partial-evaluation-replay.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `partial-evaluation-replay.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory PartialEvaluationReplay
begin

// A small saved result of partial evaluation. On reloading, the compiled
// Seed rule can have different variable indices from its E-rule. Evaluating
// it again must keep its name, so the saved case below still replays.
rule Seed:
  [ Fr(~s.1), Fr(~k) ] --[ Seeded(~s.1) ]-> [ !Key(~k) ]

rule Use:
  [ !Key(~k) ] --[ Used(~k) ]-> []

lemma use: exists-trace "Ex k #i. Used(k)@i"
simplify
solve( !Key(~k) ▶₀ #i )
  case Seed
  SOLVED // trace found
qed

end
#end_spthy

#tamarin_dylean PartialEvaluationReplay.deep as PartialEvaluationReplay.Replay
