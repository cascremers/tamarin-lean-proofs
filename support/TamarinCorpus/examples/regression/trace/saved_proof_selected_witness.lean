-- The theory of `examples/regression/trace/saved-proof-selected-witness.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `saved-proof-selected-witness.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory SavedProofSelectedWitness
begin

rule A:
  [ ] --> [ !Choice('new') ]

rule B:
  [ ] --> [ !Choice('saved') ]

rule Use:
  [ !Choice(x) ] --[ Chosen(x) ]-> [ ]

// The saved witness is in B, but completing A could find a different one.
// --prove should retain B and omit A in single-trace modes.
// --stop-on-trace=none should still complete both cases.
lemma choose:
  exists-trace "Ex x #i. Chosen(x)@i"
simplify
solve( !Choice( x ) ▶₀ #i )
  case A
  by sorry
next
  case B
  SOLVED // trace found
qed

end
#end_spthy

#tamarin_dylean SavedProofSelectedWitness.deep as SavedProofSelectedWitness.Replay
