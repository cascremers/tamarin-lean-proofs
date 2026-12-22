-- The theory of `examples/regression/trace/issue753-4.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `issue753-4.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory SameFunctionsInBuiltins
begin

builtins: hashing, signing

// FIXME: Just to keep the python parser happy
lemma False:
  "F"

// Both define hashing function h\1, so it should not generate an error.
end
#end_spthy

#tamarin_dylean SameFunctionsInBuiltins.deep as SameFunctionsInBuiltins.Replay
