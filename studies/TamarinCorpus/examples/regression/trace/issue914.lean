-- The theory of `examples/regression/trace/issue914.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `issue914.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

/*
 * Regression test for issue #914.
 * A user-defined AC operator binds more tightly than '^'.
 * The printer must keep parentheses around a '^' argument.
 * Without them, the stored theory reads back as a different
 * theory, and the verdict flips from falsified to verified.
 */
theory Issue914
begin

builtins: diffie-hellman
functions: add/2 [AC]

rule Gen:
  [ Fr(~e) ] --[ Secret( add('g'^~e, 'pad') ) ]-> [ Out( 'g'^~e ) ]

lemma secrecy:
  all-traces
  "All m #i. Secret(m) @ #i ==> not (Ex #j. K(m) @ #j)"

end
#end_spthy

#tamarin_dylean Issue914.deep as Issue914.Replay
