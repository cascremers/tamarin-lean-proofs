-- The theory of `examples/sapic/not-suitable-for-regression/feature-inevent-restriction/without-invent-restriction.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `without-invent-restriction.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory WithoutInEventRestriction

begin

// Function signature and definition of the equational theory E

functions: fst/1, pair/2, snd/1
equations: fst(<x.1, x.2>) = x.1, snd(<x.1, x.2>) = x.2

heuristic: p

lemma lplus_lminus_all:
  all-traces "∃ #i. A( ) @ #i"
/*
guarded formula characterizing all counter-examples:
"∀ #i. (A( ) @ #i) ⇒ ⊥"
*/
by sorry

lemma lplus_lminus_ex:
  exists-trace "∃ #i. A( ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ #i. (A( ) @ #i)"
*/
by sorry

lemma lplus_notlminus_ex:
  exists-trace "∃ x #i. K( x ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ x #i. (K( x ) @ #i)"
*/
by sorry

lemma notlplus_lminus_all:
  all-traces "∃ x #i. ¬(K( x ) @ #i)"
/*
conversion to guarded formula failed:
  unguarded variable(s) 'x', '#i' in the subformula
    "∃ x #i. ¬(K( x ) @ #i)"
  in the formula
    "∃ x #i. ¬(K( x ) @ #i)"
*/
by sorry

// process: 0
rule (modulo E) Init[color=#ffffff, issapicrule,
                     role='Process']:
   [ ] --[ Init( ) ]-> [ State_( ) ]

// process: 0
rule (modulo E) p_0_[color=#ffffff, issapicrule,
                     role='Process']:
   [ State_( ) ] --> [ ]

restriction single_session:
  "∀ #i #j. ((Init( ) @ #i) ∧ (Init( ) @ #j)) ⇒ (#i = #j)"
  // safety formula

/*
WARNING: the following wellformedness checks failed!

Formula guardedness
===================

  Lemma `notlplus_lminus_all' cannot be converted to a guarded formula:
    unguarded variable(s) 'x', '#i' in the subformula
      "∃ x #i. ¬(K( x ) @ #i)"
    in the formula
      "∃ x #i. ¬(K( x ) @ #i)"
*/


end
#end_spthy

#tamarin_dylean WithoutInEventRestriction.deep as WithoutInEventRestriction.Replay
