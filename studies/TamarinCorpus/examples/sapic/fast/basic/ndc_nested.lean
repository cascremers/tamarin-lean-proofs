-- The theory of `examples/sapic/fast/basic/ndc-nested.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `ndc-nested.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory nestedNDC

begin

// Function signature and definition of the equational theory E

functions: fst/1, h/1, pair/2, pk/1, sign/2, snd/1, true/0, verify/3
equations:
    fst(<x.1, x.2>) = x.1,
    snd(<x.1, x.2>) = x.2,
    verify(sign(x.1, x.2), x.1, pk(x.2)) = true

heuristic: p

section{* small example for progression function *}

lemma A_possible:
  exists-trace "∃ #t. A( ) @ #t"
/*
guarded formula characterizing all satisfying traces:
"∃ #t. (A( ) @ #t)"
*/
by sorry

lemma B_possible:
  exists-trace "∃ #t. B( ) @ #t"
/*
guarded formula characterizing all satisfying traces:
"∃ #t. (B( ) @ #t)"
*/
by sorry

lemma C_possible:
  exists-trace "∃ #t. C( ) @ #t"
/*
guarded formula characterizing all satisfying traces:
"∃ #t. (C( ) @ #t)"
*/
by sorry

lemma no_progress_possible:
  exists-trace "(¬(∃ #t. A( ) @ #t)) ∧ (¬(∃ #t. B( ) @ #t))"
/*
guarded formula characterizing all satisfying traces:
"(∀ #t. (A( ) @ #t) ⇒ ⊥) ∧ (∀ #t. (B( ) @ #t) ⇒ ⊥)"
*/
by sorry

lemma A_excludesBC:
  all-traces
  "(∃ #t. A( ) @ #t) ⇒ ((¬(∃ #t2. B( ) @ #t2)) ∧ (¬(∃ #t2. C( ) @ #t2)))"
/*
guarded formula characterizing all counter-examples:
"(∃ #t. (A( ) @ #t)) ∧ (((∃ #t2. (B( ) @ #t2)) ∨ (∃ #t2. (C( ) @ #t2))))"
*/
by sorry

lemma B_excludesAC:
  all-traces
  "(∃ #t. B( ) @ #t) ⇒ ((¬(∃ #t2. A( ) @ #t2)) ∧ (¬(∃ #t2. C( ) @ #t2)))"
/*
guarded formula characterizing all counter-examples:
"(∃ #t. (B( ) @ #t)) ∧ (((∃ #t2. (A( ) @ #t2)) ∨ (∃ #t2. (C( ) @ #t2))))"
*/
by sorry

lemma C_excludesAC:
  all-traces
  "(∃ #t. C( ) @ #t) ⇒ ((¬(∃ #t2. A( ) @ #t2)) ∧ (¬(∃ #t2. B( ) @ #t2)))"
/*
guarded formula characterizing all counter-examples:
"(∃ #t. (C( ) @ #t)) ∧ (((∃ #t2. (A( ) @ #t2)) ∨ (∃ #t2. (B( ) @ #t2))))"
*/
by sorry

lemma oneEventAlways:
  all-traces "((∃ #t. A( ) @ #t) ∨ (∃ #t. B( ) @ #t)) ∨ (∃ #t. C( ) @ #t)"
/*
guarded formula characterizing all counter-examples:
"(∀ #t. (A( ) @ #t) ⇒ ⊥) ∧
 (∀ #t. (B( ) @ #t) ⇒ ⊥) ∧
 (∀ #t. (C( ) @ #t) ⇒ ⊥)"
*/
by sorry

// process: +
rule (modulo E) MessageIDRule[color=#ffffff, issapicrule,
                              role='Process']:
   [ Fr( ~mid_ ) ] --> [ MID_Receiver( ~mid_ ), MID_Sender( ~mid_ ) ]

// process: +
rule (modulo E) Init[color=#ffffff, issapicrule,
                     role='Process']:
   [ Fr( ~prog_ ) ]
  --[ ProgressFrom_( ~prog_ ), Init( ) ]->
   [ State_( ~prog_ ) ]

// process: 0
rule (modulo E) eventA_0_1[color=#ffffff, issapicrule,
                           role='Process']:
   [ State_( ~prog_ ) ] --[ ProgressTo_11( ~prog_ ), A( ) ]-> [ ]

// process: 0
rule (modulo E) eventB_0_21[color=#ffffff, issapicrule,
                            role='Process']:
   [ State_( ~prog_ ) ] --[ ProgressTo_211( ~prog_ ), B( ) ]-> [ ]

// process: 0
rule (modulo E) eventC_0_22[color=#ffffff, issapicrule,
                            role='Process']:
   [ State_( ~prog_ ) ] --[ ProgressTo_221( ~prog_ ), C( ) ]-> [ ]

restriction single_session:
  "∀ #i #j. ((Init( ) @ #i) ∧ (Init( ) @ #j)) ⇒ (#i = #j)"
  // safety formula

restriction Progress__to_11_or_211_or_221:
  "∀ prog_ #t.
    (ProgressFrom_( prog_ ) @ #t) ⇒
    ((∃ #t.1. ProgressTo_11( prog_ ) @ #t.1) ∨
     ((∃ #t.1. ProgressTo_211( prog_ ) @ #t.1) ∨
      (∃ #t.1. ProgressTo_221( prog_ ) @ #t.1)))"

restriction progressInit:
  "∃ #t. Init( ) @ #t"

/* All wellformedness checks were successful. */


end
#end_spthy

#tamarin_dylean nestedNDC.deep as nestedNDC.Replay
