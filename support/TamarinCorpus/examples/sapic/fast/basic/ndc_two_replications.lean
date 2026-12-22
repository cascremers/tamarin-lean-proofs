-- The theory of `examples/sapic/fast/basic/ndc-two-replications.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `ndc-two-replications.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory NDCTwoReplications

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

lemma no_progress_possible:
  exists-trace "(¬(∃ #t. A( ) @ #t)) ∧ (¬(∃ #t. B( ) @ #t))"
/*
guarded formula characterizing all satisfying traces:
"(∀ #t. (A( ) @ #t) ⇒ ⊥) ∧ (∀ #t. (B( ) @ #t) ⇒ ⊥)"
*/
by sorry

lemma A_exclusive:
  all-traces "(∃ #t. A( ) @ #t) ⇒ (¬(∃ #t2. B( ) @ #t2))"
/*
guarded formula characterizing all counter-examples:
"(∃ #t. (A( ) @ #t)) ∧ (∃ #t2. (B( ) @ #t2))"
*/
by sorry

lemma B_exclusive:
  all-traces "(∃ #t. B( ) @ #t) ⇒ (¬(∃ #t2. A( ) @ #t2))"
/*
guarded formula characterizing all counter-examples:
"(∃ #t. (B( ) @ #t)) ∧ (∃ #t2. (A( ) @ #t2))"
*/
by sorry

// process: +
rule (modulo E) MessageIDRule[color=#ffffff, issapicrule,
                              role='Process']:
   [ Fr( ~mid_ ) ] --> [ MID_Receiver( ~mid_ ), MID_Sender( ~mid_ ) ]

// process: +
rule (modulo E) Init[color=#ffffff, issapicrule,
                     role='Process']:
   [ ] --[ Init( ) ]-> [ State_( ) ]

// process: !
rule (modulo E) p_0_1[color=#ffffff, issapicrule,
                      role='Process']:
   [ State_( ) ] --> [ !Semistate_11( ) ]

// process: !
rule (modulo E) p_0_2[color=#ffffff, issapicrule,
                      role='Process']:
   [ State_( ) ] --> [ !Semistate_21( ) ]

// process: !
rule (modulo E) p_1_1[color=#ffffff, issapicrule,
                      role='Process']:
   [ Fr( ~prog_11 ), !Semistate_11( ) ]
  --[ ProgressFrom_11( ~prog_11 ) ]->
   [ State_11( ~prog_11 ) ]

// process: 0
rule (modulo E) eventA_0_11[color=#ffffff, issapicrule,
                            role='Process']:
   [ State_11( ~prog_11 ) ] --[ ProgressTo_111( ~prog_11 ), A( ) ]-> [ ]

// process: !
rule (modulo E) p_1_2[color=#ffffff, issapicrule,
                      role='Process']:
   [ Fr( ~prog_21 ), !Semistate_21( ) ]
  --[ ProgressFrom_21( ~prog_21 ) ]->
   [ State_21( ~prog_21 ) ]

// process: 0
rule (modulo E) eventB_0_21[color=#ffffff, issapicrule,
                            role='Process']:
   [ State_21( ~prog_21 ) ] --[ ProgressTo_211( ~prog_21 ), B( ) ]-> [ ]

restriction single_session:
  "∀ #i #j. ((Init( ) @ #i) ∧ (Init( ) @ #j)) ⇒ (#i = #j)"
  // safety formula

restriction Progress_11_to_111:
  "∀ prog_11 #t.
    (ProgressFrom_11( prog_11 ) @ #t) ⇒
    (∃ #t.1. ProgressTo_111( prog_11 ) @ #t.1)"

restriction Progress_21_to_211:
  "∀ prog_21 #t.
    (ProgressFrom_21( prog_21 ) @ #t) ⇒
    (∃ #t.1. ProgressTo_211( prog_21 ) @ #t.1)"

restriction progressInit:
  "∃ #t. Init( ) @ #t"

/* All wellformedness checks were successful. */


end
#end_spthy

#tamarin_dylean NDCTwoReplications.deep as NDCTwoReplications.Replay
