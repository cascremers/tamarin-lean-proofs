-- The theory of `examples/sapic/fast/feature-progress/mini7.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `mini7.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory mini7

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

lemma A_B_possible:
  exists-trace "∃ #t1 #t2. (A( ) @ #t1) ∧ (B( ) @ #t2)"
/*
guarded formula characterizing all satisfying traces:
"∃ #t1 #t2. (A( ) @ #t1) ∧ (B( ) @ #t2)"
*/
by sorry

lemma A_forced:
  all-traces "∃ #t. A( ) @ #t"
/*
guarded formula characterizing all counter-examples:
"∀ #t. (A( ) @ #t) ⇒ ⊥"
*/
by sorry

// process: event A( );
rule (modulo E) MessageIDRule[color=#ffffff,
                              issapicrule, role='Process']:
   [ Fr( ~mid_ ) ] --> [ MID_Receiver( ~mid_ ), MID_Sender( ~mid_ ) ]

// process: event A( );
rule (modulo E) Init[color=#ffffff, issapicrule,
                     role='Process']:
   [ Fr( ~prog_ ) ]
  --[ ProgressFrom_( ~prog_ ), Init( ) ]->
   [ State_( ~prog_ ) ]

// process: !
rule (modulo E) eventA_0_[color=#ffffff, issapicrule,
                          role='Process']:
   [ State_( ~prog_ ) ]
  --[ ProgressTo_1( ~prog_ ), A( ) ]->
   [ !Semistate_11( ~prog_ ) ]

// process: !
rule (modulo E) p_1_1[color=#ffffff, issapicrule,
                      role='Process']:
   [ Fr( ~prog_11 ), !Semistate_11( ~prog_ ) ]
  --[ ProgressFrom_11( ~prog_11 ) ]->
   [ State_11( ~prog_, ~prog_11 ) ]

// process: !
rule (modulo E) p_0_112[color=#ffffff, issapicrule,
                        role='Process']:
   [ State_11( ~prog_, ~prog_11 ) ]
  -->
   [ !Semistate_1121( ~prog_, ~prog_11 ) ]

// process: 0
rule (modulo E) p_1_112[color=#ffffff, issapicrule,
                        role='Process']:
   [ !Semistate_1121( ~prog_, ~prog_11 ) ]
  --[ ProgressTo_11211( ~prog_11 ), C( ) ]->
   [ ]

// process: 0
rule (modulo E) eventB_0_111[color=#ffffff, issapicrule,
                             role='Process']:
   [ State_11( ~prog_, ~prog_11 ) ]
  --[ ProgressTo_1111( ~prog_11 ), B( ) ]->
   [ ]

restriction single_session:
  "∀ #i #j. ((Init( ) @ #i) ∧ (Init( ) @ #j)) ⇒ (#i = #j)"
  // safety formula

restriction Progress__to_1:
  "∀ prog_ #t.
    (ProgressFrom_( prog_ ) @ #t) ⇒ (∃ #t.1. ProgressTo_1( prog_ ) @ #t.1)"

restriction Progress_11_to_1111_or_11211:
  "∀ prog_11 #t.
    (ProgressFrom_11( prog_11 ) @ #t) ⇒
    ((∃ #t.1. ProgressTo_1111( prog_11 ) @ #t.1) ∨
     (∃ #t.1. ProgressTo_11211( prog_11 ) @ #t.1))"

restriction progressInit:
  "∃ #t. Init( ) @ #t"

/* All wellformedness checks were successful. */


end
#end_spthy

#tamarin_dylean mini7.deep as mini7.Replay
