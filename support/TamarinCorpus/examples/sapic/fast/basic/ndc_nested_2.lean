-- The theory of `examples/sapic/fast/basic/ndc-nested-2.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `ndc-nested-2.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory nestedNDC2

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

lemma no_progress:
  exists-trace
  "((¬(∃ #t. A( ) @ #t)) ∧ (¬(∃ #t. B( ) @ #t))) ∧ (¬(∃ #t. C( ) @ #t))"
/*
guarded formula characterizing all satisfying traces:
"(∀ #t. (A( ) @ #t) ⇒ ⊥) ∧
 (∀ #t. (B( ) @ #t) ⇒ ⊥) ∧
 (∀ #t. (C( ) @ #t) ⇒ ⊥)"
*/
by sorry

// process: event Start( );
rule (modulo E) MessageIDRule[color=#ffffff,
                              issapicrule, role='Process']:
   [ Fr( ~mid_ ) ] --> [ MID_Receiver( ~mid_ ), MID_Sender( ~mid_ ) ]

// process: event Start( );
rule (modulo E) Init[color=#ffffff,
                     issapicrule, role='Process']:
   [ Fr( ~prog_ ) ]
  --[ ProgressFrom_( ~prog_ ), Init( ) ]->
   [ State_( ~prog_ ) ]

// process: event Start( );
rule (modulo E) eventStart_0_[color=#ffffff,
                              issapicrule, role='Process']:
   [ State_( ~prog_ ) ]
  --[ ProgressTo_1( ~prog_ ), Start( ) ]->
   [ State_1( ~prog_ ) ]

// process: !
rule (modulo E) p_0_11[color=#ffffff, issapicrule,
                       role='Process']:
   [ State_1( ~prog_ ) ] --> [ !Semistate_111( ~prog_ ) ]

// process: !
rule (modulo E) p_0_121[color=#ffffff, issapicrule,
                        role='Process']:
   [ State_1( ~prog_ ) ] --> [ !Semistate_1211( ~prog_ ) ]

// process: !
rule (modulo E) p_0_122[color=#ffffff, issapicrule,
                        role='Process']:
   [ State_1( ~prog_ ) ] --> [ !Semistate_1221( ~prog_ ) ]

// process: !
rule (modulo E) p_1_11[color=#ffffff, issapicrule,
                       role='Process']:
   [ Fr( ~prog_111 ), !Semistate_111( ~prog_ ) ]
  --[ ProgressFrom_111( ~prog_111 ) ]->
   [ State_111( ~prog_, ~prog_111 ) ]

// process: 0
rule (modulo E) eventA_0_111[color=#ffffff, issapicrule,
                             role='Process']:
   [ State_111( ~prog_, ~prog_111 ) ]
  --[ ProgressTo_1111( ~prog_111 ), A( ) ]->
   [ ]

// process: !
rule (modulo E) p_1_121[color=#ffffff, issapicrule,
                        role='Process']:
   [ Fr( ~prog_1211 ), !Semistate_1211( ~prog_ ) ]
  --[ ProgressFrom_1211( ~prog_1211 ) ]->
   [ State_1211( ~prog_, ~prog_1211 ) ]

// process: 0
rule (modulo E) eventB_0_1211[color=#ffffff, issapicrule,
                              role='Process']:
   [ State_1211( ~prog_, ~prog_1211 ) ]
  --[ ProgressTo_12111( ~prog_1211 ), B( ) ]->
   [ ]

// process: !
rule (modulo E) p_1_122[color=#ffffff, issapicrule,
                        role='Process']:
   [ Fr( ~prog_1221 ), !Semistate_1221( ~prog_ ) ]
  --[ ProgressFrom_1221( ~prog_1221 ) ]->
   [ State_1221( ~prog_, ~prog_1221 ) ]

// process: 0
rule (modulo E) eventC_0_1221[color=#ffffff, issapicrule,
                              role='Process']:
   [ State_1221( ~prog_, ~prog_1221 ) ]
  --[ ProgressTo_12211( ~prog_1221 ), C( ) ]->
   [ ]

restriction single_session:
  "∀ #i #j. ((Init( ) @ #i) ∧ (Init( ) @ #j)) ⇒ (#i = #j)"
  // safety formula

restriction Progress__to_1:
  "∀ prog_ #t.
    (ProgressFrom_( prog_ ) @ #t) ⇒ (∃ #t.1. ProgressTo_1( prog_ ) @ #t.1)"

restriction Progress_111_to_1111:
  "∀ prog_111 #t.
    (ProgressFrom_111( prog_111 ) @ #t) ⇒
    (∃ #t.1. ProgressTo_1111( prog_111 ) @ #t.1)"

restriction Progress_1211_to_12111:
  "∀ prog_1211 #t.
    (ProgressFrom_1211( prog_1211 ) @ #t) ⇒
    (∃ #t.1. ProgressTo_12111( prog_1211 ) @ #t.1)"

restriction Progress_1221_to_12211:
  "∀ prog_1221 #t.
    (ProgressFrom_1221( prog_1221 ) @ #t) ⇒
    (∃ #t.1. ProgressTo_12211( prog_1221 ) @ #t.1)"

restriction progressInit:
  "∃ #t. Init( ) @ #t"

/* All wellformedness checks were successful. */


end
#end_spthy

#tamarin_dylean nestedNDC2.deep as nestedNDC2.Replay
