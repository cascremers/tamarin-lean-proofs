-- The theory of `examples/sapic/fast/feature-progress/mini6.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `mini6.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory mini6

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

lemma B_impossible:
  all-traces "¬(∃ #t. B( ) @ #t)"
/*
guarded formula characterizing all counter-examples:
"∃ #t. (B( ) @ #t)"
*/
by sorry

// process: new a.1;
rule (modulo E) MessageIDRule[color=#ffffff,
                              issapicrule, role='Process']:
   [ Fr( ~mid_ ) ] --> [ MID_Receiver( ~mid_ ), MID_Sender( ~mid_ ) ]

// process: new a.1;
rule (modulo E) Init[color=#ffffff, issapicrule,
                     role='Process']:
   [ Fr( ~prog_ ) ]
  --[ ProgressFrom_( ~prog_ ), Init( ) ]->
   [ State_( ~prog_ ) ]

// process: !
rule (modulo E) newa_0_[color=#ffffff, issapicrule,
                        role='Process']:
   [ State_( ~prog_ ), Fr( a.1 ) ]
  --[ ProgressTo_1( ~prog_ ) ]->
   [ !Semistate_11( ~prog_, a.1 ) ]

// process: !
rule (modulo E) p_1_1[color=#ffffff, issapicrule,
                      role='Process']:
   [ Fr( ~prog_11 ), !Semistate_11( ~prog_, a.1 ) ]
  --[ ProgressFrom_11( ~prog_11 ) ]->
   [ State_11( ~prog_, ~prog_11, a.1 ) ]

// process: if a.1=a.1
rule (modulo E) ifaa_0_11[color=#ffffff,
                          issapicrule, role='Process']:
   [ State_11( ~prog_, ~prog_11, a.1 ) ]
  --[ ProgressTo_111( ~prog_11 ), Pred_Eq( a.1, a.1 ) ]->
   [ State_111( ~prog_, ~prog_11, a.1 ) ]

// process: in('r',m.1);
rule (modulo E) inrm_0_111[color=#ffffff,
                           issapicrule, role='Process']:
   [
   Fr( ~prog_1111 ), State_111( ~prog_, ~prog_11, a.1 ), In( m.1 ),
   MID_Receiver( ~mid_111 )
   ]
  --[ ProgressFrom_1111( ~prog_1111 ), Receive( ~mid_111, m.1 ) ]->
   [ State_1111( ~prog_, ~prog_11, ~prog_1111, a.1, m.1 ) ]

// process: 0
rule (modulo E) eventA_0_1111[color=#ffffff, issapicrule,
                              role='Process']:
   [ State_1111( ~prog_, ~prog_11, ~prog_1111, a.1, m.1 ) ]
  --[ ProgressTo_11111( ~prog_1111 ), A( ) ]->
   [ ]

// process: if a.1=a.1
rule (modulo E) ifaa_1_11[color=#ffffff,
                          issapicrule, role='Process']:
   [ State_11( ~prog_, ~prog_11, a.1 ) ]
  --[ Pred_Not_Eq( a.1, a.1 ) ]->
   [ State_112( ~prog_, ~prog_11, a.1 ) ]

// process: 0
rule (modulo E) eventB_0_112[color=#ffffff, issapicrule,
                             role='Process']:
   [ State_112( ~prog_, ~prog_11, a.1 ) ]
  --[ ProgressTo_1121( ~prog_11 ), B( ) ]->
   [ ]

restriction predicate_eq:
  "∀ #i a b. (Pred_Eq( a, b ) @ #i) ⇒ (a = b)"
  // safety formula

restriction predicate_not_eq:
  "∀ #i a b. (Pred_Not_Eq( a, b ) @ #i) ⇒ (¬(a = b))"
  // safety formula

restriction single_session:
  "∀ #i #j. ((Init( ) @ #i) ∧ (Init( ) @ #j)) ⇒ (#i = #j)"
  // safety formula

restriction Progress__to_1:
  "∀ prog_ #t.
    (ProgressFrom_( prog_ ) @ #t) ⇒ (∃ #t.1. ProgressTo_1( prog_ ) @ #t.1)"

restriction Progress_11_to_111_or_1121:
  "∀ prog_11 #t.
    (ProgressFrom_11( prog_11 ) @ #t) ⇒
    ((∃ #t.1. ProgressTo_111( prog_11 ) @ #t.1) ∨
     (∃ #t.1. ProgressTo_1121( prog_11 ) @ #t.1))"

restriction Progress_1111_to_11111:
  "∀ prog_1111 #t.
    (ProgressFrom_1111( prog_1111 ) @ #t) ⇒
    (∃ #t.1. ProgressTo_11111( prog_1111 ) @ #t.1)"

restriction progressInit:
  "∃ #t. Init( ) @ #t"

/* All wellformedness checks were successful. */


end
#end_spthy

#tamarin_dylean mini6.deep as mini6.Replay
