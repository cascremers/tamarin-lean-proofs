-- The theory of `examples/sapic/fast/feature-progress/mini5.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `mini5.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory mini5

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

lemma C_possible:
  exists-trace "∃ #t. C( ) @ #t"
/*
guarded formula characterizing all satisfying traces:
"∃ #t. (C( ) @ #t)"
*/
by sorry

// process: new s.1;
rule (modulo E) MessageIDRule[color=#ffffff,
                              issapicrule, role='Process']:
   [ Fr( ~mid_ ) ] --> [ MID_Receiver( ~mid_ ), MID_Sender( ~mid_ ) ]

// process: 0
rule (modulo E) insertsHELLO_0_11[color=#ffffff,
                                  issapicrule, role='Process']:
   [ State_11( ~prog_, s.1 ) ]
  --[ ProgressTo_111( ~prog_ ), Insert( s.1, 'HELLO' ) ]->
   [ ]

// process: |
rule (modulo E) Init[color=#ffffff, issapicrule,
                     role='Process']:
   [ Fr( ~prog_ ), Fr( s.1 ) ]
  --[ ProgressFrom_( ~prog_ ), Init( ) ]->
   [ State_11( ~prog_, s.1 ), State_12( ~prog_, s.1 ) ]

// process: lookup s.1 as x.1
rule (modulo E) lookupsasx_0_12[color=#ffffff, no_derivcheck, issapicrule, role='Process']:
   [ State_12( ~prog_, s.1 ) ]
  --[ IsIn( s.1, x.1 ) ]->
   [ State_121( ~prog_, s.1, x.1 ) ]

// process: if x.1='HELLO'
rule (modulo E) ifxHELLO_0_121[color=#ffffff,
                               issapicrule, role='Process']:
   [ State_121( ~prog_, s.1, x.1 ) ]
  --[ Pred_Eq( x.1, 'HELLO' ) ]->
   [ State_1211( ~prog_, s.1, x.1 ) ]

// process: 0
rule (modulo E) eventA_0_1211[color=#ffffff, issapicrule,
                              role='Process']:
   [ State_1211( ~prog_, s.1, x.1 ) ]
  --[ ProgressTo_12111( ~prog_ ), A( ) ]->
   [ ]

// process: if x.1='HELLO'
rule (modulo E) ifxHELLO_1_121[color=#ffffff,
                               issapicrule, role='Process']:
   [ State_121( ~prog_, s.1, x.1 ) ]
  --[ Pred_Not_Eq( x.1, 'HELLO' ) ]->
   [ State_1212( ~prog_, s.1, x.1 ) ]

// process: 0
rule (modulo E) eventB_0_1212[color=#ffffff, issapicrule,
                              role='Process']:
   [ State_1212( ~prog_, s.1, x.1 ) ]
  --[ ProgressTo_12121( ~prog_ ), B( ) ]->
   [ ]

// process: lookup s.1 as x.1
rule (modulo E) lookupsasx_1_12[color=#ffffff, no_derivcheck, issapicrule, role='Process']:
   [ State_12( ~prog_, s.1 ) ]
  --[ IsNotSet( s.1 ) ]->
   [ State_122( ~prog_, s.1 ) ]

// process: 0
rule (modulo E) eventC_0_122[color=#ffffff, issapicrule,
                             role='Process']:
   [ State_122( ~prog_, s.1 ) ] --[ ProgressTo_1221( ~prog_ ), C( ) ]-> [ ]

restriction set_in:
  "∀ x y #t3.
    (IsIn( x, y ) @ #t3) ⇒
    (∃ #t2.
      ((Insert( x, y ) @ #t2) ∧ (#t2 < #t3)) ∧
      (∀ #t1 yp.
        (Insert( x, yp ) @ #t1) ⇒ (((#t1 < #t2) ∨ (#t1 = #t2)) ∨ (#t3 < #t1))))"

restriction set_notin:
  "∀ x #t3.
    (IsNotSet( x ) @ #t3) ⇒ (∀ #t1 y. (Insert( x, y ) @ #t1) ⇒ (#t3 < #t1))"
  // safety formula

restriction predicate_eq:
  "∀ #i a b. (Pred_Eq( a, b ) @ #i) ⇒ (a = b)"
  // safety formula

restriction predicate_not_eq:
  "∀ #i a b. (Pred_Not_Eq( a, b ) @ #i) ⇒ (¬(a = b))"
  // safety formula

restriction single_session:
  "∀ #i #j. ((Init( ) @ #i) ∧ (Init( ) @ #j)) ⇒ (#i = #j)"
  // safety formula

restriction Progress__to_111:
  "∀ prog_ #t.
    (ProgressFrom_( prog_ ) @ #t) ⇒ (∃ #t.1. ProgressTo_111( prog_ ) @ #t.1)"

restriction Progress__to_12111_or_12121_or_1221:
  "∀ prog_ #t.
    (ProgressFrom_( prog_ ) @ #t) ⇒
    ((∃ #t.1. ProgressTo_12111( prog_ ) @ #t.1) ∨
     ((∃ #t.1. ProgressTo_12121( prog_ ) @ #t.1) ∨
      (∃ #t.1. ProgressTo_1221( prog_ ) @ #t.1)))"

restriction progressInit:
  "∃ #t. Init( ) @ #t"

/* All wellformedness checks were successful. */


end
#end_spthy

#tamarin_dylean mini5.deep as mini5.Replay
