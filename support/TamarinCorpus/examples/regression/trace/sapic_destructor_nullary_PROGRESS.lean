-- The theory of `examples/regression/trace/sapic-destructor-nullary+PROGRESS.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `sapic-destructor-nullary+PROGRESS.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true
set_option tamarin.flags "PROGRESS"
set_option tamarin.namespaceSuffix "_PROGRESS"

theory SapicDestructorNullary

begin

// Function signature and definition of the equational theory E

functions: absent/0 [destructor], c/1, d/0 [destructor], fst/1, ok/0,
           pair/2, snd/1
equations: d = ok, fst(<x.1, x.2>) = x.1, snd(<x.1, x.2>) = x.2

heuristic: p

lemma seen:
  exists-trace "∃ #i. Seen( ok ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ #i. (Seen( ok ) @ #i)"
*/
by sorry

lemma nested:
  exists-trace "∃ #i. Nested( c(ok) ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ #i. (Nested( c(ok) ) @ #i)"
*/
by sorry

lemma missing:
  exists-trace "∃ #i. Missing( ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ #i. (Missing( ) @ #i)"
*/
by sorry

lemma mismatch:
  exists-trace "∃ #i. Mismatch( ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ #i. (Mismatch( ) @ #i)"
*/
by sorry

lemma no_wrong:
  all-traces "∀ #i. (Wrong( ) @ #i) ⇒ (⊥)"
/*
guarded formula characterizing all counter-examples:
"∃ #i. (Wrong( ) @ #i)"
*/
by sorry

// process: let y.1=d
rule (modulo E) letyd_1_111[color=#ffffff,
                            no_derivcheck, issapicrule, role='Process']:
   [ Let_1111( 'unit', ~prog_ ) ] --> [ Let_11101( ok, ~prog_ ) ]

// process: let y.1=d
rule (modulo E) letyd_3_111[color=#ffffff,
                            issapicrule, role='Process']:
   [ Let_11101( y.1, ~prog_ ) ] --> [ State_1111( ~prog_, y.1 ) ]

// process: 0
rule (modulo E) eventSeeny_0_1111[color=#ffffff,
                                  issapicrule, role='Process']:
   [ State_1111( ~prog_, y.1 ) ]
  --[ ProgressTo_11111( ~prog_ ), Seen( y.1 ) ]->
   [ ]

restriction Restr_letyd_2_111_1:
  "∀ #NOW. (Restr_letyd_2_111_1( ) @ #NOW) ⇒ (('unit' = 'unit') ⇒ (⊥))"
  // safety formula

// process: let y.1=d
rule (modulo E) letyd_2_111[color=#ffffff,
                            no_derivcheck, issapicrule, role='Process']:
   [ Let_1111( 'unit', ~prog_ ) ]
  --[ Restr_letyd_2_111_1( ) ]->
   [ State_1112( ~prog_ ) ]

restriction Restr_letyd_4_111_1:
  "∀ x #NOW. (Restr_letyd_4_111_1( x ) @ #NOW) ⇒ (∀ y. (y = x) ⇒ (⊥))"
  // safety formula

// process: let y.1=d
rule (modulo E) letyd_4_111[color=#ffffff,
                            issapicrule, role='Process']:
   [ Let_11101( destructor.6, ~prog_ ) ]
  --[ Restr_letyd_4_111_1( destructor.6 ) ]->
   [ State_1112( ~prog_ ) ]

// process: 0
rule (modulo E) eventWrong_0_1112[color=#ffffff,
                                  issapicrule, role='Process']:
   [ State_1112( ~prog_ ) ] --[ ProgressTo_11121( ~prog_ ), Wrong( ) ]-> [ ]

// process: let y.2=c(d)
rule (modulo E) letycd_0_112[color=#ffffff,
                             issapicrule, role='Process']:
   [ State_112( ~prog_ ) ] --> [ Let_1121( 'unit', ~prog_ ) ]

// process: let y.2=c(d)
rule (modulo E) letycd_1_112[color=#ffffff,
                             no_derivcheck, issapicrule, role='Process']:
   [ Let_1121( 'unit', ~prog_ ) ] --> [ Let_11201( ok, ~prog_ ) ]

// process: let y.2=c(d)
rule (modulo E) letycd_3_112[color=#ffffff,
                             issapicrule, role='Process']:
   [ Let_11201( destructor.7, ~prog_ ) ]
  -->
   [ Let_11202( c(destructor.7), ~prog_, destructor.7 ) ]

// process: let y.2=c(d)
rule (modulo E) letycd_5_112[color=#ffffff,
                             issapicrule, role='Process']:
   [ Let_11202( y.2, ~prog_, destructor.7 ) ]
  -->
   [ State_1121( ~prog_, y.2 ) ]

// process: 0
rule (modulo E) eventNestedy_0_1121[color=#ffffff,
                                    issapicrule, role='Process']:
   [ State_1121( ~prog_, y.2 ) ]
  --[ ProgressTo_11211( ~prog_ ), Nested( y.2 ) ]->
   [ ]

restriction Restr_letycd_2_112_1:
  "∀ #NOW. (Restr_letycd_2_112_1( ) @ #NOW) ⇒ (('unit' = 'unit') ⇒ (⊥))"
  // safety formula

// process: let y.2=c(d)
rule (modulo E) letycd_2_112[color=#ffffff,
                             no_derivcheck, issapicrule, role='Process']:
   [ Let_1121( 'unit', ~prog_ ) ]
  --[ Restr_letycd_2_112_1( ) ]->
   [ State_1122( ~prog_ ) ]

restriction Restr_letycd_4_112_1:
  "∀ x #NOW.
    (Restr_letycd_4_112_1( x ) @ #NOW) ⇒
    (∀ destructor. (destructor = x) ⇒ (⊥))"
  // safety formula

// process: let y.2=c(d)
rule (modulo E) letycd_4_112[color=#ffffff,
                             issapicrule, role='Process']:
   [ Let_11201( destructor.8, ~prog_ ) ]
  --[ Restr_letycd_4_112_1( destructor.8 ) ]->
   [ State_1122( ~prog_ ) ]

restriction Restr_letycd_6_112_1:
  "∀ x #NOW. (Restr_letycd_6_112_1( x ) @ #NOW) ⇒ (∀ y. (y = x) ⇒ (⊥))"
  // safety formula

// process: let y.2=c(d)
rule (modulo E) letycd_6_112[color=#ffffff,
                             issapicrule, role='Process']:
   [ Let_11202( c(destructor.7), ~prog_, destructor.7 ) ]
  --[ Restr_letycd_6_112_1( c(destructor.7) ) ]->
   [ State_1122( ~prog_ ) ]

// process: 0
rule (modulo E) eventWrong_0_1122[color=#ffffff,
                                  issapicrule, role='Process']:
   [ State_1122( ~prog_ ) ] --[ ProgressTo_11221( ~prog_ ), Wrong( ) ]-> [ ]

// process: 0
rule (modulo E) eventMissing_0_12[color=#ffffff,
                                  issapicrule, role='Process']:
   [ State_12( ~prog_ ) ] --[ ProgressTo_121( ~prog_ ), Missing( ) ]-> [ ]

// process: let y.1=d
rule (modulo E) Init[color=#ffffff, issapicrule,
                     role='Process']:
   [ Fr( ~prog_ ) ]
  --[ ProgressFrom_( ~prog_ ), Init( ) ]->
   [
   Let_1111( 'unit', ~prog_ ), State_112( ~prog_ ), State_12( ~prog_ ),
   State_2( ~prog_ )
   ]

// process: let 'a'=d
rule (modulo E) letad_0_2[color=#ffffff,
                          issapicrule, role='Process']:
   [ State_2( ~prog_ ) ] --> [ Let_21( 'unit', ~prog_ ) ]

// process: let 'a'=d
rule (modulo E) letad_1_2[color=#ffffff,
                          no_derivcheck, issapicrule, role='Process']:
   [ Let_21( 'unit', ~prog_ ) ] --> [ Let_201( ok, ~prog_ ) ]

// process: let 'a'=d
rule (modulo E) letad_3_2[color=#ffffff,
                          issapicrule, role='Process']:
   [ Let_201( 'a', ~prog_ ) ] --> [ State_21( ~prog_ ) ]

// process: 0
rule (modulo E) eventWrong_0_21[color=#ffffff, issapicrule,
                                role='Process']:
   [ State_21( ~prog_ ) ] --[ ProgressTo_211( ~prog_ ), Wrong( ) ]-> [ ]

restriction Restr_letad_2_2_1:
  "∀ #NOW. (Restr_letad_2_2_1( ) @ #NOW) ⇒ (('unit' = 'unit') ⇒ (⊥))"
  // safety formula

// process: let 'a'=d
rule (modulo E) letad_2_2[color=#ffffff,
                          no_derivcheck, issapicrule, role='Process']:
   [ Let_21( 'unit', ~prog_ ) ]
  --[ Restr_letad_2_2_1( ) ]->
   [ State_22( ~prog_ ) ]

restriction Restr_letad_4_2_1:
  "∀ x #NOW. (Restr_letad_4_2_1( x ) @ #NOW) ⇒ (('a' = x) ⇒ (⊥))"
  // safety formula

// process: let 'a'=d
rule (modulo E) letad_4_2[color=#ffffff,
                          issapicrule, role='Process']:
   [ Let_201( destructor.9, ~prog_ ) ]
  --[ Restr_letad_4_2_1( destructor.9 ) ]->
   [ State_22( ~prog_ ) ]

// process: 0
rule (modulo E) eventMismatch_0_22[color=#ffffff,
                                   issapicrule, role='Process']:
   [ State_22( ~prog_ ) ] --[ ProgressTo_221( ~prog_ ), Mismatch( ) ]-> [ ]

restriction single_session:
  "∀ #i #j. ((Init( ) @ #i) ∧ (Init( ) @ #j)) ⇒ (#i = #j)"
  // safety formula

restriction Progress__to_11111_or_11121:
  "∀ prog_ #t.
    (ProgressFrom_( prog_ ) @ #t) ⇒
    ((∃ #t.1. ProgressTo_11111( prog_ ) @ #t.1) ∨
     (∃ #t.1. ProgressTo_11121( prog_ ) @ #t.1))"

restriction Progress__to_11211_or_11221:
  "∀ prog_ #t.
    (ProgressFrom_( prog_ ) @ #t) ⇒
    ((∃ #t.1. ProgressTo_11211( prog_ ) @ #t.1) ∨
     (∃ #t.1. ProgressTo_11221( prog_ ) @ #t.1))"

restriction Progress__to_121:
  "∀ prog_ #t.
    (ProgressFrom_( prog_ ) @ #t) ⇒ (∃ #t.1. ProgressTo_121( prog_ ) @ #t.1)"

restriction Progress__to_211_or_221:
  "∀ prog_ #t.
    (ProgressFrom_( prog_ ) @ #t) ⇒
    ((∃ #t.1. ProgressTo_211( prog_ ) @ #t.1) ∨
     (∃ #t.1. ProgressTo_221( prog_ ) @ #t.1))"

restriction progressInit:
  "∃ #t. Init( ) @ #t"

/* All wellformedness checks were successful. */


end
#end_spthy

#tamarin_dylean SapicDestructorNullary_PROGRESS.deep as SapicDestructorNullary_PROGRESS.Replay
