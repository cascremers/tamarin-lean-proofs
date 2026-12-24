-- The theory of `examples/regression/trace/sapic-destructor-nullary.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `sapic-destructor-nullary.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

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

// process: |
rule (modulo E) Init[color=#ffffff, issapicrule,
                     role='Process']:
   [ ] --[ Init( ) ]-> [ State_( ) ]

// process: |
rule (modulo E) p_0_[color=#ffffff, issapicrule,
                     role='Process']:
   [ State_( ) ] --> [ State_1( ), State_2( ) ]

// process: |
rule (modulo E) p_0_1[color=#ffffff, issapicrule,
                      role='Process']:
   [ State_1( ) ] --> [ State_11( ), State_12( ) ]

// process: |
rule (modulo E) p_0_11[color=#ffffff, issapicrule,
                       role='Process']:
   [ State_11( ) ] --> [ State_111( ), State_112( ) ]

// process: let y.1=d
rule (modulo E) letyd_0_111[color=#ffffff,
                            issapicrule, role='Process']:
   [ State_111( ) ] --> [ Let_1111( 'unit' ) ]

// process: let y.1=d
rule (modulo E) letyd_1_111[color=#ffffff,
                            no_derivcheck, issapicrule, role='Process']:
   [ Let_1111( 'unit' ) ] --> [ Let_11101( ok ) ]

restriction Restr_letyd_2_111_1:
  "∀ #NOW. (Restr_letyd_2_111_1( ) @ #NOW) ⇒ (('unit' = 'unit') ⇒ (⊥))"
  // safety formula

// process: let y.1=d
rule (modulo E) letyd_2_111[color=#ffffff,
                            no_derivcheck, issapicrule, role='Process']:
   [ Let_1111( 'unit' ) ] --[ Restr_letyd_2_111_1( ) ]-> [ State_1112( ) ]

// process: let y.1=d
rule (modulo E) letyd_3_111[color=#ffffff,
                            issapicrule, role='Process']:
   [ Let_11101( y.1 ) ] --> [ State_1111( y.1 ) ]

restriction Restr_letyd_4_111_1:
  "∀ x #NOW. (Restr_letyd_4_111_1( x ) @ #NOW) ⇒ (∀ y. (y = x) ⇒ (⊥))"
  // safety formula

// process: let y.1=d
rule (modulo E) letyd_4_111[color=#ffffff,
                            issapicrule, role='Process']:
   [ Let_11101( destructor.6 ) ]
  --[ Restr_letyd_4_111_1( destructor.6 ) ]->
   [ State_1112( ) ]

// process: event Seen( y.1 );
rule (modulo E) eventSeeny_0_1111[color=#ffffff, issapicrule, role='Process']:
   [ State_1111( y.1 ) ] --[ Seen( y.1 ) ]-> [ State_11111( y.1 ) ]

// process: 0
rule (modulo E) p_0_11111[color=#ffffff, issapicrule,
                          role='Process']:
   [ State_11111( y.1 ) ] --> [ ]

// process: event Wrong( );
rule (modulo E) eventWrong_0_1112[color=#ffffff, issapicrule, role='Process']:
   [ State_1112( ) ] --[ Wrong( ) ]-> [ State_11121( ) ]

// process: 0
rule (modulo E) p_0_11121[color=#ffffff, issapicrule,
                          role='Process']:
   [ State_11121( ) ] --> [ ]

// process: let y.2=c(d)
rule (modulo E) letycd_0_112[color=#ffffff,
                             issapicrule, role='Process']:
   [ State_112( ) ] --> [ Let_1121( 'unit' ) ]

// process: let y.2=c(d)
rule (modulo E) letycd_1_112[color=#ffffff,
                             no_derivcheck, issapicrule, role='Process']:
   [ Let_1121( 'unit' ) ] --> [ Let_11201( ok ) ]

restriction Restr_letycd_2_112_1:
  "∀ #NOW. (Restr_letycd_2_112_1( ) @ #NOW) ⇒ (('unit' = 'unit') ⇒ (⊥))"
  // safety formula

// process: let y.2=c(d)
rule (modulo E) letycd_2_112[color=#ffffff,
                             no_derivcheck, issapicrule, role='Process']:
   [ Let_1121( 'unit' ) ] --[ Restr_letycd_2_112_1( ) ]-> [ State_1122( ) ]

// process: let y.2=c(d)
rule (modulo E) letycd_3_112[color=#ffffff,
                             issapicrule, role='Process']:
   [ Let_11201( destructor.7 ) ]
  -->
   [ Let_11202( c(destructor.7), destructor.7 ) ]

restriction Restr_letycd_4_112_1:
  "∀ x #NOW.
    (Restr_letycd_4_112_1( x ) @ #NOW) ⇒
    (∀ destructor. (destructor = x) ⇒ (⊥))"
  // safety formula

// process: let y.2=c(d)
rule (modulo E) letycd_4_112[color=#ffffff,
                             issapicrule, role='Process']:
   [ Let_11201( destructor.8 ) ]
  --[ Restr_letycd_4_112_1( destructor.8 ) ]->
   [ State_1122( ) ]

// process: let y.2=c(d)
rule (modulo E) letycd_5_112[color=#ffffff,
                             issapicrule, role='Process']:
   [ Let_11202( y.2, destructor.7 ) ] --> [ State_1121( y.2 ) ]

restriction Restr_letycd_6_112_1:
  "∀ x #NOW. (Restr_letycd_6_112_1( x ) @ #NOW) ⇒ (∀ y. (y = x) ⇒ (⊥))"
  // safety formula

// process: let y.2=c(d)
rule (modulo E) letycd_6_112[color=#ffffff,
                             issapicrule, role='Process']:
   [ Let_11202( c(destructor.7), destructor.7 ) ]
  --[ Restr_letycd_6_112_1( c(destructor.7) ) ]->
   [ State_1122( ) ]

// process: event Nested( y.2 );
rule (modulo E) eventNestedy_0_1121[color=#ffffff, issapicrule, role='Process']:
   [ State_1121( y.2 ) ] --[ Nested( y.2 ) ]-> [ State_11211( y.2 ) ]

// process: 0
rule (modulo E) p_0_11211[color=#ffffff, issapicrule,
                          role='Process']:
   [ State_11211( y.2 ) ] --> [ ]

// process: event Wrong( );
rule (modulo E) eventWrong_0_1122[color=#ffffff, issapicrule, role='Process']:
   [ State_1122( ) ] --[ Wrong( ) ]-> [ State_11221( ) ]

// process: 0
rule (modulo E) p_0_11221[color=#ffffff, issapicrule,
                          role='Process']:
   [ State_11221( ) ] --> [ ]

// process: event Missing( );
rule (modulo E) eventMissing_0_12[color=#ffffff, issapicrule, role='Process']:
   [ State_12( ) ] --[ Missing( ) ]-> [ State_121( ) ]

// process: 0
rule (modulo E) p_0_121[color=#ffffff, issapicrule,
                        role='Process']:
   [ State_121( ) ] --> [ ]

// process: let 'a'=d
rule (modulo E) letad_0_2[color=#ffffff,
                          issapicrule, role='Process']:
   [ State_2( ) ] --> [ Let_21( 'unit' ) ]

// process: let 'a'=d
rule (modulo E) letad_1_2[color=#ffffff,
                          no_derivcheck, issapicrule, role='Process']:
   [ Let_21( 'unit' ) ] --> [ Let_201( ok ) ]

restriction Restr_letad_2_2_1:
  "∀ #NOW. (Restr_letad_2_2_1( ) @ #NOW) ⇒ (('unit' = 'unit') ⇒ (⊥))"
  // safety formula

// process: let 'a'=d
rule (modulo E) letad_2_2[color=#ffffff,
                          no_derivcheck, issapicrule, role='Process']:
   [ Let_21( 'unit' ) ] --[ Restr_letad_2_2_1( ) ]-> [ State_22( ) ]

// process: let 'a'=d
rule (modulo E) letad_3_2[color=#ffffff,
                          issapicrule, role='Process']:
   [ Let_201( 'a' ) ] --> [ State_21( ) ]

restriction Restr_letad_4_2_1:
  "∀ x #NOW. (Restr_letad_4_2_1( x ) @ #NOW) ⇒ (('a' = x) ⇒ (⊥))"
  // safety formula

// process: let 'a'=d
rule (modulo E) letad_4_2[color=#ffffff,
                          issapicrule, role='Process']:
   [ Let_201( destructor.9 ) ]
  --[ Restr_letad_4_2_1( destructor.9 ) ]->
   [ State_22( ) ]

// process: event Wrong( );
rule (modulo E) eventWrong_0_21[color=#ffffff,
                                issapicrule, role='Process']:
   [ State_21( ) ] --[ Wrong( ) ]-> [ State_211( ) ]

// process: 0
rule (modulo E) p_0_211[color=#ffffff, issapicrule,
                        role='Process']:
   [ State_211( ) ] --> [ ]

// process: event Mismatch( );
rule (modulo E) eventMismatch_0_22[color=#ffffff, issapicrule, role='Process']:
   [ State_22( ) ] --[ Mismatch( ) ]-> [ State_221( ) ]

// process: 0
rule (modulo E) p_0_221[color=#ffffff, issapicrule,
                        role='Process']:
   [ State_221( ) ] --> [ ]

restriction single_session:
  "∀ #i #j. ((Init( ) @ #i) ∧ (Init( ) @ #j)) ⇒ (#i = #j)"
  // safety formula

/* All wellformedness checks were successful. */


end
#end_spthy

#tamarin_dylean SapicDestructorNullary.deep as SapicDestructorNullary.Replay
