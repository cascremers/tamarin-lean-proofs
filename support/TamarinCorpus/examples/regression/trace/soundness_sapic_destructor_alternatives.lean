-- The theory of `examples/regression/trace/soundness-sapic-destructor-alternatives.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `soundness-sapic-destructor-alternatives.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory SoundnessSapicDestructorAlternatives

begin

// Function signature and definition of the equational theory E

functions: c1/1, c2/1, d/1 [destructor], fst/1, pair/2, snd/1
equations:
    d(c1(x)) = x,
    d(c2(x)) = x,
    fst(<x.1, x.2>) = x.1,
    snd(<x.1, x.2>) = x.2

heuristic: p

lemma success1:
  exists-trace "∃ x #i. Success1( x ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ x #i. (Success1( x ) @ #i)"
*/
by sorry

lemma success2:
  exists-trace "∃ x #i. Success2( x ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ x #i. (Success2( x ) @ #i)"
*/
by sorry

lemma invalid_fails:
  exists-trace "∃ #i. InvalidFailure( ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ #i. (InvalidFailure( ) @ #i)"
*/
by sorry

lemma no_failure1:
  all-traces "∀ #i. (Failure1( ) @ #i) ⇒ (⊥)"
/*
guarded formula characterizing all counter-examples:
"∃ #i. (Failure1( ) @ #i)"
*/
by sorry

lemma no_failure2:
  all-traces "∀ #i. (Failure2( ) @ #i) ⇒ (⊥)"
/*
guarded formula characterizing all counter-examples:
"∃ #i. (Failure2( ) @ #i)"
*/
by sorry

lemma no_invalid_success:
  all-traces "∀ x #i. (InvalidSuccess( x ) @ #i) ⇒ (⊥)"
/*
guarded formula characterizing all counter-examples:
"∃ x #i. (InvalidSuccess( x ) @ #i)"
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

// process: P1();
rule (modulo E) P_0_11[color=#ffffff, issapicrule,
                       role='Process']:
   [ State_11( ) ] --> [ State_111( ) ]

// process: new s.1;
rule (modulo E) news_0_111[color=#484080,
                           issapicrule, role='P1']:
   [ State_111( ), Fr( s.1 ) ] --> [ State_1111( s.1 ) ]

// process: let x.1=d(c1(s.1))
rule (modulo E) letxdcs_0_1111[color=#484080, issapicrule, role='P1']:
   [ State_1111( s.1 ) ] --> [ Let_11111( c1(s.1), s.1 ) ]

// process: let x.1=d(c1(s.1))
rule (modulo E) letxdcs_1_1111[color=#484080, no_derivcheck, issapicrule, role='P1']:
   [ Let_11111( c1(x.3), s.1 ) ] --> [ Let_111101( x.3, s.1 ) ]

// process: let x.1=d(c1(s.1))
rule (modulo E) letxdcs_2_1111[color=#484080, no_derivcheck, issapicrule, role='P1']:
   [ Let_11111( c2(x.3), s.1 ) ] --> [ Let_111101( x.3, s.1 ) ]

restriction Restr_letxdcs_3_1111_1:
  "∀ x #NOW.
    (Restr_letxdcs_3_1111_1( x ) @ #NOW) ⇒ (∀ x.1. (c1(x.1) = x) ⇒ (⊥))"
  // safety formula

restriction Restr_letxdcs_3_1111_2:
  "∀ x #NOW.
    (Restr_letxdcs_3_1111_2( x ) @ #NOW) ⇒ (∀ x.1. (c2(x.1) = x) ⇒ (⊥))"
  // safety formula

// process: let x.1=d(c1(s.1))
rule (modulo E) letxdcs_3_1111[color=#484080, issapicrule, role='P1']:
   [ Let_11111( c1(s.1), s.1 ) ]
  --[ Restr_letxdcs_3_1111_1( c1(s.1) ), Restr_letxdcs_3_1111_2( c1(s.1) )
  ]->
   [ State_11112( s.1 ) ]

// process: let x.1=d(c1(s.1))
rule (modulo E) letxdcs_4_1111[color=#484080, issapicrule, role='P1']:
   [ Let_111101( x.1, s.1 ) ] --> [ State_11111( s.1, x.1 ) ]

restriction Restr_letxdcs_5_1111_1:
  "∀ x #NOW.
    (Restr_letxdcs_5_1111_1( x ) @ #NOW) ⇒ (∀ x.1. (x.1 = x) ⇒ (⊥))"
  // safety formula

// process: let x.1=d(c1(s.1))
rule (modulo E) letxdcs_5_1111[color=#484080, issapicrule, role='P1']:
   [ Let_111101( destructor.5, s.1 ) ]
  --[ Restr_letxdcs_5_1111_1( destructor.5 ) ]->
   [ State_11112( s.1 ) ]

// process: event Success1( x.1 );
rule (modulo E) eventSuccessx_0_11111[color=#484080, issapicrule, role='P1']:
   [ State_11111( s.1, x.1 ) ]
  --[ Success1( x.1 ) ]->
   [ State_111111( s.1, x.1 ) ]

// process: 0
rule (modulo E) p_0_111111[color=#484080, issapicrule,
                           role='P1']:
   [ State_111111( s.1, x.1 ) ] --> [ ]

// process: event Failure1( );
rule (modulo E) eventFailure_0_11112[color=#484080, issapicrule, role='P1']:
   [ State_11112( s.1 ) ] --[ Failure1( ) ]-> [ State_111121( s.1 ) ]

// process: 0
rule (modulo E) p_0_111121[color=#484080, issapicrule,
                           role='P1']:
   [ State_111121( s.1 ) ] --> [ ]

// process: P2();
rule (modulo E) P_0_12[color=#ffffff, issapicrule,
                       role='Process']:
   [ State_12( ) ] --> [ State_121( ) ]

// process: new s.2;
rule (modulo E) news_0_121[color=#805040,
                           issapicrule, role='P2']:
   [ State_121( ), Fr( s.2 ) ] --> [ State_1211( s.2 ) ]

// process: let y.1=d(c2(s.2))
rule (modulo E) letydcs_0_1211[color=#805040, issapicrule, role='P2']:
   [ State_1211( s.2 ) ] --> [ Let_12111( c2(s.2), s.2 ) ]

// process: let y.1=d(c2(s.2))
rule (modulo E) letydcs_1_1211[color=#805040, no_derivcheck, issapicrule, role='P2']:
   [ Let_12111( c1(x.3), s.2 ) ] --> [ Let_121101( x.3, s.2 ) ]

// process: let y.1=d(c2(s.2))
rule (modulo E) letydcs_2_1211[color=#805040, no_derivcheck, issapicrule, role='P2']:
   [ Let_12111( c2(x.3), s.2 ) ] --> [ Let_121101( x.3, s.2 ) ]

restriction Restr_letydcs_3_1211_1:
  "∀ x #NOW.
    (Restr_letydcs_3_1211_1( x ) @ #NOW) ⇒ (∀ x.1. (c1(x.1) = x) ⇒ (⊥))"
  // safety formula

restriction Restr_letydcs_3_1211_2:
  "∀ x #NOW.
    (Restr_letydcs_3_1211_2( x ) @ #NOW) ⇒ (∀ x.1. (c2(x.1) = x) ⇒ (⊥))"
  // safety formula

// process: let y.1=d(c2(s.2))
rule (modulo E) letydcs_3_1211[color=#805040, issapicrule, role='P2']:
   [ Let_12111( c2(s.2), s.2 ) ]
  --[ Restr_letydcs_3_1211_1( c2(s.2) ), Restr_letydcs_3_1211_2( c2(s.2) )
  ]->
   [ State_12112( s.2 ) ]

// process: let y.1=d(c2(s.2))
rule (modulo E) letydcs_4_1211[color=#805040, issapicrule, role='P2']:
   [ Let_121101( y.1, s.2 ) ] --> [ State_12111( y.1, s.2 ) ]

restriction Restr_letydcs_5_1211_1:
  "∀ x #NOW. (Restr_letydcs_5_1211_1( x ) @ #NOW) ⇒ (∀ y. (y = x) ⇒ (⊥))"
  // safety formula

// process: let y.1=d(c2(s.2))
rule (modulo E) letydcs_5_1211[color=#805040, issapicrule, role='P2']:
   [ Let_121101( destructor.6, s.2 ) ]
  --[ Restr_letydcs_5_1211_1( destructor.6 ) ]->
   [ State_12112( s.2 ) ]

// process: event Success2( y.1 );
rule (modulo E) eventSuccessy_0_12111[color=#805040, issapicrule, role='P2']:
   [ State_12111( y.1, s.2 ) ]
  --[ Success2( y.1 ) ]->
   [ State_121111( y.1, s.2 ) ]

// process: 0
rule (modulo E) p_0_121111[color=#805040, issapicrule,
                           role='P2']:
   [ State_121111( y.1, s.2 ) ] --> [ ]

// process: event Failure2( );
rule (modulo E) eventFailure_0_12112[color=#805040, issapicrule, role='P2']:
   [ State_12112( s.2 ) ] --[ Failure2( ) ]-> [ State_121121( s.2 ) ]

// process: 0
rule (modulo E) p_0_121121[color=#805040, issapicrule,
                           role='P2']:
   [ State_121121( s.2 ) ] --> [ ]

// process: PI();
rule (modulo E) PI_0_2[color=#ffffff, issapicrule,
                       role='Process']:
   [ State_2( ) ] --> [ State_21( ) ]

// process: let z.1=d('invalid')
rule (modulo E) letzdinvalid_0_21[color=#804040, issapicrule, role='PI']:
   [ State_21( ) ] --> [ Let_211( 'invalid' ) ]

// process: let z.1=d('invalid')
rule (modulo E) letzdinvalid_1_21[color=#804040, no_derivcheck, issapicrule, role='PI']:
   [ Let_211( c1(x.3) ) ] --> [ Let_2101( x.3 ) ]

// process: let z.1=d('invalid')
rule (modulo E) letzdinvalid_2_21[color=#804040, no_derivcheck, issapicrule, role='PI']:
   [ Let_211( c2(x.3) ) ] --> [ Let_2101( x.3 ) ]

restriction Restr_letzdinvalid_3_21_1:
  "∀ #NOW.
    (Restr_letzdinvalid_3_21_1( ) @ #NOW) ⇒ (∀ x. (c1(x) = 'invalid') ⇒ (⊥))"
  // safety formula

restriction Restr_letzdinvalid_3_21_2:
  "∀ #NOW.
    (Restr_letzdinvalid_3_21_2( ) @ #NOW) ⇒ (∀ x. (c2(x) = 'invalid') ⇒ (⊥))"
  // safety formula

// process: let z.1=d('invalid')
rule (modulo E) letzdinvalid_3_21[color=#804040, issapicrule, role='PI']:
   [ Let_211( 'invalid' ) ]
  --[ Restr_letzdinvalid_3_21_1( ), Restr_letzdinvalid_3_21_2( ) ]->
   [ State_212( ) ]

// process: let z.1=d('invalid')
rule (modulo E) letzdinvalid_4_21[color=#804040, issapicrule, role='PI']:
   [ Let_2101( z.1 ) ] --> [ State_211( z.1 ) ]

restriction Restr_letzdinvalid_5_21_1:
  "∀ x #NOW.
    (Restr_letzdinvalid_5_21_1( x ) @ #NOW) ⇒ (∀ z. (z = x) ⇒ (⊥))"
  // safety formula

// process: let z.1=d('invalid')
rule (modulo E) letzdinvalid_5_21[color=#804040, issapicrule, role='PI']:
   [ Let_2101( destructor.7 ) ]
  --[ Restr_letzdinvalid_5_21_1( destructor.7 ) ]->
   [ State_212( ) ]

// process: event InvalidSuccess( z.1 );
rule (modulo E) eventInvalidSuccessz_0_211[color=#804040, issapicrule, role='PI']:
   [ State_211( z.1 ) ] --[ InvalidSuccess( z.1 ) ]-> [ State_2111( z.1 ) ]

// process: 0
rule (modulo E) p_0_2111[color=#804040, issapicrule,
                         role='PI']:
   [ State_2111( z.1 ) ] --> [ ]

// process: event InvalidFailure( );
rule (modulo E) eventInvalidFailure_0_212[color=#804040, issapicrule, role='PI']:
   [ State_212( ) ] --[ InvalidFailure( ) ]-> [ State_2121( ) ]

// process: 0
rule (modulo E) p_0_2121[color=#804040, issapicrule,
                         role='PI']:
   [ State_2121( ) ] --> [ ]

restriction single_session:
  "∀ #i #j. ((Init( ) @ #i) ∧ (Init( ) @ #j)) ⇒ (#i = #j)"
  // safety formula

/* All wellformedness checks were successful. */


end
#end_spthy

#tamarin_dylean SoundnessSapicDestructorAlternatives.deep as SoundnessSapicDestructorAlternatives.Replay
