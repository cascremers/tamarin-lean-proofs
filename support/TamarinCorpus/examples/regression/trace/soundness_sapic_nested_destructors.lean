-- The theory of `examples/regression/trace/soundness-sapic-nested-destructors.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `soundness-sapic-nested-destructors.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory SoundnessSapicNestedDestructors

begin

// Function signature and definition of the equational theory E

functions: c1/1, c2/1, d/1 [destructor], fst/1, pair/2, snd/1
equations:
    d(c1(x)) = x,
    d(c2(x)) = x,
    fst(<x.1, x.2>) = x.1,
    snd(<x.1, x.2>) = x.2

heuristic: p

lemma unused_fails:
  exists-trace "∃ #i. Failure( 'unused' ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ #i. (Failure( 'unused' ) @ #i)"
*/
by sorry

lemma nested_fails:
  exists-trace "∃ #i. Failure( 'nested' ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ #i. (Failure( 'nested' ) @ #i)"
*/
by sorry

lemma left_fails:
  exists-trace "∃ #i. Failure( 'left' ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ #i. (Failure( 'left' ) @ #i)"
*/
by sorry

lemma right_fails:
  exists-trace "∃ #i. Failure( 'right' ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ #i. (Failure( 'right' ) @ #i)"
*/
by sorry

lemma pattern_fails:
  exists-trace "∃ #i. Failure( 'pattern' ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ #i. (Failure( 'pattern' ) @ #i)"
*/
by sorry

lemma matched_fails:
  exists-trace "∃ #i. Failure( 'matched' ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ #i. (Failure( 'matched' ) @ #i)"
*/
by sorry

lemma no_failed_success:
  all-traces "∀ label #i. (Success( label ) @ #i) ⇒ (⊥)"
/*
guarded formula characterizing all counter-examples:
"∃ label #i. (Success( label ) @ #i)"
*/
by sorry

lemma no_unexpected_failure:
  all-traces "∀ #i. (UnexpectedFailure( ) @ #i) ⇒ (⊥)"
/*
guarded formula characterizing all counter-examples:
"∃ #i. (UnexpectedFailure( ) @ #i)"
*/
by sorry

lemma siblings_succeed:
  exists-trace "∃ #i. Result( 'siblings', <'a', 'b'> ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ #i. (Result( 'siblings', <'a', 'b'> ) @ #i)"
*/
by sorry

lemma nested_succeeds:
  exists-trace "∃ #i. Result( 'nested', 'good' ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ #i. (Result( 'nested', 'good' ) @ #i)"
*/
by sorry

lemma pattern_succeeds:
  exists-trace "∃ #i. Result( 'pattern', 'good' ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ #i. (Result( 'pattern', 'good' ) @ #i)"
*/
by sorry

lemma matched_succeeds:
  exists-trace "∃ #i. Result( 'matched', <'tag', 'good'> ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ #i. (Result( 'matched', <'tag', 'good'> ) @ #i)"
*/
by sorry

lemma siblings_result:
  all-traces "∀ x #i. (Result( 'siblings', x ) @ #i) ⇒ (x = <'a', 'b'>)"
/*
guarded formula characterizing all counter-examples:
"∃ x #i. (Result( 'siblings', x ) @ #i) ∧ ¬(x = <'a', 'b'>)"
*/
by sorry

lemma nested_result:
  all-traces "∀ x #i. (Result( 'nested', x ) @ #i) ⇒ (x = 'good')"
/*
guarded formula characterizing all counter-examples:
"∃ x #i. (Result( 'nested', x ) @ #i) ∧ ¬(x = 'good')"
*/
by sorry

lemma pattern_result:
  all-traces "∀ x #i. (Result( 'pattern', x ) @ #i) ⇒ (x = 'good')"
/*
guarded formula characterizing all counter-examples:
"∃ x #i. (Result( 'pattern', x ) @ #i) ∧ ¬(x = 'good')"
*/
by sorry

lemma matched_result:
  all-traces
  "∀ x #i. (Result( 'matched', x ) @ #i) ⇒ (x = <'tag', 'good'>)"
/*
guarded formula characterizing all counter-examples:
"∃ x #i. (Result( 'matched', x ) @ #i) ∧ ¬(x = <'tag', 'good'>)"
*/
by sorry

lemma scope_reachable:
  exists-trace "∃ s #i. ScopeResult( s, s ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ s #i. (ScopeResult( s, s ) @ #i)"
*/
by sorry

lemma scope_preserved:
  all-traces "∀ s x #i. (ScopeResult( s, x ) @ #i) ⇒ (s = x)"
/*
guarded formula characterizing all counter-examples:
"∃ s x #i. (ScopeResult( s, x ) @ #i) ∧ ¬(s = x)"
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

// process: |
rule (modulo E) p_0_111[color=#ffffff, issapicrule,
                        role='Process']:
   [ State_111( ) ] --> [ State_1111( ), State_1112( ) ]

// process: |
rule (modulo E) p_0_1111[color=#ffffff, issapicrule,
                         role='Process']:
   [ State_1111( ) ] --> [ State_11111( ), State_11112( ) ]

// process: |
rule (modulo E) p_0_11111[color=#ffffff, issapicrule,
                          role='Process']:
   [ State_11111( ) ] --> [ State_111111( ), State_111112( ) ]

// process: |
rule (modulo E) p_0_111111[color=#ffffff, issapicrule,
                           role='Process']:
   [ State_111111( ) ] --> [ State_1111111( ), State_1111112( ) ]

// process: |
rule (modulo E) p_0_1111111[color=#ffffff, issapicrule,
                            role='Process']:
   [ State_1111111( ) ] --> [ State_11111111( ), State_11111112( ) ]

// process: |
rule (modulo E) p_0_11111111[color=#ffffff, issapicrule,
                             role='Process']:
   [ State_11111111( ) ] --> [ State_111111111( ), State_111111112( ) ]

// process: |
rule (modulo E) p_0_111111111[color=#ffffff, issapicrule,
                              role='Process']:
   [ State_111111111( ) ] --> [ State_1111111111( ), State_1111111112( ) ]

// process: Unused();
rule (modulo E) Unused_0_1111111111[color=#ffffff,
                                    issapicrule, role='Process']:
   [ State_1111111111( ) ] --> [ State_11111111111( ) ]

// process: let x.1=<d('bad'), 'tag'>
rule (modulo E) letxdbadtag_0_11111111111[color=#804053, issapicrule, role='Unused']:
   [ State_11111111111( ) ] --> [ Let_111111111111( 'bad' ) ]

// process: let x.1=<d('bad'), 'tag'>
rule (modulo E) letxdbadtag_1_11111111111[color=#804053, no_derivcheck, issapicrule,
                                          role='Unused']:
   [ Let_111111111111( c1(x.10) ) ] --> [ Let_1111111111101( x.10 ) ]

// process: let x.1=<d('bad'), 'tag'>
rule (modulo E) letxdbadtag_2_11111111111[color=#804053, no_derivcheck, issapicrule,
                                          role='Unused']:
   [ Let_111111111111( c2(x.10) ) ] --> [ Let_1111111111101( x.10 ) ]

restriction Restr_letxdbadtag_3_11111111111_1:
  "∀ #NOW.
    (Restr_letxdbadtag_3_11111111111_1( ) @ #NOW) ⇒
    (∀ x. (c1(x) = 'bad') ⇒ (⊥))"
  // safety formula

restriction Restr_letxdbadtag_3_11111111111_2:
  "∀ #NOW.
    (Restr_letxdbadtag_3_11111111111_2( ) @ #NOW) ⇒
    (∀ x. (c2(x) = 'bad') ⇒ (⊥))"
  // safety formula

// process: let x.1=<d('bad'), 'tag'>
rule (modulo E) letxdbadtag_3_11111111111[color=#804053, issapicrule, role='Unused']:
   [ Let_111111111111( 'bad' ) ]
  --[
  Restr_letxdbadtag_3_11111111111_1( ),
  Restr_letxdbadtag_3_11111111111_2( )
  ]->
   [ State_111111111112( ) ]

// process: let x.1=<d('bad'), 'tag'>
rule (modulo E) letxdbadtag_4_11111111111[color=#804053, issapicrule, role='Unused']:
   [ Let_1111111111101( destructor.12 ) ]
  -->
   [ Let_1111111111102( <destructor.12, 'tag'>, destructor.12 ) ]

restriction Restr_letxdbadtag_5_11111111111_1:
  "∀ x #NOW.
    (Restr_letxdbadtag_5_11111111111_1( x ) @ #NOW) ⇒
    (∀ destructor. (destructor = x) ⇒ (⊥))"
  // safety formula

// process: let x.1=<d('bad'), 'tag'>
rule (modulo E) letxdbadtag_5_11111111111[color=#804053, issapicrule, role='Unused']:
   [ Let_1111111111101( destructor.13 ) ]
  --[ Restr_letxdbadtag_5_11111111111_1( destructor.13 ) ]->
   [ State_111111111112( ) ]

// process: let x.1=<d('bad'), 'tag'>
rule (modulo E) letxdbadtag_6_11111111111[color=#804053, issapicrule, role='Unused']:
   [ Let_1111111111102( x.1, destructor.12 ) ]
  -->
   [ State_111111111111( x.1 ) ]

restriction Restr_letxdbadtag_7_11111111111_1:
  "∀ x #NOW.
    (Restr_letxdbadtag_7_11111111111_1( x ) @ #NOW) ⇒
    (∀ x.1. (x.1 = x) ⇒ (⊥))"
  // safety formula

// process: let x.1=<d('bad'), 'tag'>
rule (modulo E) letxdbadtag_7_11111111111[color=#804053, issapicrule, role='Unused']:
   [ Let_1111111111102( <destructor.12, 'tag'>, destructor.12 ) ]
  --[ Restr_letxdbadtag_7_11111111111_1( <destructor.12, 'tag'> ) ]->
   [ State_111111111112( ) ]

// process: event Success( 'unused' );
rule (modulo E) eventSuccessunused_0_111111111111[color=#804053, issapicrule,
                                                  role='Unused']:
   [ State_111111111111( x.1 ) ]
  --[ Success( 'unused' ) ]->
   [ State_1111111111111( x.1 ) ]

// process: 0
rule (modulo E) p_0_1111111111111[color=#804053,
                                  issapicrule, role='Unused']:
   [ State_1111111111111( x.1 ) ] --> [ ]

// process: event Failure( 'unused' );
rule (modulo E) eventFailureunused_0_111111111112[color=#804053, issapicrule,
                                                  role='Unused']:
   [ State_111111111112( ) ]
  --[ Failure( 'unused' ) ]->
   [ State_1111111111121( ) ]

// process: 0
rule (modulo E) p_0_1111111111121[color=#804053,
                                  issapicrule, role='Unused']:
   [ State_1111111111121( ) ] --> [ ]

// process: NestedFailure();
rule (modulo E) NestedFailure_0_1111111112[color=#ffffff, issapicrule, role='Process']:
   [ State_1111111112( ) ] --> [ State_11111111121( ) ]

// process: let x.2=d(c1(d('bad')))
rule (modulo E) letxdcdbad_0_11111111121[color=#405080, issapicrule,
                                         role='NestedFailure']:
   [ State_11111111121( ) ] --> [ Let_111111111211( 'bad' ) ]

// process: let x.2=d(c1(d('bad')))
rule (modulo E) letxdcdbad_1_11111111121[color=#405080, no_derivcheck, issapicrule,
                                         role='NestedFailure']:
   [ Let_111111111211( c1(x.10) ) ] --> [ Let_1111111112101( x.10 ) ]

// process: let x.2=d(c1(d('bad')))
rule (modulo E) letxdcdbad_2_11111111121[color=#405080, no_derivcheck, issapicrule,
                                         role='NestedFailure']:
   [ Let_111111111211( c2(x.10) ) ] --> [ Let_1111111112101( x.10 ) ]

restriction Restr_letxdcdbad_3_11111111121_1:
  "∀ #NOW.
    (Restr_letxdcdbad_3_11111111121_1( ) @ #NOW) ⇒
    (∀ x. (c1(x) = 'bad') ⇒ (⊥))"
  // safety formula

restriction Restr_letxdcdbad_3_11111111121_2:
  "∀ #NOW.
    (Restr_letxdcdbad_3_11111111121_2( ) @ #NOW) ⇒
    (∀ x. (c2(x) = 'bad') ⇒ (⊥))"
  // safety formula

// process: let x.2=d(c1(d('bad')))
rule (modulo E) letxdcdbad_3_11111111121[color=#405080, issapicrule,
                                         role='NestedFailure']:
   [ Let_111111111211( 'bad' ) ]
  --[
  Restr_letxdcdbad_3_11111111121_1( ), Restr_letxdcdbad_3_11111111121_2( )
  ]->
   [ State_111111111212( ) ]

// process: let x.2=d(c1(d('bad')))
rule (modulo E) letxdcdbad_4_11111111121[color=#405080, issapicrule,
                                         role='NestedFailure']:
   [ Let_1111111112101( destructor.14 ) ]
  -->
   [ Let_1111111112102( c1(destructor.14), destructor.14 ) ]

restriction Restr_letxdcdbad_5_11111111121_1:
  "∀ x #NOW.
    (Restr_letxdcdbad_5_11111111121_1( x ) @ #NOW) ⇒
    (∀ destructor. (destructor = x) ⇒ (⊥))"
  // safety formula

// process: let x.2=d(c1(d('bad')))
rule (modulo E) letxdcdbad_5_11111111121[color=#405080, issapicrule,
                                         role='NestedFailure']:
   [ Let_1111111112101( destructor.15 ) ]
  --[ Restr_letxdcdbad_5_11111111121_1( destructor.15 ) ]->
   [ State_111111111212( ) ]

// process: let x.2=d(c1(d('bad')))
rule (modulo E) letxdcdbad_6_11111111121[color=#405080, no_derivcheck, issapicrule,
                                         role='NestedFailure']:
   [ Let_1111111112102( c1(x.10), destructor.14 ) ]
  -->
   [ Let_1111111112103( x.10 ) ]

// process: let x.2=d(c1(d('bad')))
rule (modulo E) letxdcdbad_7_11111111121[color=#405080, no_derivcheck, issapicrule,
                                         role='NestedFailure']:
   [ Let_1111111112102( c2(x.10), destructor.14 ) ]
  -->
   [ Let_1111111112103( x.10 ) ]

restriction Restr_letxdcdbad_8_11111111121_1:
  "∀ x #NOW.
    (Restr_letxdcdbad_8_11111111121_1( x ) @ #NOW) ⇒
    (∀ x.1. (c1(x.1) = x) ⇒ (⊥))"
  // safety formula

restriction Restr_letxdcdbad_8_11111111121_2:
  "∀ x #NOW.
    (Restr_letxdcdbad_8_11111111121_2( x ) @ #NOW) ⇒
    (∀ x.1. (c2(x.1) = x) ⇒ (⊥))"
  // safety formula

// process: let x.2=d(c1(d('bad')))
rule (modulo E) letxdcdbad_8_11111111121[color=#405080, issapicrule,
                                         role='NestedFailure']:
   [ Let_1111111112102( c1(destructor.14), destructor.14 ) ]
  --[
  Restr_letxdcdbad_8_11111111121_1( c1(destructor.14) ),
  Restr_letxdcdbad_8_11111111121_2( c1(destructor.14) )
  ]->
   [ State_111111111212( ) ]

// process: let x.2=d(c1(d('bad')))
rule (modulo E) letxdcdbad_9_11111111121[color=#405080, issapicrule,
                                         role='NestedFailure']:
   [ Let_1111111112103( x.2 ) ] --> [ State_111111111211( x.2 ) ]

restriction Restr_letxdcdbad_10_11111111121_1:
  "∀ x #NOW.
    (Restr_letxdcdbad_10_11111111121_1( x ) @ #NOW) ⇒
    (∀ x.1. (x.1 = x) ⇒ (⊥))"
  // safety formula

// process: let x.2=d(c1(d('bad')))
rule (modulo E) letxdcdbad_10_11111111121[color=#405080, issapicrule,
                                          role='NestedFailure']:
   [ Let_1111111112103( destructor.16 ) ]
  --[ Restr_letxdcdbad_10_11111111121_1( destructor.16 ) ]->
   [ State_111111111212( ) ]

// process: event Success( 'nested' );
rule (modulo E) eventSuccessnested_0_111111111211[color=#405080, issapicrule,
                                                  role='NestedFailure']:
   [ State_111111111211( x.2 ) ]
  --[ Success( 'nested' ) ]->
   [ State_1111111112111( x.2 ) ]

// process: 0
rule (modulo E) p_0_1111111112111[color=#405080,
                                  issapicrule, role='NestedFailure']:
   [ State_1111111112111( x.2 ) ] --> [ ]

// process: event Failure( 'nested' );
rule (modulo E) eventFailurenested_0_111111111212[color=#405080, issapicrule,
                                                  role='NestedFailure']:
   [ State_111111111212( ) ]
  --[ Failure( 'nested' ) ]->
   [ State_1111111112121( ) ]

// process: 0
rule (modulo E) p_0_1111111112121[color=#405080,
                                  issapicrule, role='NestedFailure']:
   [ State_1111111112121( ) ] --> [ ]

// process: LeftFailure();
rule (modulo E) LeftFailure_0_111111112[color=#ffffff, issapicrule, role='Process']:
   [ State_111111112( ) ] --> [ State_1111111121( ) ]

// process: let x.3=<d('bad'), d(c2('b'))>
rule (modulo E) letxdbaddcb_0_1111111121[color=#408066, issapicrule,
                                         role='LeftFailure']:
   [ State_1111111121( ) ] --> [ Let_11111111211( 'bad' ) ]

// process: let x.3=<d('bad'), d(c2('b'))>
rule (modulo E) letxdbaddcb_1_1111111121[color=#408066, no_derivcheck, issapicrule,
                                         role='LeftFailure']:
   [ Let_11111111211( c1(x.10) ) ] --> [ Let_111111112101( x.10 ) ]

// process: let x.3=<d('bad'), d(c2('b'))>
rule (modulo E) letxdbaddcb_2_1111111121[color=#408066, no_derivcheck, issapicrule,
                                         role='LeftFailure']:
   [ Let_11111111211( c2(x.10) ) ] --> [ Let_111111112101( x.10 ) ]

restriction Restr_letxdbaddcb_3_1111111121_1:
  "∀ #NOW.
    (Restr_letxdbaddcb_3_1111111121_1( ) @ #NOW) ⇒
    (∀ x. (c1(x) = 'bad') ⇒ (⊥))"
  // safety formula

restriction Restr_letxdbaddcb_3_1111111121_2:
  "∀ #NOW.
    (Restr_letxdbaddcb_3_1111111121_2( ) @ #NOW) ⇒
    (∀ x. (c2(x) = 'bad') ⇒ (⊥))"
  // safety formula

// process: let x.3=<d('bad'), d(c2('b'))>
rule (modulo E) letxdbaddcb_3_1111111121[color=#408066, issapicrule,
                                         role='LeftFailure']:
   [ Let_11111111211( 'bad' ) ]
  --[
  Restr_letxdbaddcb_3_1111111121_1( ), Restr_letxdbaddcb_3_1111111121_2( )
  ]->
   [ State_11111111212( ) ]

// process: let x.3=<d('bad'), d(c2('b'))>
rule (modulo E) letxdbaddcb_4_1111111121[color=#408066, issapicrule,
                                         role='LeftFailure']:
   [ Let_111111112101( destructor.17 ) ]
  -->
   [ Let_111111112102( c2('b'), destructor.17 ) ]

restriction Restr_letxdbaddcb_5_1111111121_1:
  "∀ x #NOW.
    (Restr_letxdbaddcb_5_1111111121_1( x ) @ #NOW) ⇒
    (∀ destructor. (destructor = x) ⇒ (⊥))"
  // safety formula

// process: let x.3=<d('bad'), d(c2('b'))>
rule (modulo E) letxdbaddcb_5_1111111121[color=#408066, issapicrule,
                                         role='LeftFailure']:
   [ Let_111111112101( destructor.19 ) ]
  --[ Restr_letxdbaddcb_5_1111111121_1( destructor.19 ) ]->
   [ State_11111111212( ) ]

// process: let x.3=<d('bad'), d(c2('b'))>
rule (modulo E) letxdbaddcb_6_1111111121[color=#408066, no_derivcheck, issapicrule,
                                         role='LeftFailure']:
   [ Let_111111112102( c1(x.10), destructor.17 ) ]
  -->
   [ Let_111111112103( x.10, destructor.17 ) ]

// process: let x.3=<d('bad'), d(c2('b'))>
rule (modulo E) letxdbaddcb_7_1111111121[color=#408066, no_derivcheck, issapicrule,
                                         role='LeftFailure']:
   [ Let_111111112102( c2(x.10), destructor.17 ) ]
  -->
   [ Let_111111112103( x.10, destructor.17 ) ]

restriction Restr_letxdbaddcb_8_1111111121_1:
  "∀ #NOW.
    (Restr_letxdbaddcb_8_1111111121_1( ) @ #NOW) ⇒
    (∀ x. (c1(x) = c2('b')) ⇒ (⊥))"
  // safety formula

restriction Restr_letxdbaddcb_8_1111111121_2:
  "∀ #NOW.
    (Restr_letxdbaddcb_8_1111111121_2( ) @ #NOW) ⇒
    (∀ x. (c2(x) = c2('b')) ⇒ (⊥))"
  // safety formula

// process: let x.3=<d('bad'), d(c2('b'))>
rule (modulo E) letxdbaddcb_8_1111111121[color=#408066, issapicrule,
                                         role='LeftFailure']:
   [ Let_111111112102( c2('b'), destructor.17 ) ]
  --[
  Restr_letxdbaddcb_8_1111111121_1( ), Restr_letxdbaddcb_8_1111111121_2( )
  ]->
   [ State_11111111212( ) ]

// process: let x.3=<d('bad'), d(c2('b'))>
rule (modulo E) letxdbaddcb_9_1111111121[color=#408066, issapicrule,
                                         role='LeftFailure']:
   [ Let_111111112103( destructor.18, destructor.17 ) ]
  -->
   [
   Let_111111112104( <destructor.17, destructor.18>, destructor.17,
                     destructor.18
   )
   ]

restriction Restr_letxdbaddcb_10_1111111121_1:
  "∀ x #NOW.
    (Restr_letxdbaddcb_10_1111111121_1( x ) @ #NOW) ⇒
    (∀ destructor. (destructor = x) ⇒ (⊥))"
  // safety formula

// process: let x.3=<d('bad'), d(c2('b'))>
rule (modulo E) letxdbaddcb_10_1111111121[color=#408066, issapicrule,
                                          role='LeftFailure']:
   [ Let_111111112103( destructor.20, destructor.17 ) ]
  --[ Restr_letxdbaddcb_10_1111111121_1( destructor.20 ) ]->
   [ State_11111111212( ) ]

// process: let x.3=<d('bad'), d(c2('b'))>
rule (modulo E) letxdbaddcb_11_1111111121[color=#408066, issapicrule,
                                          role='LeftFailure']:
   [ Let_111111112104( x.3, destructor.17, destructor.18 ) ]
  -->
   [ State_11111111211( x.3 ) ]

restriction Restr_letxdbaddcb_12_1111111121_1:
  "∀ x #NOW.
    (Restr_letxdbaddcb_12_1111111121_1( x ) @ #NOW) ⇒
    (∀ x.1. (x.1 = x) ⇒ (⊥))"
  // safety formula

// process: let x.3=<d('bad'), d(c2('b'))>
rule (modulo E) letxdbaddcb_12_1111111121[color=#408066, issapicrule,
                                          role='LeftFailure']:
   [
   Let_111111112104( <destructor.17, destructor.18>, destructor.17,
                     destructor.18
   )
   ]
  --[ Restr_letxdbaddcb_12_1111111121_1( <destructor.17, destructor.18> )
  ]->
   [ State_11111111212( ) ]

// process: event Success( 'left' );
rule (modulo E) eventSuccessleft_0_11111111211[color=#408066, issapicrule,
                                               role='LeftFailure']:
   [ State_11111111211( x.3 ) ]
  --[ Success( 'left' ) ]->
   [ State_111111112111( x.3 ) ]

// process: 0
rule (modulo E) p_0_111111112111[color=#408066, issapicrule,
                                 role='LeftFailure']:
   [ State_111111112111( x.3 ) ] --> [ ]

// process: event Failure( 'left' );
rule (modulo E) eventFailureleft_0_11111111212[color=#408066, issapicrule,
                                               role='LeftFailure']:
   [ State_11111111212( ) ]
  --[ Failure( 'left' ) ]->
   [ State_111111112121( ) ]

// process: 0
rule (modulo E) p_0_111111112121[color=#408066, issapicrule,
                                 role='LeftFailure']:
   [ State_111111112121( ) ] --> [ ]

// process: RightFailure();
rule (modulo E) RightFailure_0_11111112[color=#ffffff, issapicrule, role='Process']:
   [ State_11111112( ) ] --> [ State_111111121( ) ]

// process: let x.4=<d(c1('a')), d('bad')>
rule (modulo E) letxdcadbad_0_111111121[color=#805b40, issapicrule,
                                        role='RightFailure']:
   [ State_111111121( ) ] --> [ Let_1111111211( c1('a') ) ]

// process: let x.4=<d(c1('a')), d('bad')>
rule (modulo E) letxdcadbad_1_111111121[color=#805b40, no_derivcheck, issapicrule,
                                        role='RightFailure']:
   [ Let_1111111211( c1(x.10) ) ] --> [ Let_11111112101( x.10 ) ]

// process: let x.4=<d(c1('a')), d('bad')>
rule (modulo E) letxdcadbad_2_111111121[color=#805b40, no_derivcheck, issapicrule,
                                        role='RightFailure']:
   [ Let_1111111211( c2(x.10) ) ] --> [ Let_11111112101( x.10 ) ]

restriction Restr_letxdcadbad_3_111111121_1:
  "∀ #NOW.
    (Restr_letxdcadbad_3_111111121_1( ) @ #NOW) ⇒
    (∀ x. (c1(x) = c1('a')) ⇒ (⊥))"
  // safety formula

restriction Restr_letxdcadbad_3_111111121_2:
  "∀ #NOW.
    (Restr_letxdcadbad_3_111111121_2( ) @ #NOW) ⇒
    (∀ x. (c2(x) = c1('a')) ⇒ (⊥))"
  // safety formula

// process: let x.4=<d(c1('a')), d('bad')>
rule (modulo E) letxdcadbad_3_111111121[color=#805b40, issapicrule,
                                        role='RightFailure']:
   [ Let_1111111211( c1('a') ) ]
  --[
  Restr_letxdcadbad_3_111111121_1( ), Restr_letxdcadbad_3_111111121_2( )
  ]->
   [ State_1111111212( ) ]

// process: let x.4=<d(c1('a')), d('bad')>
rule (modulo E) letxdcadbad_4_111111121[color=#805b40, issapicrule,
                                        role='RightFailure']:
   [ Let_11111112101( destructor.21 ) ]
  -->
   [ Let_11111112102( 'bad', destructor.21 ) ]

restriction Restr_letxdcadbad_5_111111121_1:
  "∀ x #NOW.
    (Restr_letxdcadbad_5_111111121_1( x ) @ #NOW) ⇒
    (∀ destructor. (destructor = x) ⇒ (⊥))"
  // safety formula

// process: let x.4=<d(c1('a')), d('bad')>
rule (modulo E) letxdcadbad_5_111111121[color=#805b40, issapicrule,
                                        role='RightFailure']:
   [ Let_11111112101( destructor.23 ) ]
  --[ Restr_letxdcadbad_5_111111121_1( destructor.23 ) ]->
   [ State_1111111212( ) ]

// process: let x.4=<d(c1('a')), d('bad')>
rule (modulo E) letxdcadbad_6_111111121[color=#805b40, no_derivcheck, issapicrule,
                                        role='RightFailure']:
   [ Let_11111112102( c1(x.10), destructor.21 ) ]
  -->
   [ Let_11111112103( x.10, destructor.21 ) ]

// process: let x.4=<d(c1('a')), d('bad')>
rule (modulo E) letxdcadbad_7_111111121[color=#805b40, no_derivcheck, issapicrule,
                                        role='RightFailure']:
   [ Let_11111112102( c2(x.10), destructor.21 ) ]
  -->
   [ Let_11111112103( x.10, destructor.21 ) ]

restriction Restr_letxdcadbad_8_111111121_1:
  "∀ #NOW.
    (Restr_letxdcadbad_8_111111121_1( ) @ #NOW) ⇒
    (∀ x. (c1(x) = 'bad') ⇒ (⊥))"
  // safety formula

restriction Restr_letxdcadbad_8_111111121_2:
  "∀ #NOW.
    (Restr_letxdcadbad_8_111111121_2( ) @ #NOW) ⇒
    (∀ x. (c2(x) = 'bad') ⇒ (⊥))"
  // safety formula

// process: let x.4=<d(c1('a')), d('bad')>
rule (modulo E) letxdcadbad_8_111111121[color=#805b40, issapicrule,
                                        role='RightFailure']:
   [ Let_11111112102( 'bad', destructor.21 ) ]
  --[
  Restr_letxdcadbad_8_111111121_1( ), Restr_letxdcadbad_8_111111121_2( )
  ]->
   [ State_1111111212( ) ]

// process: let x.4=<d(c1('a')), d('bad')>
rule (modulo E) letxdcadbad_9_111111121[color=#805b40, issapicrule,
                                        role='RightFailure']:
   [ Let_11111112103( destructor.22, destructor.21 ) ]
  -->
   [
   Let_11111112104( <destructor.21, destructor.22>, destructor.21,
                    destructor.22
   )
   ]

restriction Restr_letxdcadbad_10_111111121_1:
  "∀ x #NOW.
    (Restr_letxdcadbad_10_111111121_1( x ) @ #NOW) ⇒
    (∀ destructor. (destructor = x) ⇒ (⊥))"
  // safety formula

// process: let x.4=<d(c1('a')), d('bad')>
rule (modulo E) letxdcadbad_10_111111121[color=#805b40, issapicrule,
                                         role='RightFailure']:
   [ Let_11111112103( destructor.24, destructor.21 ) ]
  --[ Restr_letxdcadbad_10_111111121_1( destructor.24 ) ]->
   [ State_1111111212( ) ]

// process: let x.4=<d(c1('a')), d('bad')>
rule (modulo E) letxdcadbad_11_111111121[color=#805b40, issapicrule,
                                         role='RightFailure']:
   [ Let_11111112104( x.4, destructor.21, destructor.22 ) ]
  -->
   [ State_1111111211( x.4 ) ]

restriction Restr_letxdcadbad_12_111111121_1:
  "∀ x #NOW.
    (Restr_letxdcadbad_12_111111121_1( x ) @ #NOW) ⇒
    (∀ x.1. (x.1 = x) ⇒ (⊥))"
  // safety formula

// process: let x.4=<d(c1('a')), d('bad')>
rule (modulo E) letxdcadbad_12_111111121[color=#805b40, issapicrule,
                                         role='RightFailure']:
   [
   Let_11111112104( <destructor.21, destructor.22>, destructor.21,
                    destructor.22
   )
   ]
  --[ Restr_letxdcadbad_12_111111121_1( <destructor.21, destructor.22> )
  ]->
   [ State_1111111212( ) ]

// process: event Success( 'right' );
rule (modulo E) eventSuccessright_0_1111111211[color=#805b40, issapicrule,
                                               role='RightFailure']:
   [ State_1111111211( x.4 ) ]
  --[ Success( 'right' ) ]->
   [ State_11111112111( x.4 ) ]

// process: 0
rule (modulo E) p_0_11111112111[color=#805b40, issapicrule,
                                role='RightFailure']:
   [ State_11111112111( x.4 ) ] --> [ ]

// process: event Failure( 'right' );
rule (modulo E) eventFailureright_0_1111111212[color=#805b40, issapicrule,
                                               role='RightFailure']:
   [ State_1111111212( ) ]
  --[ Failure( 'right' ) ]->
   [ State_11111112121( ) ]

// process: 0
rule (modulo E) p_0_11111112121[color=#805b40, issapicrule,
                                role='RightFailure']:
   [ State_11111112121( ) ] --> [ ]

// process: Siblings();
rule (modulo E) Siblings_0_1111112[color=#ffffff,
                                   issapicrule, role='Process']:
   [ State_1111112( ) ] --> [ State_11111121( ) ]

// process: let x.5=<d(c1('a')), d(c2('b'))>
rule (modulo E) letxdcadcb_0_11111121[color=#414080, issapicrule,
                                      role='Siblings']:
   [ State_11111121( ) ] --> [ Let_111111211( c1('a') ) ]

// process: let x.5=<d(c1('a')), d(c2('b'))>
rule (modulo E) letxdcadcb_1_11111121[color=#414080, no_derivcheck, issapicrule,
                                      role='Siblings']:
   [ Let_111111211( c1(x.10) ) ] --> [ Let_1111112101( x.10 ) ]

// process: let x.5=<d(c1('a')), d(c2('b'))>
rule (modulo E) letxdcadcb_2_11111121[color=#414080, no_derivcheck, issapicrule,
                                      role='Siblings']:
   [ Let_111111211( c2(x.10) ) ] --> [ Let_1111112101( x.10 ) ]

restriction Restr_letxdcadcb_3_11111121_1:
  "∀ #NOW.
    (Restr_letxdcadcb_3_11111121_1( ) @ #NOW) ⇒
    (∀ x. (c1(x) = c1('a')) ⇒ (⊥))"
  // safety formula

restriction Restr_letxdcadcb_3_11111121_2:
  "∀ #NOW.
    (Restr_letxdcadcb_3_11111121_2( ) @ #NOW) ⇒
    (∀ x. (c2(x) = c1('a')) ⇒ (⊥))"
  // safety formula

// process: let x.5=<d(c1('a')), d(c2('b'))>
rule (modulo E) letxdcadcb_3_11111121[color=#414080, issapicrule,
                                      role='Siblings']:
   [ Let_111111211( c1('a') ) ]
  --[ Restr_letxdcadcb_3_11111121_1( ), Restr_letxdcadcb_3_11111121_2( )
  ]->
   [ State_111111212( ) ]

// process: let x.5=<d(c1('a')), d(c2('b'))>
rule (modulo E) letxdcadcb_4_11111121[color=#414080, issapicrule,
                                      role='Siblings']:
   [ Let_1111112101( destructor.25 ) ]
  -->
   [ Let_1111112102( c2('b'), destructor.25 ) ]

restriction Restr_letxdcadcb_5_11111121_1:
  "∀ x #NOW.
    (Restr_letxdcadcb_5_11111121_1( x ) @ #NOW) ⇒
    (∀ destructor. (destructor = x) ⇒ (⊥))"
  // safety formula

// process: let x.5=<d(c1('a')), d(c2('b'))>
rule (modulo E) letxdcadcb_5_11111121[color=#414080, issapicrule,
                                      role='Siblings']:
   [ Let_1111112101( destructor.27 ) ]
  --[ Restr_letxdcadcb_5_11111121_1( destructor.27 ) ]->
   [ State_111111212( ) ]

// process: let x.5=<d(c1('a')), d(c2('b'))>
rule (modulo E) letxdcadcb_6_11111121[color=#414080, no_derivcheck, issapicrule,
                                      role='Siblings']:
   [ Let_1111112102( c1(x.10), destructor.25 ) ]
  -->
   [ Let_1111112103( x.10, destructor.25 ) ]

// process: let x.5=<d(c1('a')), d(c2('b'))>
rule (modulo E) letxdcadcb_7_11111121[color=#414080, no_derivcheck, issapicrule,
                                      role='Siblings']:
   [ Let_1111112102( c2(x.10), destructor.25 ) ]
  -->
   [ Let_1111112103( x.10, destructor.25 ) ]

restriction Restr_letxdcadcb_8_11111121_1:
  "∀ #NOW.
    (Restr_letxdcadcb_8_11111121_1( ) @ #NOW) ⇒
    (∀ x. (c1(x) = c2('b')) ⇒ (⊥))"
  // safety formula

restriction Restr_letxdcadcb_8_11111121_2:
  "∀ #NOW.
    (Restr_letxdcadcb_8_11111121_2( ) @ #NOW) ⇒
    (∀ x. (c2(x) = c2('b')) ⇒ (⊥))"
  // safety formula

// process: let x.5=<d(c1('a')), d(c2('b'))>
rule (modulo E) letxdcadcb_8_11111121[color=#414080, issapicrule,
                                      role='Siblings']:
   [ Let_1111112102( c2('b'), destructor.25 ) ]
  --[ Restr_letxdcadcb_8_11111121_1( ), Restr_letxdcadcb_8_11111121_2( )
  ]->
   [ State_111111212( ) ]

// process: let x.5=<d(c1('a')), d(c2('b'))>
rule (modulo E) letxdcadcb_9_11111121[color=#414080, issapicrule,
                                      role='Siblings']:
   [ Let_1111112103( destructor.26, destructor.25 ) ]
  -->
   [
   Let_1111112104( <destructor.25, destructor.26>, destructor.25,
                   destructor.26
   )
   ]

restriction Restr_letxdcadcb_10_11111121_1:
  "∀ x #NOW.
    (Restr_letxdcadcb_10_11111121_1( x ) @ #NOW) ⇒
    (∀ destructor. (destructor = x) ⇒ (⊥))"
  // safety formula

// process: let x.5=<d(c1('a')), d(c2('b'))>
rule (modulo E) letxdcadcb_10_11111121[color=#414080, issapicrule,
                                       role='Siblings']:
   [ Let_1111112103( destructor.28, destructor.25 ) ]
  --[ Restr_letxdcadcb_10_11111121_1( destructor.28 ) ]->
   [ State_111111212( ) ]

// process: let x.5=<d(c1('a')), d(c2('b'))>
rule (modulo E) letxdcadcb_11_11111121[color=#414080, issapicrule,
                                       role='Siblings']:
   [ Let_1111112104( x.5, destructor.25, destructor.26 ) ]
  -->
   [ State_111111211( x.5 ) ]

restriction Restr_letxdcadcb_12_11111121_1:
  "∀ x #NOW.
    (Restr_letxdcadcb_12_11111121_1( x ) @ #NOW) ⇒ (∀ x.1. (x.1 = x) ⇒ (⊥))"
  // safety formula

// process: let x.5=<d(c1('a')), d(c2('b'))>
rule (modulo E) letxdcadcb_12_11111121[color=#414080, issapicrule,
                                       role='Siblings']:
   [
   Let_1111112104( <destructor.25, destructor.26>, destructor.25,
                   destructor.26
   )
   ]
  --[ Restr_letxdcadcb_12_11111121_1( <destructor.25, destructor.26> ) ]->
   [ State_111111212( ) ]

// process: event Result( 'siblings', x.5 );
rule (modulo E) eventResultsiblingsx_0_111111211[color=#414080, issapicrule,
                                                 role='Siblings']:
   [ State_111111211( x.5 ) ]
  --[ Result( 'siblings', x.5 ) ]->
   [ State_1111112111( x.5 ) ]

// process: 0
rule (modulo E) p_0_1111112111[color=#414080, issapicrule,
                               role='Siblings']:
   [ State_1111112111( x.5 ) ] --> [ ]

// process: event UnexpectedFailure( );
rule (modulo E) eventUnexpectedFailure_0_111111212[color=#414080, issapicrule,
                                                   role='Siblings']:
   [ State_111111212( ) ]
  --[ UnexpectedFailure( ) ]->
   [ State_1111112121( ) ]

// process: 0
rule (modulo E) p_0_1111112121[color=#414080, issapicrule,
                               role='Siblings']:
   [ State_1111112121( ) ] --> [ ]

// process: NestedSuccess();
rule (modulo E) NestedSuccess_0_111112[color=#ffffff, issapicrule, role='Process']:
   [ State_111112( ) ] --> [ State_1111121( ) ]

// process: let x.6=d(c1(d(c2(d(c1(d(c2('good'))))))))
rule (modulo E) letxdcdcdcdcgood_0_1111121[color=#806b40, issapicrule,
                                           role='NestedSuccess']:
   [ State_1111121( ) ] --> [ Let_11111211( c2('good') ) ]

// process: let x.6=d(c1(d(c2(d(c1(d(c2('good'))))))))
rule (modulo E) letxdcdcdcdcgood_1_1111121[color=#806b40,
                                           no_derivcheck, issapicrule, role='NestedSuccess']:
   [ Let_11111211( c1(x.10) ) ] --> [ Let_111112101( x.10 ) ]

// process: let x.6=d(c1(d(c2(d(c1(d(c2('good'))))))))
rule (modulo E) letxdcdcdcdcgood_2_1111121[color=#806b40,
                                           no_derivcheck, issapicrule, role='NestedSuccess']:
   [ Let_11111211( c2(x.10) ) ] --> [ Let_111112101( x.10 ) ]

restriction Restr_letxdcdcdcdcgood_3_1111121_1:
  "∀ #NOW.
    (Restr_letxdcdcdcdcgood_3_1111121_1( ) @ #NOW) ⇒
    (∀ x. (c1(x) = c2('good')) ⇒ (⊥))"
  // safety formula

restriction Restr_letxdcdcdcdcgood_3_1111121_2:
  "∀ #NOW.
    (Restr_letxdcdcdcdcgood_3_1111121_2( ) @ #NOW) ⇒
    (∀ x. (c2(x) = c2('good')) ⇒ (⊥))"
  // safety formula

// process: let x.6=d(c1(d(c2(d(c1(d(c2('good'))))))))
rule (modulo E) letxdcdcdcdcgood_3_1111121[color=#806b40, issapicrule,
                                           role='NestedSuccess']:
   [ Let_11111211( c2('good') ) ]
  --[
  Restr_letxdcdcdcdcgood_3_1111121_1( ),
  Restr_letxdcdcdcdcgood_3_1111121_2( )
  ]->
   [ State_11111212( ) ]

// process: let x.6=d(c1(d(c2(d(c1(d(c2('good'))))))))
rule (modulo E) letxdcdcdcdcgood_4_1111121[color=#806b40, issapicrule,
                                           role='NestedSuccess']:
   [ Let_111112101( destructor.29 ) ]
  -->
   [ Let_111112102( c1(destructor.29), destructor.29 ) ]

restriction Restr_letxdcdcdcdcgood_5_1111121_1:
  "∀ x #NOW.
    (Restr_letxdcdcdcdcgood_5_1111121_1( x ) @ #NOW) ⇒
    (∀ destructor. (destructor = x) ⇒ (⊥))"
  // safety formula

// process: let x.6=d(c1(d(c2(d(c1(d(c2('good'))))))))
rule (modulo E) letxdcdcdcdcgood_5_1111121[color=#806b40, issapicrule,
                                           role='NestedSuccess']:
   [ Let_111112101( destructor.32 ) ]
  --[ Restr_letxdcdcdcdcgood_5_1111121_1( destructor.32 ) ]->
   [ State_11111212( ) ]

// process: let x.6=d(c1(d(c2(d(c1(d(c2('good'))))))))
rule (modulo E) letxdcdcdcdcgood_6_1111121[color=#806b40,
                                           no_derivcheck, issapicrule, role='NestedSuccess']:
   [ Let_111112102( c1(x.10), destructor.29 ) ]
  -->
   [ Let_111112103( x.10 ) ]

// process: let x.6=d(c1(d(c2(d(c1(d(c2('good'))))))))
rule (modulo E) letxdcdcdcdcgood_7_1111121[color=#806b40,
                                           no_derivcheck, issapicrule, role='NestedSuccess']:
   [ Let_111112102( c2(x.10), destructor.29 ) ]
  -->
   [ Let_111112103( x.10 ) ]

restriction Restr_letxdcdcdcdcgood_8_1111121_1:
  "∀ x #NOW.
    (Restr_letxdcdcdcdcgood_8_1111121_1( x ) @ #NOW) ⇒
    (∀ x.1. (c1(x.1) = x) ⇒ (⊥))"
  // safety formula

restriction Restr_letxdcdcdcdcgood_8_1111121_2:
  "∀ x #NOW.
    (Restr_letxdcdcdcdcgood_8_1111121_2( x ) @ #NOW) ⇒
    (∀ x.1. (c2(x.1) = x) ⇒ (⊥))"
  // safety formula

// process: let x.6=d(c1(d(c2(d(c1(d(c2('good'))))))))
rule (modulo E) letxdcdcdcdcgood_8_1111121[color=#806b40, issapicrule,
                                           role='NestedSuccess']:
   [ Let_111112102( c1(destructor.29), destructor.29 ) ]
  --[
  Restr_letxdcdcdcdcgood_8_1111121_1( c1(destructor.29) ),
  Restr_letxdcdcdcdcgood_8_1111121_2( c1(destructor.29) )
  ]->
   [ State_11111212( ) ]

// process: let x.6=d(c1(d(c2(d(c1(d(c2('good'))))))))
rule (modulo E) letxdcdcdcdcgood_9_1111121[color=#806b40, issapicrule,
                                           role='NestedSuccess']:
   [ Let_111112103( destructor.30 ) ]
  -->
   [ Let_111112104( c2(destructor.30), destructor.30 ) ]

restriction Restr_letxdcdcdcdcgood_10_1111121_1:
  "∀ x #NOW.
    (Restr_letxdcdcdcdcgood_10_1111121_1( x ) @ #NOW) ⇒
    (∀ destructor. (destructor = x) ⇒ (⊥))"
  // safety formula

// process: let x.6=d(c1(d(c2(d(c1(d(c2('good'))))))))
rule (modulo E) letxdcdcdcdcgood_10_1111121[color=#806b40, issapicrule,
                                            role='NestedSuccess']:
   [ Let_111112103( destructor.33 ) ]
  --[ Restr_letxdcdcdcdcgood_10_1111121_1( destructor.33 ) ]->
   [ State_11111212( ) ]

// process: let x.6=d(c1(d(c2(d(c1(d(c2('good'))))))))
rule (modulo E) letxdcdcdcdcgood_11_1111121[color=#806b40,
                                            no_derivcheck, issapicrule, role='NestedSuccess']:
   [ Let_111112104( c1(x.10), destructor.30 ) ]
  -->
   [ Let_111112105( x.10 ) ]

// process: let x.6=d(c1(d(c2(d(c1(d(c2('good'))))))))
rule (modulo E) letxdcdcdcdcgood_12_1111121[color=#806b40,
                                            no_derivcheck, issapicrule, role='NestedSuccess']:
   [ Let_111112104( c2(x.10), destructor.30 ) ]
  -->
   [ Let_111112105( x.10 ) ]

restriction Restr_letxdcdcdcdcgood_13_1111121_1:
  "∀ x #NOW.
    (Restr_letxdcdcdcdcgood_13_1111121_1( x ) @ #NOW) ⇒
    (∀ x.1. (c1(x.1) = x) ⇒ (⊥))"
  // safety formula

restriction Restr_letxdcdcdcdcgood_13_1111121_2:
  "∀ x #NOW.
    (Restr_letxdcdcdcdcgood_13_1111121_2( x ) @ #NOW) ⇒
    (∀ x.1. (c2(x.1) = x) ⇒ (⊥))"
  // safety formula

// process: let x.6=d(c1(d(c2(d(c1(d(c2('good'))))))))
rule (modulo E) letxdcdcdcdcgood_13_1111121[color=#806b40, issapicrule,
                                            role='NestedSuccess']:
   [ Let_111112104( c2(destructor.30), destructor.30 ) ]
  --[
  Restr_letxdcdcdcdcgood_13_1111121_1( c2(destructor.30) ),
  Restr_letxdcdcdcdcgood_13_1111121_2( c2(destructor.30) )
  ]->
   [ State_11111212( ) ]

// process: let x.6=d(c1(d(c2(d(c1(d(c2('good'))))))))
rule (modulo E) letxdcdcdcdcgood_14_1111121[color=#806b40, issapicrule,
                                            role='NestedSuccess']:
   [ Let_111112105( destructor.31 ) ]
  -->
   [ Let_111112106( c1(destructor.31), destructor.31 ) ]

restriction Restr_letxdcdcdcdcgood_15_1111121_1:
  "∀ x #NOW.
    (Restr_letxdcdcdcdcgood_15_1111121_1( x ) @ #NOW) ⇒
    (∀ destructor. (destructor = x) ⇒ (⊥))"
  // safety formula

// process: let x.6=d(c1(d(c2(d(c1(d(c2('good'))))))))
rule (modulo E) letxdcdcdcdcgood_15_1111121[color=#806b40, issapicrule,
                                            role='NestedSuccess']:
   [ Let_111112105( destructor.34 ) ]
  --[ Restr_letxdcdcdcdcgood_15_1111121_1( destructor.34 ) ]->
   [ State_11111212( ) ]

// process: let x.6=d(c1(d(c2(d(c1(d(c2('good'))))))))
rule (modulo E) letxdcdcdcdcgood_16_1111121[color=#806b40,
                                            no_derivcheck, issapicrule, role='NestedSuccess']:
   [ Let_111112106( c1(x.10), destructor.31 ) ]
  -->
   [ Let_111112107( x.10 ) ]

// process: let x.6=d(c1(d(c2(d(c1(d(c2('good'))))))))
rule (modulo E) letxdcdcdcdcgood_17_1111121[color=#806b40,
                                            no_derivcheck, issapicrule, role='NestedSuccess']:
   [ Let_111112106( c2(x.10), destructor.31 ) ]
  -->
   [ Let_111112107( x.10 ) ]

restriction Restr_letxdcdcdcdcgood_18_1111121_1:
  "∀ x #NOW.
    (Restr_letxdcdcdcdcgood_18_1111121_1( x ) @ #NOW) ⇒
    (∀ x.1. (c1(x.1) = x) ⇒ (⊥))"
  // safety formula

restriction Restr_letxdcdcdcdcgood_18_1111121_2:
  "∀ x #NOW.
    (Restr_letxdcdcdcdcgood_18_1111121_2( x ) @ #NOW) ⇒
    (∀ x.1. (c2(x.1) = x) ⇒ (⊥))"
  // safety formula

// process: let x.6=d(c1(d(c2(d(c1(d(c2('good'))))))))
rule (modulo E) letxdcdcdcdcgood_18_1111121[color=#806b40, issapicrule,
                                            role='NestedSuccess']:
   [ Let_111112106( c1(destructor.31), destructor.31 ) ]
  --[
  Restr_letxdcdcdcdcgood_18_1111121_1( c1(destructor.31) ),
  Restr_letxdcdcdcdcgood_18_1111121_2( c1(destructor.31) )
  ]->
   [ State_11111212( ) ]

// process: let x.6=d(c1(d(c2(d(c1(d(c2('good'))))))))
rule (modulo E) letxdcdcdcdcgood_19_1111121[color=#806b40, issapicrule,
                                            role='NestedSuccess']:
   [ Let_111112107( x.6 ) ] --> [ State_11111211( x.6 ) ]

restriction Restr_letxdcdcdcdcgood_20_1111121_1:
  "∀ x #NOW.
    (Restr_letxdcdcdcdcgood_20_1111121_1( x ) @ #NOW) ⇒
    (∀ x.1. (x.1 = x) ⇒ (⊥))"
  // safety formula

// process: let x.6=d(c1(d(c2(d(c1(d(c2('good'))))))))
rule (modulo E) letxdcdcdcdcgood_20_1111121[color=#806b40, issapicrule,
                                            role='NestedSuccess']:
   [ Let_111112107( destructor.35 ) ]
  --[ Restr_letxdcdcdcdcgood_20_1111121_1( destructor.35 ) ]->
   [ State_11111212( ) ]

// process: event Result( 'nested', x.6 );
rule (modulo E) eventResultnestedx_0_11111211[color=#806b40, issapicrule,
                                              role='NestedSuccess']:
   [ State_11111211( x.6 ) ]
  --[ Result( 'nested', x.6 ) ]->
   [ State_111112111( x.6 ) ]

// process: 0
rule (modulo E) p_0_111112111[color=#806b40, issapicrule,
                              role='NestedSuccess']:
   [ State_111112111( x.6 ) ] --> [ ]

// process: event UnexpectedFailure( );
rule (modulo E) eventUnexpectedFailure_0_11111212[color=#806b40, issapicrule,
                                                  role='NestedSuccess']:
   [ State_11111212( ) ] --[ UnexpectedFailure( ) ]-> [ State_111112121( ) ]

// process: 0
rule (modulo E) p_0_111112121[color=#806b40, issapicrule,
                              role='NestedSuccess']:
   [ State_111112121( ) ] --> [ ]

// process: PatternSuccess();
rule (modulo E) PatternSuccess_0_11112[color=#ffffff, issapicrule, role='Process']:
   [ State_11112( ) ] --> [ State_111121( ) ]

// process: let <'tag', x.7>=d(c2(<'tag', 'good'>))
rule (modulo E) lettagxdctaggood_0_111121[color=#408064, issapicrule,
                                          role='PatternSuccess']:
   [ State_111121( ) ] --> [ Let_1111211( c2(<'tag', 'good'>) ) ]

// process: let <'tag', x.7>=d(c2(<'tag', 'good'>))
rule (modulo E) lettagxdctaggood_1_111121[color=#408064, no_derivcheck,
                                          issapicrule, role='PatternSuccess']:
   [ Let_1111211( c1(x.10) ) ] --> [ Let_11112101( x.10 ) ]

// process: let <'tag', x.7>=d(c2(<'tag', 'good'>))
rule (modulo E) lettagxdctaggood_2_111121[color=#408064, no_derivcheck,
                                          issapicrule, role='PatternSuccess']:
   [ Let_1111211( c2(x.10) ) ] --> [ Let_11112101( x.10 ) ]

restriction Restr_lettagxdctaggood_3_111121_1:
  "∀ #NOW.
    (Restr_lettagxdctaggood_3_111121_1( ) @ #NOW) ⇒
    (∀ x. (c1(x) = c2(<'tag', 'good'>)) ⇒ (⊥))"
  // safety formula

restriction Restr_lettagxdctaggood_3_111121_2:
  "∀ #NOW.
    (Restr_lettagxdctaggood_3_111121_2( ) @ #NOW) ⇒
    (∀ x. (c2(x) = c2(<'tag', 'good'>)) ⇒ (⊥))"
  // safety formula

// process: let <'tag', x.7>=d(c2(<'tag', 'good'>))
rule (modulo E) lettagxdctaggood_3_111121[color=#408064, issapicrule,
                                          role='PatternSuccess']:
   [ Let_1111211( c2(<'tag', 'good'>) ) ]
  --[
  Restr_lettagxdctaggood_3_111121_1( ),
  Restr_lettagxdctaggood_3_111121_2( )
  ]->
   [ State_1111212( ) ]

// process: let <'tag', x.7>=d(c2(<'tag', 'good'>))
rule (modulo E) lettagxdctaggood_4_111121[color=#408064, issapicrule,
                                          role='PatternSuccess']:
   [ Let_11112101( <'tag', x.7> ) ] --> [ State_1111211( x.7 ) ]

restriction Restr_lettagxdctaggood_5_111121_1:
  "∀ x #NOW.
    (Restr_lettagxdctaggood_5_111121_1( x ) @ #NOW) ⇒
    (∀ x.1. (<'tag', x.1> = x) ⇒ (⊥))"
  // safety formula

// process: let <'tag', x.7>=d(c2(<'tag', 'good'>))
rule (modulo E) lettagxdctaggood_5_111121[color=#408064, issapicrule,
                                          role='PatternSuccess']:
   [ Let_11112101( destructor.36 ) ]
  --[ Restr_lettagxdctaggood_5_111121_1( destructor.36 ) ]->
   [ State_1111212( ) ]

// process: event Result( 'pattern', x.7 );
rule (modulo E) eventResultpatternx_0_1111211[color=#408064, issapicrule,
                                              role='PatternSuccess']:
   [ State_1111211( x.7 ) ]
  --[ Result( 'pattern', x.7 ) ]->
   [ State_11112111( x.7 ) ]

// process: 0
rule (modulo E) p_0_11112111[color=#408064, issapicrule,
                             role='PatternSuccess']:
   [ State_11112111( x.7 ) ] --> [ ]

// process: event UnexpectedFailure( );
rule (modulo E) eventUnexpectedFailure_0_1111212[color=#408064, issapicrule,
                                                 role='PatternSuccess']:
   [ State_1111212( ) ] --[ UnexpectedFailure( ) ]-> [ State_11112121( ) ]

// process: 0
rule (modulo E) p_0_11112121[color=#408064, issapicrule,
                             role='PatternSuccess']:
   [ State_11112121( ) ] --> [ ]

// process: PatternFailure();
rule (modulo E) PatternFailure_0_1112[color=#ffffff, issapicrule, role='Process']:
   [ State_1112( ) ] --> [ State_11121( ) ]

// process: let <'tag', x.8>=d(c1(<'other', 'good'>))
rule (modulo E) lettagxdcothergood_0_11121[color=#644080, issapicrule,
                                           role='PatternFailure']:
   [ State_11121( ) ] --> [ Let_111211( c1(<'other', 'good'>) ) ]

// process: let <'tag', x.8>=d(c1(<'other', 'good'>))
rule (modulo E) lettagxdcothergood_1_11121[color=#644080, no_derivcheck,
                                           issapicrule, role='PatternFailure']:
   [ Let_111211( c1(x.10) ) ] --> [ Let_1112101( x.10 ) ]

// process: let <'tag', x.8>=d(c1(<'other', 'good'>))
rule (modulo E) lettagxdcothergood_2_11121[color=#644080, no_derivcheck,
                                           issapicrule, role='PatternFailure']:
   [ Let_111211( c2(x.10) ) ] --> [ Let_1112101( x.10 ) ]

restriction Restr_lettagxdcothergood_3_11121_1:
  "∀ #NOW.
    (Restr_lettagxdcothergood_3_11121_1( ) @ #NOW) ⇒
    (∀ x. (c1(x) = c1(<'other', 'good'>)) ⇒ (⊥))"
  // safety formula

restriction Restr_lettagxdcothergood_3_11121_2:
  "∀ #NOW.
    (Restr_lettagxdcothergood_3_11121_2( ) @ #NOW) ⇒
    (∀ x. (c2(x) = c1(<'other', 'good'>)) ⇒ (⊥))"
  // safety formula

// process: let <'tag', x.8>=d(c1(<'other', 'good'>))
rule (modulo E) lettagxdcothergood_3_11121[color=#644080, issapicrule,
                                           role='PatternFailure']:
   [ Let_111211( c1(<'other', 'good'>) ) ]
  --[
  Restr_lettagxdcothergood_3_11121_1( ),
  Restr_lettagxdcothergood_3_11121_2( )
  ]->
   [ State_111212( ) ]

// process: let <'tag', x.8>=d(c1(<'other', 'good'>))
rule (modulo E) lettagxdcothergood_4_11121[color=#644080, issapicrule,
                                           role='PatternFailure']:
   [ Let_1112101( <'tag', x.8> ) ] --> [ State_111211( x.8 ) ]

restriction Restr_lettagxdcothergood_5_11121_1:
  "∀ x #NOW.
    (Restr_lettagxdcothergood_5_11121_1( x ) @ #NOW) ⇒
    (∀ x.1. (<'tag', x.1> = x) ⇒ (⊥))"
  // safety formula

// process: let <'tag', x.8>=d(c1(<'other', 'good'>))
rule (modulo E) lettagxdcothergood_5_11121[color=#644080, issapicrule,
                                           role='PatternFailure']:
   [ Let_1112101( destructor.37 ) ]
  --[ Restr_lettagxdcothergood_5_11121_1( destructor.37 ) ]->
   [ State_111212( ) ]

// process: event Success( 'pattern' );
rule (modulo E) eventSuccesspattern_0_111211[color=#644080, issapicrule,
                                             role='PatternFailure']:
   [ State_111211( x.8 ) ]
  --[ Success( 'pattern' ) ]->
   [ State_1112111( x.8 ) ]

// process: 0
rule (modulo E) p_0_1112111[color=#644080, issapicrule,
                            role='PatternFailure']:
   [ State_1112111( x.8 ) ] --> [ ]

// process: event Failure( 'pattern' );
rule (modulo E) eventFailurepattern_0_111212[color=#644080, issapicrule,
                                             role='PatternFailure']:
   [ State_111212( ) ] --[ Failure( 'pattern' ) ]-> [ State_1112121( ) ]

// process: 0
rule (modulo E) p_0_1112121[color=#644080, issapicrule,
                            role='PatternFailure']:
   [ State_1112121( ) ] --> [ ]

// process: MatchedSuccess();
rule (modulo E) MatchedSuccess_0_112[color=#ffffff, issapicrule, role='Process']:
   [ State_112( ) ] --> [ State_1121( ) ]

// process: let <'tag', 'good'>=d(c1(<'tag', 'good'>))
rule (modulo E) lettaggooddctaggood_0_1121[color=#407080, issapicrule,
                                           role='MatchedSuccess']:
   [ State_1121( ) ] --> [ Let_11211( c1(<'tag', 'good'>) ) ]

// process: let <'tag', 'good'>=d(c1(<'tag', 'good'>))
rule (modulo E) lettaggooddctaggood_1_1121[color=#407080,
                                           no_derivcheck, issapicrule, role='MatchedSuccess']:
   [ Let_11211( c1(x.10) ) ] --> [ Let_112101( x.10 ) ]

// process: let <'tag', 'good'>=d(c1(<'tag', 'good'>))
rule (modulo E) lettaggooddctaggood_2_1121[color=#407080,
                                           no_derivcheck, issapicrule, role='MatchedSuccess']:
   [ Let_11211( c2(x.10) ) ] --> [ Let_112101( x.10 ) ]

restriction Restr_lettaggooddctaggood_3_1121_1:
  "∀ #NOW.
    (Restr_lettaggooddctaggood_3_1121_1( ) @ #NOW) ⇒
    (∀ x. (c1(x) = c1(<'tag', 'good'>)) ⇒ (⊥))"
  // safety formula

restriction Restr_lettaggooddctaggood_3_1121_2:
  "∀ #NOW.
    (Restr_lettaggooddctaggood_3_1121_2( ) @ #NOW) ⇒
    (∀ x. (c2(x) = c1(<'tag', 'good'>)) ⇒ (⊥))"
  // safety formula

// process: let <'tag', 'good'>=d(c1(<'tag', 'good'>))
rule (modulo E) lettaggooddctaggood_3_1121[color=#407080, issapicrule,
                                           role='MatchedSuccess']:
   [ Let_11211( c1(<'tag', 'good'>) ) ]
  --[
  Restr_lettaggooddctaggood_3_1121_1( ),
  Restr_lettaggooddctaggood_3_1121_2( )
  ]->
   [ State_11212( ) ]

// process: let <'tag', 'good'>=d(c1(<'tag', 'good'>))
rule (modulo E) lettaggooddctaggood_4_1121[color=#407080, issapicrule,
                                           role='MatchedSuccess']:
   [ Let_112101( <'tag', 'good'> ) ] --> [ State_11211( ) ]

restriction Restr_lettaggooddctaggood_5_1121_1:
  "∀ x #NOW.
    (Restr_lettaggooddctaggood_5_1121_1( x ) @ #NOW) ⇒
    ((<'tag', 'good'> = x) ⇒ (⊥))"
  // safety formula

// process: let <'tag', 'good'>=d(c1(<'tag', 'good'>))
rule (modulo E) lettaggooddctaggood_5_1121[color=#407080, issapicrule,
                                           role='MatchedSuccess']:
   [ Let_112101( destructor.38 ) ]
  --[ Restr_lettaggooddctaggood_5_1121_1( destructor.38 ) ]->
   [ State_11212( ) ]

// process: event Result( 'matched', <'tag', 'good'> );
rule (modulo E) eventResultmatchedtaggood_0_11211[color=#407080,
                                                  issapicrule, role='MatchedSuccess']:
   [ State_11211( ) ]
  --[ Result( 'matched', <'tag', 'good'> ) ]->
   [ State_112111( ) ]

// process: 0
rule (modulo E) p_0_112111[color=#407080, issapicrule,
                           role='MatchedSuccess']:
   [ State_112111( ) ] --> [ ]

// process: event UnexpectedFailure( );
rule (modulo E) eventUnexpectedFailure_0_11212[color=#407080, issapicrule,
                                               role='MatchedSuccess']:
   [ State_11212( ) ] --[ UnexpectedFailure( ) ]-> [ State_112121( ) ]

// process: 0
rule (modulo E) p_0_112121[color=#407080, issapicrule,
                           role='MatchedSuccess']:
   [ State_112121( ) ] --> [ ]

// process: MatchedFailure();
rule (modulo E) MatchedFailure_0_12[color=#ffffff, issapicrule, role='Process']:
   [ State_12( ) ] --> [ State_121( ) ]

// process: let <'tag', 'good'>=d(c2(<'other', 'good'>))
rule (modulo E) lettaggooddcothergood_0_121[color=#804059,
                                            issapicrule, role='MatchedFailure']:
   [ State_121( ) ] --> [ Let_1211( c2(<'other', 'good'>) ) ]

// process: let <'tag', 'good'>=d(c2(<'other', 'good'>))
rule (modulo E) lettaggooddcothergood_1_121[color=#804059,
                                            no_derivcheck, issapicrule, role='MatchedFailure']:
   [ Let_1211( c1(x.10) ) ] --> [ Let_12101( x.10 ) ]

// process: let <'tag', 'good'>=d(c2(<'other', 'good'>))
rule (modulo E) lettaggooddcothergood_2_121[color=#804059,
                                            no_derivcheck, issapicrule, role='MatchedFailure']:
   [ Let_1211( c2(x.10) ) ] --> [ Let_12101( x.10 ) ]

restriction Restr_lettaggooddcothergood_3_121_1:
  "∀ #NOW.
    (Restr_lettaggooddcothergood_3_121_1( ) @ #NOW) ⇒
    (∀ x. (c1(x) = c2(<'other', 'good'>)) ⇒ (⊥))"
  // safety formula

restriction Restr_lettaggooddcothergood_3_121_2:
  "∀ #NOW.
    (Restr_lettaggooddcothergood_3_121_2( ) @ #NOW) ⇒
    (∀ x. (c2(x) = c2(<'other', 'good'>)) ⇒ (⊥))"
  // safety formula

// process: let <'tag', 'good'>=d(c2(<'other', 'good'>))
rule (modulo E) lettaggooddcothergood_3_121[color=#804059,
                                            issapicrule, role='MatchedFailure']:
   [ Let_1211( c2(<'other', 'good'>) ) ]
  --[
  Restr_lettaggooddcothergood_3_121_1( ),
  Restr_lettaggooddcothergood_3_121_2( )
  ]->
   [ State_1212( ) ]

// process: let <'tag', 'good'>=d(c2(<'other', 'good'>))
rule (modulo E) lettaggooddcothergood_4_121[color=#804059,
                                            issapicrule, role='MatchedFailure']:
   [ Let_12101( <'tag', 'good'> ) ] --> [ State_1211( ) ]

restriction Restr_lettaggooddcothergood_5_121_1:
  "∀ x #NOW.
    (Restr_lettaggooddcothergood_5_121_1( x ) @ #NOW) ⇒
    ((<'tag', 'good'> = x) ⇒ (⊥))"
  // safety formula

// process: let <'tag', 'good'>=d(c2(<'other', 'good'>))
rule (modulo E) lettaggooddcothergood_5_121[color=#804059,
                                            issapicrule, role='MatchedFailure']:
   [ Let_12101( destructor.39 ) ]
  --[ Restr_lettaggooddcothergood_5_121_1( destructor.39 ) ]->
   [ State_1212( ) ]

// process: event Success( 'matched' );
rule (modulo E) eventSuccessmatched_0_1211[color=#804059, issapicrule,
                                           role='MatchedFailure']:
   [ State_1211( ) ] --[ Success( 'matched' ) ]-> [ State_12111( ) ]

// process: 0
rule (modulo E) p_0_12111[color=#804059, issapicrule,
                          role='MatchedFailure']:
   [ State_12111( ) ] --> [ ]

// process: event Failure( 'matched' );
rule (modulo E) eventFailurematched_0_1212[color=#804059, issapicrule,
                                           role='MatchedFailure']:
   [ State_1212( ) ] --[ Failure( 'matched' ) ]-> [ State_12121( ) ]

// process: 0
rule (modulo E) p_0_12121[color=#804059, issapicrule,
                          role='MatchedFailure']:
   [ State_12121( ) ] --> [ ]

// process: Scope();
rule (modulo E) Scope_0_2[color=#ffffff, issapicrule,
                          role='Process']:
   [ State_2( ) ] --> [ State_21( ) ]

// process: new destructor.1;
rule (modulo E) newdestructor_0_21[color=#5e4080, issapicrule, role='Scope']:
   [ State_21( ), Fr( destructor.1 ) ] --> [ State_211( destructor.1 ) ]

// process: let <'tag', x.9>=<'tag', d(c2(destructor.1))>
rule (modulo E) lettagxtagdcdestructor_0_211[color=#5e4080,
                                             issapicrule, role='Scope']:
   [ State_211( destructor.1 ) ]
  -->
   [ Let_2111( c2(destructor.1), destructor.1 ) ]

// process: let <'tag', x.9>=<'tag', d(c2(destructor.1))>
rule (modulo E) lettagxtagdcdestructor_1_211[color=#5e4080,
                                             no_derivcheck, issapicrule, role='Scope']:
   [ Let_2111( c1(x.10), destructor.1 ) ]
  -->
   [ Let_21101( x.10, destructor.1 ) ]

// process: let <'tag', x.9>=<'tag', d(c2(destructor.1))>
rule (modulo E) lettagxtagdcdestructor_2_211[color=#5e4080,
                                             no_derivcheck, issapicrule, role='Scope']:
   [ Let_2111( c2(x.10), destructor.1 ) ]
  -->
   [ Let_21101( x.10, destructor.1 ) ]

restriction Restr_lettagxtagdcdestructor_3_211_1:
  "∀ x #NOW.
    (Restr_lettagxtagdcdestructor_3_211_1( x ) @ #NOW) ⇒
    (∀ x.1. (c1(x.1) = x) ⇒ (⊥))"
  // safety formula

restriction Restr_lettagxtagdcdestructor_3_211_2:
  "∀ x #NOW.
    (Restr_lettagxtagdcdestructor_3_211_2( x ) @ #NOW) ⇒
    (∀ x.1. (c2(x.1) = x) ⇒ (⊥))"
  // safety formula

// process: let <'tag', x.9>=<'tag', d(c2(destructor.1))>
rule (modulo E) lettagxtagdcdestructor_3_211[color=#5e4080,
                                             issapicrule, role='Scope']:
   [ Let_2111( c2(destructor.1), destructor.1 ) ]
  --[
  Restr_lettagxtagdcdestructor_3_211_1( c2(destructor.1) ),
  Restr_lettagxtagdcdestructor_3_211_2( c2(destructor.1) )
  ]->
   [ State_2112( destructor.1 ) ]

// process: let <'tag', x.9>=<'tag', d(c2(destructor.1))>
rule (modulo E) lettagxtagdcdestructor_4_211[color=#5e4080,
                                             issapicrule, role='Scope']:
   [ Let_21101( destructor.40, destructor.1 ) ]
  -->
   [ Let_21102( <'tag', destructor.40>, destructor.1, destructor.40 ) ]

restriction Restr_lettagxtagdcdestructor_5_211_1:
  "∀ x #NOW.
    (Restr_lettagxtagdcdestructor_5_211_1( x ) @ #NOW) ⇒
    (∀ destructor. (destructor = x) ⇒ (⊥))"
  // safety formula

// process: let <'tag', x.9>=<'tag', d(c2(destructor.1))>
rule (modulo E) lettagxtagdcdestructor_5_211[color=#5e4080,
                                             issapicrule, role='Scope']:
   [ Let_21101( destructor.41, destructor.1 ) ]
  --[ Restr_lettagxtagdcdestructor_5_211_1( destructor.41 ) ]->
   [ State_2112( destructor.1 ) ]

// process: let <'tag', x.9>=<'tag', d(c2(destructor.1))>
rule (modulo E) lettagxtagdcdestructor_6_211[color=#5e4080,
                                             issapicrule, role='Scope']:
   [ Let_21102( <'tag', x.9>, destructor.1, destructor.40 ) ]
  -->
   [ State_2111( destructor.1, x.9 ) ]

restriction Restr_lettagxtagdcdestructor_7_211_1:
  "∀ x #NOW.
    (Restr_lettagxtagdcdestructor_7_211_1( x ) @ #NOW) ⇒
    (∀ x.1. (<'tag', x.1> = x) ⇒ (⊥))"
  // safety formula

// process: let <'tag', x.9>=<'tag', d(c2(destructor.1))>
rule (modulo E) lettagxtagdcdestructor_7_211[color=#5e4080,
                                             issapicrule, role='Scope']:
   [ Let_21102( <'tag', destructor.40>, destructor.1, destructor.40 ) ]
  --[ Restr_lettagxtagdcdestructor_7_211_1( <'tag', destructor.40> ) ]->
   [ State_2112( destructor.1 ) ]

// process: event ScopeResult( destructor.1, x.9 );
rule (modulo E) eventScopeResultdestructorx_0_2111[color=#5e4080,
                                                   issapicrule, role='Scope']:
   [ State_2111( destructor.1, x.9 ) ]
  --[ ScopeResult( destructor.1, x.9 ) ]->
   [ State_21111( destructor.1, x.9 ) ]

// process: 0
rule (modulo E) p_0_21111[color=#5e4080, issapicrule,
                          role='Scope']:
   [ State_21111( destructor.1, x.9 ) ] --> [ ]

// process: event UnexpectedFailure( );
rule (modulo E) eventUnexpectedFailure_0_2112[color=#5e4080, issapicrule,
                                              role='Scope']:
   [ State_2112( destructor.1 ) ]
  --[ UnexpectedFailure( ) ]->
   [ State_21121( destructor.1 ) ]

// process: 0
rule (modulo E) p_0_21121[color=#5e4080, issapicrule,
                          role='Scope']:
   [ State_21121( destructor.1 ) ] --> [ ]

restriction single_session:
  "∀ #i #j. ((Init( ) @ #i) ∧ (Init( ) @ #j)) ⇒ (#i = #j)"
  // safety formula

/* All wellformedness checks were successful. */


end
#end_spthy

#tamarin_dylean SoundnessSapicNestedDestructors.deep as SoundnessSapicNestedDestructors.Replay
