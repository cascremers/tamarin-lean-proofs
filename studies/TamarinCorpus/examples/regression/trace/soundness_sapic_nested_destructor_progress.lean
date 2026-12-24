-- The theory of `examples/regression/trace/soundness-sapic-nested-destructor-progress.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `soundness-sapic-nested-destructor-progress.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory SoundnessSapicNestedDestructorProgress

begin

// Function signature and definition of the equational theory E

functions: c/1, d/1 [destructor], fst/1, pair/2, snd/1
equations: d(c(x)) = x, fst(<x.1, x.2>) = x.1, snd(<x.1, x.2>) = x.2

heuristic: p

lemma failure_reachable:
  exists-trace "∃ #i. Started( 'failure' ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ #i. (Started( 'failure' ) @ #i)"
*/
by sorry

lemma failure_progress:
  all-traces
  "∀ #i.
    (Started( 'failure' ) @ #i) ⇒
    (∃ #j. (Finished( 'failure' ) @ #j) ∧ (#i < #j))"
/*
guarded formula characterizing all counter-examples:
"∃ #i.
  (Started( 'failure' ) @ #i)
 ∧
  ∀ #j. (Finished( 'failure' ) @ #j) ⇒ ¬(#i < #j)"
*/
by sorry

lemma success_reachable:
  exists-trace "∃ #i. Started( 'success' ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ #i. (Started( 'success' ) @ #i)"
*/
by sorry

lemma success_progress:
  all-traces
  "∀ #i.
    (Started( 'success' ) @ #i) ⇒
    (∃ x y #j. (Result( x, y ) @ #j) ∧ (#i < #j))"
/*
guarded formula characterizing all counter-examples:
"∃ #i.
  (Started( 'success' ) @ #i)
 ∧
  ∀ x y #j. (Result( x, y ) @ #j) ⇒ ¬(#i < #j)"
*/
by sorry

lemma result_preserved:
  all-traces "∀ x y #i. (Result( x, y ) @ #i) ⇒ (y = <x, 'b'>)"
/*
guarded formula characterizing all counter-examples:
"∃ x y #i. (Result( x, y ) @ #i) ∧ ¬(y = <x, 'b'>)"
*/
by sorry

lemma omitted_reachable:
  exists-trace "∃ #i. Omitted( c('a') ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ #i. (Omitted( c('a') ) @ #i)"
*/
by sorry

lemma no_wrong:
  all-traces "∀ #i. (Wrong( ) @ #i) ⇒ (⊥)"
/*
guarded formula characterizing all counter-examples:
"∃ #i. (Wrong( ) @ #i)"
*/
by sorry

// process: Failure();
rule (modulo E) Failure_0_11[color=#ffffff,
                             issapicrule, role='Process']:
   [ State_11( ~prog_ ) ]
  --[ ProgressTo_111( ~prog_ ) ]->
   [ State_111( ~prog_ ) ]

// process: in(x.1);
rule (modulo E) inx_0_111[color=#408057, issapicrule,
                          role='Failure']:
   [ Fr( ~prog_1111 ), State_111( ~prog_ ), In( x.1 ) ]
  --[ ProgressFrom_1111( ~prog_1111 ) ]->
   [ State_1111( ~prog_, ~prog_1111, x.1 ) ]

// process: let y.1=<d(x.1), d('bad')>
rule (modulo E) eventStartedfailure_0_1111[color=#408057, issapicrule, role='Failure']:
   [ State_1111( ~prog_, ~prog_1111, x.1 ) ]
  --[ Started( 'failure' ) ]->
   [ Let_111111( x.1, ~prog_, ~prog_1111, x.1 ) ]

// process: let y.1=<d(x.1), d('bad')>
rule (modulo E) letydxdbad_1_11111[color=#408057, no_derivcheck, issapicrule,
                                   role='Failure']:
   [ Let_111111( c(x.4), ~prog_, ~prog_1111, x.1 ) ]
  -->
   [ Let_1111101( x.4, ~prog_, ~prog_1111, x.1 ) ]

// process: let y.1=<d(x.1), d('bad')>
rule (modulo E) letydxdbad_3_11111[color=#408057, issapicrule, role='Failure']:
   [ Let_1111101( destructor.6, ~prog_, ~prog_1111, x.1 ) ]
  -->
   [ Let_1111102( 'bad', ~prog_, ~prog_1111, x.1, destructor.6 ) ]

// process: let y.1=<d(x.1), d('bad')>
rule (modulo E) letydxdbad_5_11111[color=#408057, no_derivcheck, issapicrule,
                                   role='Failure']:
   [ Let_1111102( c(x.4), ~prog_, ~prog_1111, x.1, destructor.6 ) ]
  -->
   [ Let_1111103( x.4, ~prog_, ~prog_1111, x.1, destructor.6 ) ]

// process: let y.1=<d(x.1), d('bad')>
rule (modulo E) letydxdbad_7_11111[color=#408057, issapicrule, role='Failure']:
   [ Let_1111103( destructor.7, ~prog_, ~prog_1111, x.1, destructor.6 ) ]
  -->
   [
   Let_1111104( <destructor.6, destructor.7>, ~prog_, ~prog_1111, x.1,
                destructor.6, destructor.7
   )
   ]

// process: let y.1=<d(x.1), d('bad')>
rule (modulo E) letydxdbad_9_11111[color=#408057, issapicrule, role='Failure']:
   [ Let_1111104( y.1, ~prog_, ~prog_1111, x.1, destructor.6, destructor.7 )
   ]
  -->
   [ State_111111( ~prog_, ~prog_1111, x.1, y.1 ) ]

// process: 0
rule (modulo E) eventWrong_0_111111[color=#408057,
                                    issapicrule, role='Failure']:
   [ State_111111( ~prog_, ~prog_1111, x.1, y.1 ) ]
  --[ ProgressTo_1111111( ~prog_1111 ), Wrong( ) ]->
   [ ]

restriction Restr_letydxdbad_2_11111_1:
  "∀ x #NOW.
    (Restr_letydxdbad_2_11111_1( x ) @ #NOW) ⇒ (∀ x.1. (c(x.1) = x) ⇒ (⊥))"
  // safety formula

// process: let y.1=<d(x.1), d('bad')>
rule (modulo E) letydxdbad_2_11111[color=#408057, issapicrule, role='Failure']:
   [ Let_111111( x.1, ~prog_, ~prog_1111, x.1 ) ]
  --[ Restr_letydxdbad_2_11111_1( x.1 ) ]->
   [ State_111112( ~prog_, ~prog_1111, x.1 ) ]

restriction Restr_letydxdbad_4_11111_1:
  "∀ x #NOW.
    (Restr_letydxdbad_4_11111_1( x ) @ #NOW) ⇒
    (∀ destructor. (destructor = x) ⇒ (⊥))"
  // safety formula

// process: let y.1=<d(x.1), d('bad')>
rule (modulo E) letydxdbad_4_11111[color=#408057, issapicrule, role='Failure']:
   [ Let_1111101( destructor.8, ~prog_, ~prog_1111, x.1 ) ]
  --[ Restr_letydxdbad_4_11111_1( destructor.8 ) ]->
   [ State_111112( ~prog_, ~prog_1111, x.1 ) ]

restriction Restr_letydxdbad_6_11111_1:
  "∀ #NOW.
    (Restr_letydxdbad_6_11111_1( ) @ #NOW) ⇒ (∀ x. (c(x) = 'bad') ⇒ (⊥))"
  // safety formula

// process: let y.1=<d(x.1), d('bad')>
rule (modulo E) letydxdbad_6_11111[color=#408057, issapicrule, role='Failure']:
   [ Let_1111102( 'bad', ~prog_, ~prog_1111, x.1, destructor.6 ) ]
  --[ Restr_letydxdbad_6_11111_1( ) ]->
   [ State_111112( ~prog_, ~prog_1111, x.1 ) ]

restriction Restr_letydxdbad_8_11111_1:
  "∀ x #NOW.
    (Restr_letydxdbad_8_11111_1( x ) @ #NOW) ⇒
    (∀ destructor. (destructor = x) ⇒ (⊥))"
  // safety formula

// process: let y.1=<d(x.1), d('bad')>
rule (modulo E) letydxdbad_8_11111[color=#408057, issapicrule, role='Failure']:
   [ Let_1111103( destructor.9, ~prog_, ~prog_1111, x.1, destructor.6 ) ]
  --[ Restr_letydxdbad_8_11111_1( destructor.9 ) ]->
   [ State_111112( ~prog_, ~prog_1111, x.1 ) ]

restriction Restr_letydxdbad_10_11111_1:
  "∀ x #NOW.
    (Restr_letydxdbad_10_11111_1( x ) @ #NOW) ⇒ (∀ y. (y = x) ⇒ (⊥))"
  // safety formula

// process: let y.1=<d(x.1), d('bad')>
rule (modulo E) letydxdbad_10_11111[color=#408057, issapicrule, role='Failure']:
   [
   Let_1111104( <destructor.6, destructor.7>, ~prog_, ~prog_1111, x.1,
                destructor.6, destructor.7
   )
   ]
  --[ Restr_letydxdbad_10_11111_1( <destructor.6, destructor.7> ) ]->
   [ State_111112( ~prog_, ~prog_1111, x.1 ) ]

// process: 0
rule (modulo E) eventFinishedfailure_0_111112[color=#408057,
                                              issapicrule, role='Failure']:
   [ State_111112( ~prog_, ~prog_1111, x.1 ) ]
  --[ ProgressTo_1111121( ~prog_1111 ), Finished( 'failure' ) ]->
   [ ]

// process: Success();
rule (modulo E) Success_0_12[color=#ffffff,
                             issapicrule, role='Process']:
   [ State_12( ~prog_ ) ]
  --[ ProgressTo_121( ~prog_ ) ]->
   [ State_121( ~prog_ ) ]

// process: in(x.2);
rule (modulo E) inx_0_121[color=#724080, issapicrule,
                          role='Success']:
   [ Fr( ~prog_1211 ), State_121( ~prog_ ), In( x.2 ) ]
  --[ ProgressFrom_1211( ~prog_1211 ) ]->
   [ State_1211( ~prog_, ~prog_1211, x.2 ) ]

// process: let y.2=<d(c(x.2)), d(c('b'))>
rule (modulo E) eventStartedsuccess_0_1211[color=#724080, issapicrule,
                                           role='Success']:
   [ State_1211( ~prog_, ~prog_1211, x.2 ) ]
  --[ Started( 'success' ) ]->
   [ Let_121111( c(x.2), ~prog_, ~prog_1211, x.2 ) ]

// process: let y.2=<d(c(x.2)), d(c('b'))>
rule (modulo E) letydcxdcb_1_12111[color=#724080, no_derivcheck, issapicrule,
                                   role='Success']:
   [ Let_121111( c(x.4), ~prog_, ~prog_1211, x.2 ) ]
  -->
   [ Let_1211101( x.4, ~prog_, ~prog_1211, x.2 ) ]

// process: let y.2=<d(c(x.2)), d(c('b'))>
rule (modulo E) letydcxdcb_3_12111[color=#724080, issapicrule, role='Success']:
   [ Let_1211101( destructor.10, ~prog_, ~prog_1211, x.2 ) ]
  -->
   [ Let_1211102( c('b'), ~prog_, ~prog_1211, x.2, destructor.10 ) ]

// process: let y.2=<d(c(x.2)), d(c('b'))>
rule (modulo E) letydcxdcb_5_12111[color=#724080, no_derivcheck, issapicrule,
                                   role='Success']:
   [ Let_1211102( c(x.4), ~prog_, ~prog_1211, x.2, destructor.10 ) ]
  -->
   [ Let_1211103( x.4, ~prog_, ~prog_1211, x.2, destructor.10 ) ]

// process: let y.2=<d(c(x.2)), d(c('b'))>
rule (modulo E) letydcxdcb_7_12111[color=#724080, issapicrule, role='Success']:
   [ Let_1211103( destructor.11, ~prog_, ~prog_1211, x.2, destructor.10 ) ]
  -->
   [
   Let_1211104( <destructor.10, destructor.11>, ~prog_, ~prog_1211, x.2,
                destructor.10, destructor.11
   )
   ]

// process: let y.2=<d(c(x.2)), d(c('b'))>
rule (modulo E) letydcxdcb_9_12111[color=#724080, issapicrule, role='Success']:
   [
   Let_1211104( y.2, ~prog_, ~prog_1211, x.2, destructor.10, destructor.11 )
   ]
  -->
   [ State_121111( ~prog_, ~prog_1211, x.2, y.2 ) ]

// process: 0
rule (modulo E) eventResultxy_0_121111[color=#724080,
                                       issapicrule, role='Success']:
   [ State_121111( ~prog_, ~prog_1211, x.2, y.2 ) ]
  --[ ProgressTo_1211111( ~prog_1211 ), Result( x.2, y.2 ) ]->
   [ ]

restriction Restr_letydcxdcb_2_12111_1:
  "∀ x #NOW.
    (Restr_letydcxdcb_2_12111_1( x ) @ #NOW) ⇒ (∀ x.1. (c(x.1) = x) ⇒ (⊥))"
  // safety formula

// process: let y.2=<d(c(x.2)), d(c('b'))>
rule (modulo E) letydcxdcb_2_12111[color=#724080, issapicrule, role='Success']:
   [ Let_121111( c(x.2), ~prog_, ~prog_1211, x.2 ) ]
  --[ Restr_letydcxdcb_2_12111_1( c(x.2) ) ]->
   [ State_121112( ~prog_, ~prog_1211, x.2 ) ]

restriction Restr_letydcxdcb_4_12111_1:
  "∀ x #NOW.
    (Restr_letydcxdcb_4_12111_1( x ) @ #NOW) ⇒
    (∀ destructor. (destructor = x) ⇒ (⊥))"
  // safety formula

// process: let y.2=<d(c(x.2)), d(c('b'))>
rule (modulo E) letydcxdcb_4_12111[color=#724080, issapicrule, role='Success']:
   [ Let_1211101( destructor.12, ~prog_, ~prog_1211, x.2 ) ]
  --[ Restr_letydcxdcb_4_12111_1( destructor.12 ) ]->
   [ State_121112( ~prog_, ~prog_1211, x.2 ) ]

restriction Restr_letydcxdcb_6_12111_1:
  "∀ #NOW.
    (Restr_letydcxdcb_6_12111_1( ) @ #NOW) ⇒ (∀ x. (c(x) = c('b')) ⇒ (⊥))"
  // safety formula

// process: let y.2=<d(c(x.2)), d(c('b'))>
rule (modulo E) letydcxdcb_6_12111[color=#724080, issapicrule, role='Success']:
   [ Let_1211102( c('b'), ~prog_, ~prog_1211, x.2, destructor.10 ) ]
  --[ Restr_letydcxdcb_6_12111_1( ) ]->
   [ State_121112( ~prog_, ~prog_1211, x.2 ) ]

restriction Restr_letydcxdcb_8_12111_1:
  "∀ x #NOW.
    (Restr_letydcxdcb_8_12111_1( x ) @ #NOW) ⇒
    (∀ destructor. (destructor = x) ⇒ (⊥))"
  // safety formula

// process: let y.2=<d(c(x.2)), d(c('b'))>
rule (modulo E) letydcxdcb_8_12111[color=#724080, issapicrule, role='Success']:
   [ Let_1211103( destructor.13, ~prog_, ~prog_1211, x.2, destructor.10 ) ]
  --[ Restr_letydcxdcb_8_12111_1( destructor.13 ) ]->
   [ State_121112( ~prog_, ~prog_1211, x.2 ) ]

restriction Restr_letydcxdcb_10_12111_1:
  "∀ x #NOW.
    (Restr_letydcxdcb_10_12111_1( x ) @ #NOW) ⇒ (∀ y. (y = x) ⇒ (⊥))"
  // safety formula

// process: let y.2=<d(c(x.2)), d(c('b'))>
rule (modulo E) letydcxdcb_10_12111[color=#724080, issapicrule, role='Success']:
   [
   Let_1211104( <destructor.10, destructor.11>, ~prog_, ~prog_1211, x.2,
                destructor.10, destructor.11
   )
   ]
  --[ Restr_letydcxdcb_10_12111_1( <destructor.10, destructor.11> ) ]->
   [ State_121112( ~prog_, ~prog_1211, x.2 ) ]

// process: 0
rule (modulo E) eventWrong_0_121112[color=#724080,
                                    issapicrule, role='Success']:
   [ State_121112( ~prog_, ~prog_1211, x.2 ) ]
  --[ ProgressTo_1211121( ~prog_1211 ), Wrong( ) ]->
   [ ]

// process: |
rule (modulo E) Init[color=#ffffff, issapicrule,
                     role='Process']:
   [ Fr( ~prog_ ) ]
  --[ ProgressFrom_( ~prog_ ), Init( ) ]->
   [ State_11( ~prog_ ), State_12( ~prog_ ), State_2( ~prog_ ) ]

// process: Omitted();
rule (modulo E) Omitted_0_2[color=#ffffff,
                            issapicrule, role='Process']:
   [ State_2( ~prog_ ) ]
  --[ ProgressTo_21( ~prog_ ) ]->
   [ State_21( ~prog_ ) ]

// process: in(x.3);
rule (modulo E) inx_0_21[color=#806240, issapicrule,
                         role='Omitted']:
   [ Fr( ~prog_211 ), State_21( ~prog_ ), In( x.3 ) ]
  --[ ProgressFrom_211( ~prog_211 ) ]->
   [ State_211( ~prog_, ~prog_211, x.3 ) ]

// process: let y.3=<d(x.3), d('bad')>
rule (modulo E) eventOmittedx_0_211[color=#806240, issapicrule, role='Omitted']:
   [ State_211( ~prog_, ~prog_211, x.3 ) ]
  --[ Omitted( x.3 ) ]->
   [ Let_21111( x.3, ~prog_, ~prog_211, x.3 ) ]

// process: let y.3=<d(x.3), d('bad')>
rule (modulo E) letydxdbad_1_2111[color=#806240, no_derivcheck, issapicrule,
                                  role='Omitted']:
   [ Let_21111( c(x.4), ~prog_, ~prog_211, x.3 ) ]
  -->
   [ Let_211101( x.4, ~prog_, ~prog_211, x.3 ) ]

// process: let y.3=<d(x.3), d('bad')>
rule (modulo E) letydxdbad_3_2111[color=#806240, issapicrule, role='Omitted']:
   [ Let_211101( destructor.14, ~prog_, ~prog_211, x.3 ) ]
  -->
   [ Let_211102( 'bad', ~prog_, ~prog_211, x.3, destructor.14 ) ]

// process: let y.3=<d(x.3), d('bad')>
rule (modulo E) letydxdbad_5_2111[color=#806240, no_derivcheck, issapicrule,
                                  role='Omitted']:
   [ Let_211102( c(x.4), ~prog_, ~prog_211, x.3, destructor.14 ) ]
  -->
   [ Let_211103( x.4, ~prog_, ~prog_211, x.3, destructor.14 ) ]

// process: let y.3=<d(x.3), d('bad')>
rule (modulo E) letydxdbad_7_2111[color=#806240, issapicrule, role='Omitted']:
   [ Let_211103( destructor.15, ~prog_, ~prog_211, x.3, destructor.14 ) ]
  -->
   [
   Let_211104( <destructor.14, destructor.15>, ~prog_, ~prog_211, x.3,
               destructor.14, destructor.15
   )
   ]

// process: let y.3=<d(x.3), d('bad')>
rule (modulo E) letydxdbad_9_2111[color=#806240, issapicrule, role='Omitted']:
   [ Let_211104( y.3, ~prog_, ~prog_211, x.3, destructor.14, destructor.15 )
   ]
  -->
   [ State_21111( ~prog_, ~prog_211, x.3, y.3 ) ]

// process: 0
rule (modulo E) eventWrong_0_21111[color=#806240,
                                   issapicrule, role='Omitted']:
   [ State_21111( ~prog_, ~prog_211, x.3, y.3 ) ]
  --[ ProgressTo_211111( ~prog_211 ), Wrong( ) ]->
   [ ]

restriction Restr_letydxdbad_2_2111_1:
  "∀ x #NOW.
    (Restr_letydxdbad_2_2111_1( x ) @ #NOW) ⇒ (∀ x.1. (c(x.1) = x) ⇒ (⊥))"
  // safety formula

// process: let y.3=<d(x.3), d('bad')>
rule (modulo E) letydxdbad_2_2111[color=#806240, issapicrule, role='Omitted']:
   [ Let_21111( x.3, ~prog_, ~prog_211, x.3 ) ]
  --[ ProgressTo_21112( ~prog_211 ), Restr_letydxdbad_2_2111_1( x.3 ) ]->
   [ State_21112( ~prog_, ~prog_211, x.3 ) ]

restriction Restr_letydxdbad_4_2111_1:
  "∀ x #NOW.
    (Restr_letydxdbad_4_2111_1( x ) @ #NOW) ⇒
    (∀ destructor. (destructor = x) ⇒ (⊥))"
  // safety formula

// process: let y.3=<d(x.3), d('bad')>
rule (modulo E) letydxdbad_4_2111[color=#806240, issapicrule, role='Omitted']:
   [ Let_211101( destructor.16, ~prog_, ~prog_211, x.3 ) ]
  --[
  ProgressTo_21112( ~prog_211 ), Restr_letydxdbad_4_2111_1( destructor.16 )
  ]->
   [ State_21112( ~prog_, ~prog_211, x.3 ) ]

restriction Restr_letydxdbad_6_2111_1:
  "∀ #NOW.
    (Restr_letydxdbad_6_2111_1( ) @ #NOW) ⇒ (∀ x. (c(x) = 'bad') ⇒ (⊥))"
  // safety formula

// process: let y.3=<d(x.3), d('bad')>
rule (modulo E) letydxdbad_6_2111[color=#806240, issapicrule, role='Omitted']:
   [ Let_211102( 'bad', ~prog_, ~prog_211, x.3, destructor.14 ) ]
  --[ ProgressTo_21112( ~prog_211 ), Restr_letydxdbad_6_2111_1( ) ]->
   [ State_21112( ~prog_, ~prog_211, x.3 ) ]

restriction Restr_letydxdbad_8_2111_1:
  "∀ x #NOW.
    (Restr_letydxdbad_8_2111_1( x ) @ #NOW) ⇒
    (∀ destructor. (destructor = x) ⇒ (⊥))"
  // safety formula

// process: let y.3=<d(x.3), d('bad')>
rule (modulo E) letydxdbad_8_2111[color=#806240, issapicrule, role='Omitted']:
   [ Let_211103( destructor.17, ~prog_, ~prog_211, x.3, destructor.14 ) ]
  --[
  ProgressTo_21112( ~prog_211 ), Restr_letydxdbad_8_2111_1( destructor.17 )
  ]->
   [ State_21112( ~prog_, ~prog_211, x.3 ) ]

restriction Restr_letydxdbad_10_2111_1:
  "∀ x #NOW.
    (Restr_letydxdbad_10_2111_1( x ) @ #NOW) ⇒ (∀ y. (y = x) ⇒ (⊥))"
  // safety formula

// process: let y.3=<d(x.3), d('bad')>
rule (modulo E) letydxdbad_10_2111[color=#806240, issapicrule, role='Omitted']:
   [
   Let_211104( <destructor.14, destructor.15>, ~prog_, ~prog_211, x.3,
               destructor.14, destructor.15
   )
   ]
  --[
  ProgressTo_21112( ~prog_211 ),
  Restr_letydxdbad_10_2111_1( <destructor.14, destructor.15> )
  ]->
   [ State_21112( ~prog_, ~prog_211, x.3 ) ]

restriction single_session:
  "∀ #i #j. ((Init( ) @ #i) ∧ (Init( ) @ #j)) ⇒ (#i = #j)"
  // safety formula

restriction Progress__to_111:
  "∀ prog_ #t.
    (ProgressFrom_( prog_ ) @ #t) ⇒ (∃ #t.1. ProgressTo_111( prog_ ) @ #t.1)"

restriction Progress__to_121:
  "∀ prog_ #t.
    (ProgressFrom_( prog_ ) @ #t) ⇒ (∃ #t.1. ProgressTo_121( prog_ ) @ #t.1)"

restriction Progress__to_21:
  "∀ prog_ #t.
    (ProgressFrom_( prog_ ) @ #t) ⇒ (∃ #t.1. ProgressTo_21( prog_ ) @ #t.1)"

restriction Progress_1111_to_1111111_or_1111121:
  "∀ prog_1111 #t.
    (ProgressFrom_1111( prog_1111 ) @ #t) ⇒
    ((∃ #t.1. ProgressTo_1111111( prog_1111 ) @ #t.1) ∨
     (∃ #t.1. ProgressTo_1111121( prog_1111 ) @ #t.1))"

restriction Progress_1211_to_1211111_or_1211121:
  "∀ prog_1211 #t.
    (ProgressFrom_1211( prog_1211 ) @ #t) ⇒
    ((∃ #t.1. ProgressTo_1211111( prog_1211 ) @ #t.1) ∨
     (∃ #t.1. ProgressTo_1211121( prog_1211 ) @ #t.1))"

restriction Progress_211_to_211111_or_21112:
  "∀ prog_211 #t.
    (ProgressFrom_211( prog_211 ) @ #t) ⇒
    ((∃ #t.1. ProgressTo_211111( prog_211 ) @ #t.1) ∨
     (∃ #t.1. ProgressTo_21112( prog_211 ) @ #t.1))"

restriction progressInit:
  "∃ #t. Init( ) @ #t"

/* All wellformedness checks were successful. */


end
#end_spthy

#tamarin_dylean SoundnessSapicNestedDestructorProgress.deep as SoundnessSapicNestedDestructorProgress.Replay
