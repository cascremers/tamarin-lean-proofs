-- The theory of `examples/regression/trace/soundness-sapic-destructor-patterns.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `soundness-sapic-destructor-patterns.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory SoundnessSapicDestructorPatterns

begin

// Function signature and definition of the equational theory E

functions: absent/1 [destructor], alt/1, c/1, d/3 [destructor], fst/1,
           guard/0, overlap/2 [destructor], pair/2, snd/1, unused/1 [destructor]
equations:
    d(alt(x), <guard, y, y>, x) = x,
    d(c(x), <guard, y, y>, x) = x,
    fst(<x.1, x.2>) = x.1,
    overlap(c(x), y) = x,
    overlap(c(x), guard) = x,
    snd(<x.1, x.2>) = x.2,
    unused(c(x)) = c(x)

heuristic: p

lemma first_reachable:
  exists-trace "∃ #i. Result( 'First', 'ok' ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ #i. (Result( 'First', 'ok' ) @ #i)"
*/
by sorry

lemma first_no_failure:
  all-traces "∀ #i. (Failure( 'First' ) @ #i) ⇒ (⊥)"
/*
guarded formula characterizing all counter-examples:
"∃ #i. (Failure( 'First' ) @ #i)"
*/
by sorry

lemma second_reachable:
  exists-trace "∃ #i. Result( 'Second', 'ok' ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ #i. (Result( 'Second', 'ok' ) @ #i)"
*/
by sorry

lemma second_no_failure:
  all-traces "∀ #i. (Failure( 'Second' ) @ #i) ⇒ (⊥)"
/*
guarded formula characterizing all counter-examples:
"∃ #i. (Failure( 'Second' ) @ #i)"
*/
by sorry

lemma constant_reachable:
  exists-trace "∃ #i. Failure( 'Constant' ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ #i. (Failure( 'Constant' ) @ #i)"
*/
by sorry

lemma constant_no_result:
  all-traces "∀ x #i. (Result( 'Constant', x ) @ #i) ⇒ (⊥)"
/*
guarded formula characterizing all counter-examples:
"∃ x #i. (Result( 'Constant', x ) @ #i)"
*/
by sorry

lemma auxiliary_reachable:
  exists-trace "∃ #i. Failure( 'Auxiliary' ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ #i. (Failure( 'Auxiliary' ) @ #i)"
*/
by sorry

lemma auxiliary_no_result:
  all-traces "∀ x #i. (Result( 'Auxiliary', x ) @ #i) ⇒ (⊥)"
/*
guarded formula characterizing all counter-examples:
"∃ x #i. (Result( 'Auxiliary', x ) @ #i)"
*/
by sorry

lemma output_reachable:
  exists-trace "∃ #i. Failure( 'Output' ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ #i. (Failure( 'Output' ) @ #i)"
*/
by sorry

lemma output_no_result:
  all-traces "∀ x #i. (Result( 'Output', x ) @ #i) ⇒ (⊥)"
/*
guarded formula characterizing all counter-examples:
"∃ x #i. (Result( 'Output', x ) @ #i)"
*/
by sorry

lemma pattern_reachable:
  exists-trace "∃ #i. Failure( 'Pattern' ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ #i. (Failure( 'Pattern' ) @ #i)"
*/
by sorry

lemma pattern_no_result:
  all-traces "∀ x #i. (Result( 'Pattern', x ) @ #i) ⇒ (⊥)"
/*
guarded formula characterizing all counter-examples:
"∃ x #i. (Result( 'Pattern', x ) @ #i)"
*/
by sorry

lemma overlap_reachable:
  exists-trace "∃ #i. Result( 'Overlap', 'ok' ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ #i. (Result( 'Overlap', 'ok' ) @ #i)"
*/
by sorry

lemma overlap_no_failure:
  all-traces "∀ #i. (Failure( 'Overlap' ) @ #i) ⇒ (⊥)"
/*
guarded formula characterizing all counter-examples:
"∃ #i. (Failure( 'Overlap' ) @ #i)"
*/
by sorry

lemma absent_reachable:
  exists-trace "∃ #i. Failure( 'Absent' ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ #i. (Failure( 'Absent' ) @ #i)"
*/
by sorry

lemma absent_no_result:
  all-traces "∀ x #i. (Result( 'Absent', x ) @ #i) ⇒ (⊥)"
/*
guarded formula characterizing all counter-examples:
"∃ x #i. (Result( 'Absent', x ) @ #i)"
*/
by sorry

lemma nested_reachable:
  exists-trace "∃ #i. Failure( 'Nested' ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ #i. (Failure( 'Nested' ) @ #i)"
*/
by sorry

lemma nested_no_result:
  all-traces "∀ x #i. (Result( 'Nested', x ) @ #i) ⇒ (⊥)"
/*
guarded formula characterizing all counter-examples:
"∃ x #i. (Result( 'Nested', x ) @ #i)"
*/
by sorry

lemma correct_results:
  all-traces "∀ label x #i. (Result( label, x ) @ #i) ⇒ (x = 'ok')"
/*
guarded formula characterizing all counter-examples:
"∃ label x #i. (Result( label, x ) @ #i) ∧ ¬(x = 'ok')"
*/
by sorry

lemma bound_reachable:
  exists-trace "∃ x #i. Bound( x ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ x #i. (Bound( x ) @ #i)"
*/
by sorry

lemma bound_no_failure:
  all-traces "∀ #i. (Failure( 'Bound' ) @ #i) ⇒ (⊥)"
/*
guarded formula characterizing all counter-examples:
"∃ #i. (Failure( 'Bound' ) @ #i)"
*/
by sorry

lemma bound_failure_reachable:
  exists-trace "∃ #i. Failure( 'BoundFail' ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ #i. (Failure( 'BoundFail' ) @ #i)"
*/
by sorry

lemma bound_no_success:
  all-traces "∀ #i. (WrongBound( ) @ #i) ⇒ (⊥)"
/*
guarded formula characterizing all counter-examples:
"∃ #i. (WrongBound( ) @ #i)"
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

// process: First();
rule (modulo E) First_0_1111111111[color=#ffffff,
                                   issapicrule, role='Process']:
   [ State_1111111111( ) ] --> [ State_11111111111( ) ]

// process: let <'tag', x.1:bitstring>=d(c(<'tag', 'ok'>), <guard, 'a', 'a'>, <'tag', 'ok'>)
rule (modulo E) lettagxbitstringdctagokguardaatagok_0_11111111111[color=#804073,
                                                                  issapicrule, role='First']:
   [ State_11111111111( ) ]
  -->
   [ Let_111111111111( <c(<'tag', 'ok'>), <guard, 'a', 'a'>, 'tag', 'ok'> )
   ]

// process: let <'tag', x.1:bitstring>=d(c(<'tag', 'ok'>), <guard, 'a', 'a'>, <'tag', 'ok'>)
rule (modulo E) lettagxbitstringdctagokguardaatagok_1_11111111111[color=#804073,
                                                                  no_derivcheck, issapicrule, role='First']:
   [ Let_111111111111( <alt(x.12), <guard, y.12, y.12>, x.12> ) ]
  -->
   [ Let_1111111111101( x.12 ) ]

// process: let <'tag', x.1:bitstring>=d(c(<'tag', 'ok'>), <guard, 'a', 'a'>, <'tag', 'ok'>)
rule (modulo E) lettagxbitstringdctagokguardaatagok_2_11111111111[color=#804073,
                                                                  no_derivcheck, issapicrule, role='First']:
   [ Let_111111111111( <c(x.12), <guard, y.12, y.12>, x.12> ) ]
  -->
   [ Let_1111111111101( x.12 ) ]

restriction Restr_lettagxbitstringdctagokguardaatagok_3_11111111111_1:
  "∀ #NOW.
    (Restr_lettagxbitstringdctagokguardaatagok_3_11111111111_1( ) @ #NOW) ⇒
    (∀ x y.
      (<alt(x), <guard, y, y>, x> =
       <c(<'tag', 'ok'>), <guard, 'a', 'a'>, 'tag', 'ok'>) ⇒
      (⊥))"
  // safety formula

restriction Restr_lettagxbitstringdctagokguardaatagok_3_11111111111_2:
  "∀ #NOW.
    (Restr_lettagxbitstringdctagokguardaatagok_3_11111111111_2( ) @ #NOW) ⇒
    (∀ x y.
      (<c(x), <guard, y, y>, x> =
       <c(<'tag', 'ok'>), <guard, 'a', 'a'>, 'tag', 'ok'>) ⇒
      (⊥))"
  // safety formula

// process: let <'tag', x.1:bitstring>=d(c(<'tag', 'ok'>), <guard, 'a', 'a'>, <'tag', 'ok'>)
rule (modulo E) lettagxbitstringdctagokguardaatagok_3_11111111111[color=#804073,
                                                                  issapicrule, role='First']:
   [ Let_111111111111( <c(<'tag', 'ok'>), <guard, 'a', 'a'>, 'tag', 'ok'> )
   ]
  --[
  Restr_lettagxbitstringdctagokguardaatagok_3_11111111111_1( ),
  Restr_lettagxbitstringdctagokguardaatagok_3_11111111111_2( )
  ]->
   [ State_111111111112( ) ]

// process: let <'tag', x.1:bitstring>=d(c(<'tag', 'ok'>), <guard, 'a', 'a'>, <'tag', 'ok'>)
rule (modulo E) lettagxbitstringdctagokguardaatagok_4_11111111111[color=#804073,
                                                                  issapicrule, role='First']:
   [ Let_1111111111101( <'tag', x.1> ) ] --> [ State_111111111111( x.1 ) ]

restriction Restr_lettagxbitstringdctagokguardaatagok_5_11111111111_1:
  "∀ x #NOW.
    (Restr_lettagxbitstringdctagokguardaatagok_5_11111111111_1( x ) @ #NOW) ⇒
    (∀ x.1. (<'tag', x.1> = x) ⇒ (⊥))"
  // safety formula

// process: let <'tag', x.1:bitstring>=d(c(<'tag', 'ok'>), <guard, 'a', 'a'>, <'tag', 'ok'>)
rule (modulo E) lettagxbitstringdctagokguardaatagok_5_11111111111[color=#804073,
                                                                  issapicrule, role='First']:
   [ Let_1111111111101( destructor.14 ) ]
  --[
  Restr_lettagxbitstringdctagokguardaatagok_5_11111111111_1( destructor.14
  )
  ]->
   [ State_111111111112( ) ]

// process: event Result( 'First', x.1:bitstring );
rule (modulo E) eventResultFirstxbitstring_0_111111111111[color=#804073,
                                                          issapicrule, role='First']:
   [ State_111111111111( x.1 ) ]
  --[ Result( 'First', x.1 ) ]->
   [ State_1111111111111( x.1 ) ]

// process: 0
rule (modulo E) p_0_1111111111111[color=#804073,
                                  issapicrule, role='First']:
   [ State_1111111111111( x.1 ) ] --> [ ]

// process: event Failure( 'First' );
rule (modulo E) eventFailureFirst_0_111111111112[color=#804073, issapicrule,
                                                 role='First']:
   [ State_111111111112( ) ]
  --[ Failure( 'First' ) ]->
   [ State_1111111111121( ) ]

// process: 0
rule (modulo E) p_0_1111111111121[color=#804073,
                                  issapicrule, role='First']:
   [ State_1111111111121( ) ] --> [ ]

// process: Second();
rule (modulo E) Second_0_1111111112[color=#ffffff,
                                    issapicrule, role='Process']:
   [ State_1111111112( ) ] --> [ State_11111111121( ) ]

// process: let <'tag', x.2:bitstring>=d(alt(<'tag', 'ok'>), <guard, 'a', 'a'>, <'tag', 'ok'>)
rule (modulo E) lettagxbitstringdalttagokguardaatagok_0_11111111121[color=#804140,
                                                                    issapicrule, role='Second']:
   [ State_11111111121( ) ]
  -->
   [
   Let_111111111211( <alt(<'tag', 'ok'>), <guard, 'a', 'a'>, 'tag', 'ok'> )
   ]

// process: let <'tag', x.2:bitstring>=d(alt(<'tag', 'ok'>), <guard, 'a', 'a'>, <'tag', 'ok'>)
rule (modulo E) lettagxbitstringdalttagokguardaatagok_1_11111111121[color=#804140,
                                                                    no_derivcheck, issapicrule,
                                                                    role='Second']:
   [ Let_111111111211( <alt(x.12), <guard, y.12, y.12>, x.12> ) ]
  -->
   [ Let_1111111112101( x.12 ) ]

// process: let <'tag', x.2:bitstring>=d(alt(<'tag', 'ok'>), <guard, 'a', 'a'>, <'tag', 'ok'>)
rule (modulo E) lettagxbitstringdalttagokguardaatagok_2_11111111121[color=#804140,
                                                                    no_derivcheck, issapicrule,
                                                                    role='Second']:
   [ Let_111111111211( <c(x.12), <guard, y.12, y.12>, x.12> ) ]
  -->
   [ Let_1111111112101( x.12 ) ]

restriction Restr_lettagxbitstringdalttagokguardaatagok_3_11111111121_1:
  "∀ #NOW.
    (Restr_lettagxbitstringdalttagokguardaatagok_3_11111111121_1( ) @ #NOW) ⇒
    (∀ x y.
      (<alt(x), <guard, y, y>, x> =
       <alt(<'tag', 'ok'>), <guard, 'a', 'a'>, 'tag', 'ok'>) ⇒
      (⊥))"
  // safety formula

restriction Restr_lettagxbitstringdalttagokguardaatagok_3_11111111121_2:
  "∀ #NOW.
    (Restr_lettagxbitstringdalttagokguardaatagok_3_11111111121_2( ) @ #NOW) ⇒
    (∀ x y.
      (<c(x), <guard, y, y>, x> =
       <alt(<'tag', 'ok'>), <guard, 'a', 'a'>, 'tag', 'ok'>) ⇒
      (⊥))"
  // safety formula

// process: let <'tag', x.2:bitstring>=d(alt(<'tag', 'ok'>), <guard, 'a', 'a'>, <'tag', 'ok'>)
rule (modulo E) lettagxbitstringdalttagokguardaatagok_3_11111111121[color=#804140,
                                                                    issapicrule, role='Second']:
   [
   Let_111111111211( <alt(<'tag', 'ok'>), <guard, 'a', 'a'>, 'tag', 'ok'> )
   ]
  --[
  Restr_lettagxbitstringdalttagokguardaatagok_3_11111111121_1( ),
  Restr_lettagxbitstringdalttagokguardaatagok_3_11111111121_2( )
  ]->
   [ State_111111111212( ) ]

// process: let <'tag', x.2:bitstring>=d(alt(<'tag', 'ok'>), <guard, 'a', 'a'>, <'tag', 'ok'>)
rule (modulo E) lettagxbitstringdalttagokguardaatagok_4_11111111121[color=#804140,
                                                                    issapicrule, role='Second']:
   [ Let_1111111112101( <'tag', x.2> ) ] --> [ State_111111111211( x.2 ) ]

restriction Restr_lettagxbitstringdalttagokguardaatagok_5_11111111121_1:
  "∀ x #NOW.
    (Restr_lettagxbitstringdalttagokguardaatagok_5_11111111121_1( x
     ) @ #NOW) ⇒
    (∀ x.1. (<'tag', x.1> = x) ⇒ (⊥))"
  // safety formula

// process: let <'tag', x.2:bitstring>=d(alt(<'tag', 'ok'>), <guard, 'a', 'a'>, <'tag', 'ok'>)
rule (modulo E) lettagxbitstringdalttagokguardaatagok_5_11111111121[color=#804140,
                                                                    issapicrule, role='Second']:
   [ Let_1111111112101( destructor.15 ) ]
  --[
  Restr_lettagxbitstringdalttagokguardaatagok_5_11111111121_1( destructor.15
  )
  ]->
   [ State_111111111212( ) ]

// process: event Result( 'Second', x.2:bitstring );
rule (modulo E) eventResultSecondxbitstring_0_111111111211[color=#804140,
                                                           issapicrule, role='Second']:
   [ State_111111111211( x.2 ) ]
  --[ Result( 'Second', x.2 ) ]->
   [ State_1111111112111( x.2 ) ]

// process: 0
rule (modulo E) p_0_1111111112111[color=#804140,
                                  issapicrule, role='Second']:
   [ State_1111111112111( x.2 ) ] --> [ ]

// process: event Failure( 'Second' );
rule (modulo E) eventFailureSecond_0_111111111212[color=#804140, issapicrule,
                                                  role='Second']:
   [ State_111111111212( ) ]
  --[ Failure( 'Second' ) ]->
   [ State_1111111112121( ) ]

// process: 0
rule (modulo E) p_0_1111111112121[color=#804140,
                                  issapicrule, role='Second']:
   [ State_1111111112121( ) ] --> [ ]

// process: Constant();
rule (modulo E) Constant_0_111111112[color=#ffffff, issapicrule, role='Process']:
   [ State_111111112( ) ] --> [ State_1111111121( ) ]

// process: let <'tag', x.3:bitstring>=d(c(<'tag', 'ok'>), <'wrong', 'a', 'a'>, <'tag', 'ok'>)
rule (modulo E) lettagxbitstringdctagokwrongaatagok_0_1111111121[color=#558040,
                                                                 issapicrule, role='Constant']:
   [ State_1111111121( ) ]
  -->
   [ Let_11111111211( <c(<'tag', 'ok'>), <'wrong', 'a', 'a'>, 'tag', 'ok'> )
   ]

// process: let <'tag', x.3:bitstring>=d(c(<'tag', 'ok'>), <'wrong', 'a', 'a'>, <'tag', 'ok'>)
rule (modulo E) lettagxbitstringdctagokwrongaatagok_1_1111111121[color=#558040,
                                                                 no_derivcheck, issapicrule, role='Constant']:
   [ Let_11111111211( <alt(x.12), <guard, y.12, y.12>, x.12> ) ]
  -->
   [ Let_111111112101( x.12 ) ]

// process: let <'tag', x.3:bitstring>=d(c(<'tag', 'ok'>), <'wrong', 'a', 'a'>, <'tag', 'ok'>)
rule (modulo E) lettagxbitstringdctagokwrongaatagok_2_1111111121[color=#558040,
                                                                 no_derivcheck, issapicrule, role='Constant']:
   [ Let_11111111211( <c(x.12), <guard, y.12, y.12>, x.12> ) ]
  -->
   [ Let_111111112101( x.12 ) ]

restriction Restr_lettagxbitstringdctagokwrongaatagok_3_1111111121_1:
  "∀ #NOW.
    (Restr_lettagxbitstringdctagokwrongaatagok_3_1111111121_1( ) @ #NOW) ⇒
    (∀ x y.
      (<alt(x), <guard, y, y>, x> =
       <c(<'tag', 'ok'>), <'wrong', 'a', 'a'>, 'tag', 'ok'>) ⇒
      (⊥))"
  // safety formula

restriction Restr_lettagxbitstringdctagokwrongaatagok_3_1111111121_2:
  "∀ #NOW.
    (Restr_lettagxbitstringdctagokwrongaatagok_3_1111111121_2( ) @ #NOW) ⇒
    (∀ x y.
      (<c(x), <guard, y, y>, x> =
       <c(<'tag', 'ok'>), <'wrong', 'a', 'a'>, 'tag', 'ok'>) ⇒
      (⊥))"
  // safety formula

// process: let <'tag', x.3:bitstring>=d(c(<'tag', 'ok'>), <'wrong', 'a', 'a'>, <'tag', 'ok'>)
rule (modulo E) lettagxbitstringdctagokwrongaatagok_3_1111111121[color=#558040,
                                                                 issapicrule, role='Constant']:
   [ Let_11111111211( <c(<'tag', 'ok'>), <'wrong', 'a', 'a'>, 'tag', 'ok'> )
   ]
  --[
  Restr_lettagxbitstringdctagokwrongaatagok_3_1111111121_1( ),
  Restr_lettagxbitstringdctagokwrongaatagok_3_1111111121_2( )
  ]->
   [ State_11111111212( ) ]

// process: let <'tag', x.3:bitstring>=d(c(<'tag', 'ok'>), <'wrong', 'a', 'a'>, <'tag', 'ok'>)
rule (modulo E) lettagxbitstringdctagokwrongaatagok_4_1111111121[color=#558040,
                                                                 issapicrule, role='Constant']:
   [ Let_111111112101( <'tag', x.3> ) ] --> [ State_11111111211( x.3 ) ]

restriction Restr_lettagxbitstringdctagokwrongaatagok_5_1111111121_1:
  "∀ x #NOW.
    (Restr_lettagxbitstringdctagokwrongaatagok_5_1111111121_1( x ) @ #NOW) ⇒
    (∀ x.1. (<'tag', x.1> = x) ⇒ (⊥))"
  // safety formula

// process: let <'tag', x.3:bitstring>=d(c(<'tag', 'ok'>), <'wrong', 'a', 'a'>, <'tag', 'ok'>)
rule (modulo E) lettagxbitstringdctagokwrongaatagok_5_1111111121[color=#558040,
                                                                 issapicrule, role='Constant']:
   [ Let_111111112101( destructor.16 ) ]
  --[
  Restr_lettagxbitstringdctagokwrongaatagok_5_1111111121_1( destructor.16 )
  ]->
   [ State_11111111212( ) ]

// process: event Result( 'Constant', x.3:bitstring );
rule (modulo E) eventResultConstantxbitstring_0_11111111211[color=#558040,
                                                            issapicrule, role='Constant']:
   [ State_11111111211( x.3 ) ]
  --[ Result( 'Constant', x.3 ) ]->
   [ State_111111112111( x.3 ) ]

// process: 0
rule (modulo E) p_0_111111112111[color=#558040, issapicrule,
                                 role='Constant']:
   [ State_111111112111( x.3 ) ] --> [ ]

// process: event Failure( 'Constant' );
rule (modulo E) eventFailureConstant_0_11111111212[color=#558040, issapicrule,
                                                   role='Constant']:
   [ State_11111111212( ) ]
  --[ Failure( 'Constant' ) ]->
   [ State_111111112121( ) ]

// process: 0
rule (modulo E) p_0_111111112121[color=#558040, issapicrule,
                                 role='Constant']:
   [ State_111111112121( ) ] --> [ ]

// process: Auxiliary();
rule (modulo E) Auxiliary_0_11111112[color=#ffffff, issapicrule, role='Process']:
   [ State_11111112( ) ] --> [ State_111111121( ) ]

// process: let <'tag', x.4:bitstring>=d(c(<'tag', 'ok'>), <guard, 'a', 'b'>, <'tag', 'ok'>)
rule (modulo E) lettagxbitstringdctagokguardabtagok_0_111111121[color=#448040,
                                                                issapicrule, role='Auxiliary']:
   [ State_111111121( ) ]
  -->
   [ Let_1111111211( <c(<'tag', 'ok'>), <guard, 'a', 'b'>, 'tag', 'ok'> ) ]

// process: let <'tag', x.4:bitstring>=d(c(<'tag', 'ok'>), <guard, 'a', 'b'>, <'tag', 'ok'>)
rule (modulo E) lettagxbitstringdctagokguardabtagok_1_111111121[color=#448040,
                                                                no_derivcheck, issapicrule, role='Auxiliary']:
   [ Let_1111111211( <alt(x.12), <guard, y.12, y.12>, x.12> ) ]
  -->
   [ Let_11111112101( x.12 ) ]

// process: let <'tag', x.4:bitstring>=d(c(<'tag', 'ok'>), <guard, 'a', 'b'>, <'tag', 'ok'>)
rule (modulo E) lettagxbitstringdctagokguardabtagok_2_111111121[color=#448040,
                                                                no_derivcheck, issapicrule, role='Auxiliary']:
   [ Let_1111111211( <c(x.12), <guard, y.12, y.12>, x.12> ) ]
  -->
   [ Let_11111112101( x.12 ) ]

restriction Restr_lettagxbitstringdctagokguardabtagok_3_111111121_1:
  "∀ #NOW.
    (Restr_lettagxbitstringdctagokguardabtagok_3_111111121_1( ) @ #NOW) ⇒
    (∀ x y.
      (<alt(x), <guard, y, y>, x> =
       <c(<'tag', 'ok'>), <guard, 'a', 'b'>, 'tag', 'ok'>) ⇒
      (⊥))"
  // safety formula

restriction Restr_lettagxbitstringdctagokguardabtagok_3_111111121_2:
  "∀ #NOW.
    (Restr_lettagxbitstringdctagokguardabtagok_3_111111121_2( ) @ #NOW) ⇒
    (∀ x y.
      (<c(x), <guard, y, y>, x> =
       <c(<'tag', 'ok'>), <guard, 'a', 'b'>, 'tag', 'ok'>) ⇒
      (⊥))"
  // safety formula

// process: let <'tag', x.4:bitstring>=d(c(<'tag', 'ok'>), <guard, 'a', 'b'>, <'tag', 'ok'>)
rule (modulo E) lettagxbitstringdctagokguardabtagok_3_111111121[color=#448040,
                                                                issapicrule, role='Auxiliary']:
   [ Let_1111111211( <c(<'tag', 'ok'>), <guard, 'a', 'b'>, 'tag', 'ok'> ) ]
  --[
  Restr_lettagxbitstringdctagokguardabtagok_3_111111121_1( ),
  Restr_lettagxbitstringdctagokguardabtagok_3_111111121_2( )
  ]->
   [ State_1111111212( ) ]

// process: let <'tag', x.4:bitstring>=d(c(<'tag', 'ok'>), <guard, 'a', 'b'>, <'tag', 'ok'>)
rule (modulo E) lettagxbitstringdctagokguardabtagok_4_111111121[color=#448040,
                                                                issapicrule, role='Auxiliary']:
   [ Let_11111112101( <'tag', x.4> ) ] --> [ State_1111111211( x.4 ) ]

restriction Restr_lettagxbitstringdctagokguardabtagok_5_111111121_1:
  "∀ x #NOW.
    (Restr_lettagxbitstringdctagokguardabtagok_5_111111121_1( x ) @ #NOW) ⇒
    (∀ x.1. (<'tag', x.1> = x) ⇒ (⊥))"
  // safety formula

// process: let <'tag', x.4:bitstring>=d(c(<'tag', 'ok'>), <guard, 'a', 'b'>, <'tag', 'ok'>)
rule (modulo E) lettagxbitstringdctagokguardabtagok_5_111111121[color=#448040,
                                                                issapicrule, role='Auxiliary']:
   [ Let_11111112101( destructor.17 ) ]
  --[
  Restr_lettagxbitstringdctagokguardabtagok_5_111111121_1( destructor.17 )
  ]->
   [ State_1111111212( ) ]

// process: event Result( 'Auxiliary', x.4:bitstring );
rule (modulo E) eventResultAuxiliaryxbitstring_0_1111111211[color=#448040,
                                                            issapicrule, role='Auxiliary']:
   [ State_1111111211( x.4 ) ]
  --[ Result( 'Auxiliary', x.4 ) ]->
   [ State_11111112111( x.4 ) ]

// process: 0
rule (modulo E) p_0_11111112111[color=#448040, issapicrule,
                                role='Auxiliary']:
   [ State_11111112111( x.4 ) ] --> [ ]

// process: event Failure( 'Auxiliary' );
rule (modulo E) eventFailureAuxiliary_0_1111111212[color=#448040, issapicrule,
                                                   role='Auxiliary']:
   [ State_1111111212( ) ]
  --[ Failure( 'Auxiliary' ) ]->
   [ State_11111112121( ) ]

// process: 0
rule (modulo E) p_0_11111112121[color=#448040, issapicrule,
                                role='Auxiliary']:
   [ State_11111112121( ) ] --> [ ]

// process: Output();
rule (modulo E) Output_0_1111112[color=#ffffff,
                                 issapicrule, role='Process']:
   [ State_1111112( ) ] --> [ State_11111121( ) ]

// process: let <'tag', x.5:bitstring>=d(c(<'tag', 'ok'>), <guard, 'a', 'a'>, <'tag', 'other'>)
rule (modulo E) lettagxbitstringdctagokguardaatagother_0_11111121[color=#407e80,
                                                                  issapicrule, role='Output']:
   [ State_11111121( ) ]
  -->
   [ Let_111111211( <c(<'tag', 'ok'>), <guard, 'a', 'a'>, 'tag', 'other'> )
   ]

// process: let <'tag', x.5:bitstring>=d(c(<'tag', 'ok'>), <guard, 'a', 'a'>, <'tag', 'other'>)
rule (modulo E) lettagxbitstringdctagokguardaatagother_1_11111121[color=#407e80,
                                                                  no_derivcheck, issapicrule, role='Output']:
   [ Let_111111211( <alt(x.12), <guard, y.12, y.12>, x.12> ) ]
  -->
   [ Let_1111112101( x.12 ) ]

// process: let <'tag', x.5:bitstring>=d(c(<'tag', 'ok'>), <guard, 'a', 'a'>, <'tag', 'other'>)
rule (modulo E) lettagxbitstringdctagokguardaatagother_2_11111121[color=#407e80,
                                                                  no_derivcheck, issapicrule, role='Output']:
   [ Let_111111211( <c(x.12), <guard, y.12, y.12>, x.12> ) ]
  -->
   [ Let_1111112101( x.12 ) ]

restriction Restr_lettagxbitstringdctagokguardaatagother_3_11111121_1:
  "∀ #NOW.
    (Restr_lettagxbitstringdctagokguardaatagother_3_11111121_1( ) @ #NOW) ⇒
    (∀ x y.
      (<alt(x), <guard, y, y>, x> =
       <c(<'tag', 'ok'>), <guard, 'a', 'a'>, 'tag', 'other'>) ⇒
      (⊥))"
  // safety formula

restriction Restr_lettagxbitstringdctagokguardaatagother_3_11111121_2:
  "∀ #NOW.
    (Restr_lettagxbitstringdctagokguardaatagother_3_11111121_2( ) @ #NOW) ⇒
    (∀ x y.
      (<c(x), <guard, y, y>, x> =
       <c(<'tag', 'ok'>), <guard, 'a', 'a'>, 'tag', 'other'>) ⇒
      (⊥))"
  // safety formula

// process: let <'tag', x.5:bitstring>=d(c(<'tag', 'ok'>), <guard, 'a', 'a'>, <'tag', 'other'>)
rule (modulo E) lettagxbitstringdctagokguardaatagother_3_11111121[color=#407e80,
                                                                  issapicrule, role='Output']:
   [ Let_111111211( <c(<'tag', 'ok'>), <guard, 'a', 'a'>, 'tag', 'other'> )
   ]
  --[
  Restr_lettagxbitstringdctagokguardaatagother_3_11111121_1( ),
  Restr_lettagxbitstringdctagokguardaatagother_3_11111121_2( )
  ]->
   [ State_111111212( ) ]

// process: let <'tag', x.5:bitstring>=d(c(<'tag', 'ok'>), <guard, 'a', 'a'>, <'tag', 'other'>)
rule (modulo E) lettagxbitstringdctagokguardaatagother_4_11111121[color=#407e80,
                                                                  issapicrule, role='Output']:
   [ Let_1111112101( <'tag', x.5> ) ] --> [ State_111111211( x.5 ) ]

restriction Restr_lettagxbitstringdctagokguardaatagother_5_11111121_1:
  "∀ x #NOW.
    (Restr_lettagxbitstringdctagokguardaatagother_5_11111121_1( x ) @ #NOW) ⇒
    (∀ x.1. (<'tag', x.1> = x) ⇒ (⊥))"
  // safety formula

// process: let <'tag', x.5:bitstring>=d(c(<'tag', 'ok'>), <guard, 'a', 'a'>, <'tag', 'other'>)
rule (modulo E) lettagxbitstringdctagokguardaatagother_5_11111121[color=#407e80,
                                                                  issapicrule, role='Output']:
   [ Let_1111112101( destructor.18 ) ]
  --[
  Restr_lettagxbitstringdctagokguardaatagother_5_11111121_1( destructor.18
  )
  ]->
   [ State_111111212( ) ]

// process: event Result( 'Output', x.5:bitstring );
rule (modulo E) eventResultOutputxbitstring_0_111111211[color=#407e80,
                                                        issapicrule, role='Output']:
   [ State_111111211( x.5 ) ]
  --[ Result( 'Output', x.5 ) ]->
   [ State_1111112111( x.5 ) ]

// process: 0
rule (modulo E) p_0_1111112111[color=#407e80, issapicrule,
                               role='Output']:
   [ State_1111112111( x.5 ) ] --> [ ]

// process: event Failure( 'Output' );
rule (modulo E) eventFailureOutput_0_111111212[color=#407e80, issapicrule,
                                               role='Output']:
   [ State_111111212( ) ]
  --[ Failure( 'Output' ) ]->
   [ State_1111112121( ) ]

// process: 0
rule (modulo E) p_0_1111112121[color=#407e80, issapicrule,
                               role='Output']:
   [ State_1111112121( ) ] --> [ ]

// process: Pattern();
rule (modulo E) Pattern_0_111112[color=#ffffff,
                                 issapicrule, role='Process']:
   [ State_111112( ) ] --> [ State_1111121( ) ]

// process: let <'tag', x.6:bitstring>=d(c(<'wrong', 'ok'>), <guard, 'a', 'a'>, <'wrong', 'ok'>)
rule (modulo E) lettagxbitstringdcwrongokguardaawrongok_0_1111121[color=#805040,
                                                                  issapicrule, role='Pattern']:
   [ State_1111121( ) ]
  -->
   [ Let_11111211( <c(<'wrong', 'ok'>), <guard, 'a', 'a'>, 'wrong', 'ok'> )
   ]

// process: let <'tag', x.6:bitstring>=d(c(<'wrong', 'ok'>), <guard, 'a', 'a'>, <'wrong', 'ok'>)
rule (modulo E) lettagxbitstringdcwrongokguardaawrongok_1_1111121[color=#805040,
                                                                  no_derivcheck, issapicrule, role='Pattern']:
   [ Let_11111211( <alt(x.12), <guard, y.12, y.12>, x.12> ) ]
  -->
   [ Let_111112101( x.12 ) ]

// process: let <'tag', x.6:bitstring>=d(c(<'wrong', 'ok'>), <guard, 'a', 'a'>, <'wrong', 'ok'>)
rule (modulo E) lettagxbitstringdcwrongokguardaawrongok_2_1111121[color=#805040,
                                                                  no_derivcheck, issapicrule, role='Pattern']:
   [ Let_11111211( <c(x.12), <guard, y.12, y.12>, x.12> ) ]
  -->
   [ Let_111112101( x.12 ) ]

restriction Restr_lettagxbitstringdcwrongokguardaawrongok_3_1111121_1:
  "∀ #NOW.
    (Restr_lettagxbitstringdcwrongokguardaawrongok_3_1111121_1( ) @ #NOW) ⇒
    (∀ x y.
      (<alt(x), <guard, y, y>, x> =
       <c(<'wrong', 'ok'>), <guard, 'a', 'a'>, 'wrong', 'ok'>) ⇒
      (⊥))"
  // safety formula

restriction Restr_lettagxbitstringdcwrongokguardaawrongok_3_1111121_2:
  "∀ #NOW.
    (Restr_lettagxbitstringdcwrongokguardaawrongok_3_1111121_2( ) @ #NOW) ⇒
    (∀ x y.
      (<c(x), <guard, y, y>, x> =
       <c(<'wrong', 'ok'>), <guard, 'a', 'a'>, 'wrong', 'ok'>) ⇒
      (⊥))"
  // safety formula

// process: let <'tag', x.6:bitstring>=d(c(<'wrong', 'ok'>), <guard, 'a', 'a'>, <'wrong', 'ok'>)
rule (modulo E) lettagxbitstringdcwrongokguardaawrongok_3_1111121[color=#805040,
                                                                  issapicrule, role='Pattern']:
   [ Let_11111211( <c(<'wrong', 'ok'>), <guard, 'a', 'a'>, 'wrong', 'ok'> )
   ]
  --[
  Restr_lettagxbitstringdcwrongokguardaawrongok_3_1111121_1( ),
  Restr_lettagxbitstringdcwrongokguardaawrongok_3_1111121_2( )
  ]->
   [ State_11111212( ) ]

// process: let <'tag', x.6:bitstring>=d(c(<'wrong', 'ok'>), <guard, 'a', 'a'>, <'wrong', 'ok'>)
rule (modulo E) lettagxbitstringdcwrongokguardaawrongok_4_1111121[color=#805040,
                                                                  issapicrule, role='Pattern']:
   [ Let_111112101( <'tag', x.6> ) ] --> [ State_11111211( x.6 ) ]

restriction Restr_lettagxbitstringdcwrongokguardaawrongok_5_1111121_1:
  "∀ x #NOW.
    (Restr_lettagxbitstringdcwrongokguardaawrongok_5_1111121_1( x ) @ #NOW) ⇒
    (∀ x.1. (<'tag', x.1> = x) ⇒ (⊥))"
  // safety formula

// process: let <'tag', x.6:bitstring>=d(c(<'wrong', 'ok'>), <guard, 'a', 'a'>, <'wrong', 'ok'>)
rule (modulo E) lettagxbitstringdcwrongokguardaawrongok_5_1111121[color=#805040,
                                                                  issapicrule, role='Pattern']:
   [ Let_111112101( destructor.19 ) ]
  --[
  Restr_lettagxbitstringdcwrongokguardaawrongok_5_1111121_1( destructor.19
  )
  ]->
   [ State_11111212( ) ]

// process: event Result( 'Pattern', x.6:bitstring );
rule (modulo E) eventResultPatternxbitstring_0_11111211[color=#805040,
                                                        issapicrule, role='Pattern']:
   [ State_11111211( x.6 ) ]
  --[ Result( 'Pattern', x.6 ) ]->
   [ State_111112111( x.6 ) ]

// process: 0
rule (modulo E) p_0_111112111[color=#805040, issapicrule,
                              role='Pattern']:
   [ State_111112111( x.6 ) ] --> [ ]

// process: event Failure( 'Pattern' );
rule (modulo E) eventFailurePattern_0_11111212[color=#805040, issapicrule,
                                               role='Pattern']:
   [ State_11111212( ) ] --[ Failure( 'Pattern' ) ]-> [ State_111112121( ) ]

// process: 0
rule (modulo E) p_0_111112121[color=#805040, issapicrule,
                              role='Pattern']:
   [ State_111112121( ) ] --> [ ]

// process: Overlap();
rule (modulo E) Overlap_0_11112[color=#ffffff,
                                issapicrule, role='Process']:
   [ State_11112( ) ] --> [ State_111121( ) ]

// process: let <'tag', x.7:bitstring>=overlap(c(<'tag', 'ok'>), guard)
rule (modulo E) lettagxbitstringoverlapctagokguard_0_111121[color=#40806e,
                                                            issapicrule, role='Overlap']:
   [ State_111121( ) ] --> [ Let_1111211( <c(<'tag', 'ok'>), guard> ) ]

// process: let <'tag', x.7:bitstring>=overlap(c(<'tag', 'ok'>), guard)
rule (modulo E) lettagxbitstringoverlapctagokguard_1_111121[color=#40806e,
                                                            no_derivcheck, issapicrule, role='Overlap']:
   [ Let_1111211( <c(x.12), y.12> ) ] --> [ Let_11112101( x.12 ) ]

// process: let <'tag', x.7:bitstring>=overlap(c(<'tag', 'ok'>), guard)
rule (modulo E) lettagxbitstringoverlapctagokguard_2_111121[color=#40806e,
                                                            no_derivcheck, issapicrule, role='Overlap']:
   [ Let_1111211( <c(x.12), guard> ) ] --> [ Let_11112101( x.12 ) ]

restriction Restr_lettagxbitstringoverlapctagokguard_3_111121_1:
  "∀ #NOW.
    (Restr_lettagxbitstringoverlapctagokguard_3_111121_1( ) @ #NOW) ⇒
    (∀ x y. (<c(x), y> = <c(<'tag', 'ok'>), guard>) ⇒ (⊥))"
  // safety formula

restriction Restr_lettagxbitstringoverlapctagokguard_3_111121_2:
  "∀ #NOW.
    (Restr_lettagxbitstringoverlapctagokguard_3_111121_2( ) @ #NOW) ⇒
    (∀ x. (<c(x), guard> = <c(<'tag', 'ok'>), guard>) ⇒ (⊥))"
  // safety formula

// process: let <'tag', x.7:bitstring>=overlap(c(<'tag', 'ok'>), guard)
rule (modulo E) lettagxbitstringoverlapctagokguard_3_111121[color=#40806e,
                                                            issapicrule, role='Overlap']:
   [ Let_1111211( <c(<'tag', 'ok'>), guard> ) ]
  --[
  Restr_lettagxbitstringoverlapctagokguard_3_111121_1( ),
  Restr_lettagxbitstringoverlapctagokguard_3_111121_2( )
  ]->
   [ State_1111212( ) ]

// process: let <'tag', x.7:bitstring>=overlap(c(<'tag', 'ok'>), guard)
rule (modulo E) lettagxbitstringoverlapctagokguard_4_111121[color=#40806e,
                                                            issapicrule, role='Overlap']:
   [ Let_11112101( <'tag', x.7> ) ] --> [ State_1111211( x.7 ) ]

restriction Restr_lettagxbitstringoverlapctagokguard_5_111121_1:
  "∀ x #NOW.
    (Restr_lettagxbitstringoverlapctagokguard_5_111121_1( x ) @ #NOW) ⇒
    (∀ x.1. (<'tag', x.1> = x) ⇒ (⊥))"
  // safety formula

// process: let <'tag', x.7:bitstring>=overlap(c(<'tag', 'ok'>), guard)
rule (modulo E) lettagxbitstringoverlapctagokguard_5_111121[color=#40806e,
                                                            issapicrule, role='Overlap']:
   [ Let_11112101( destructor.20 ) ]
  --[ Restr_lettagxbitstringoverlapctagokguard_5_111121_1( destructor.20 )
  ]->
   [ State_1111212( ) ]

// process: event Result( 'Overlap', x.7:bitstring );
rule (modulo E) eventResultOverlapxbitstring_0_1111211[color=#40806e,
                                                       issapicrule, role='Overlap']:
   [ State_1111211( x.7 ) ]
  --[ Result( 'Overlap', x.7 ) ]->
   [ State_11112111( x.7 ) ]

// process: 0
rule (modulo E) p_0_11112111[color=#40806e, issapicrule,
                             role='Overlap']:
   [ State_11112111( x.7 ) ] --> [ ]

// process: event Failure( 'Overlap' );
rule (modulo E) eventFailureOverlap_0_1111212[color=#40806e, issapicrule,
                                              role='Overlap']:
   [ State_1111212( ) ] --[ Failure( 'Overlap' ) ]-> [ State_11112121( ) ]

// process: 0
rule (modulo E) p_0_11112121[color=#40806e, issapicrule,
                             role='Overlap']:
   [ State_11112121( ) ] --> [ ]

// process: Absent();
rule (modulo E) Absent_0_1112[color=#ffffff,
                              issapicrule, role='Process']:
   [ State_1112( ) ] --> [ State_11121( ) ]

// process: event Failure( 'Absent' );
rule (modulo E) eventFailureAbsent_0_11121[color=#5b8040, issapicrule, role='Absent']:
   [ State_11121( ) ] --[ Failure( 'Absent' ) ]-> [ State_111211( ) ]

// process: 0
rule (modulo E) p_0_111211[color=#5b8040, issapicrule,
                           role='Absent']:
   [ State_111211( ) ] --> [ ]

// process: Nested();
rule (modulo E) Nested_0_112[color=#ffffff,
                             issapicrule, role='Process']:
   [ State_112( ) ] --> [ State_1121( ) ]

// process: event Failure( 'Nested' );
rule (modulo E) eventFailureNested_0_1121[color=#7b4080, issapicrule, role='Nested']:
   [ State_1121( ) ] --[ Failure( 'Nested' ) ]-> [ State_11211( ) ]

// process: 0
rule (modulo E) p_0_11211[color=#7b4080, issapicrule,
                          role='Nested']:
   [ State_11211( ) ] --> [ ]

// process: Bound();
rule (modulo E) Bound_0_12[color=#ffffff,
                           issapicrule, role='Process']:
   [ State_12( ) ] --> [ State_121( ) ]

// process: new x.10;
rule (modulo E) newx_0_121[color=#408052,
                           issapicrule, role='Bound']:
   [ State_121( ), Fr( x.10 ) ] --> [ State_1211( x.10 ) ]

// process: let <'tag', =x.10>=overlap(c(<'tag', x.10>), guard)
rule (modulo E) lettagxoverlapctagxguard_0_1211[color=#408052,
                                                issapicrule, role='Bound']:
   [ State_1211( x.10 ) ]
  -->
   [ Let_12111( <c(<'tag', x.10>), guard>, x.10 ) ]

// process: let <'tag', =x.10>=overlap(c(<'tag', x.10>), guard)
rule (modulo E) lettagxoverlapctagxguard_1_1211[color=#408052,
                                                no_derivcheck, issapicrule, role='Bound']:
   [ Let_12111( <c(x.12), y.12>, x.10 ) ] --> [ Let_121101( x.12, x.10 ) ]

// process: let <'tag', =x.10>=overlap(c(<'tag', x.10>), guard)
rule (modulo E) lettagxoverlapctagxguard_2_1211[color=#408052,
                                                no_derivcheck, issapicrule, role='Bound']:
   [ Let_12111( <c(x.12), guard>, x.10 ) ] --> [ Let_121101( x.12, x.10 ) ]

restriction Restr_lettagxoverlapctagxguard_3_1211_1:
  "∀ x #NOW.
    (Restr_lettagxoverlapctagxguard_3_1211_1( x ) @ #NOW) ⇒
    (∀ x.1 y. (<c(x.1), y> = x) ⇒ (⊥))"
  // safety formula

restriction Restr_lettagxoverlapctagxguard_3_1211_2:
  "∀ x #NOW.
    (Restr_lettagxoverlapctagxguard_3_1211_2( x ) @ #NOW) ⇒
    (∀ x.1. (<c(x.1), guard> = x) ⇒ (⊥))"
  // safety formula

// process: let <'tag', =x.10>=overlap(c(<'tag', x.10>), guard)
rule (modulo E) lettagxoverlapctagxguard_3_1211[color=#408052,
                                                issapicrule, role='Bound']:
   [ Let_12111( <c(<'tag', x.10>), guard>, x.10 ) ]
  --[
  Restr_lettagxoverlapctagxguard_3_1211_1( <c(<'tag', x.10>), guard> ),
  Restr_lettagxoverlapctagxguard_3_1211_2( <c(<'tag', x.10>), guard> )
  ]->
   [ State_12112( x.10 ) ]

// process: let <'tag', =x.10>=overlap(c(<'tag', x.10>), guard)
rule (modulo E) lettagxoverlapctagxguard_4_1211[color=#408052,
                                                issapicrule, role='Bound']:
   [ Let_121101( <'tag', x.10>, x.10 ) ] --> [ State_12111( x.10 ) ]

restriction Restr_lettagxoverlapctagxguard_5_1211_1:
  "∀ x #NOW x.1.
    (Restr_lettagxoverlapctagxguard_5_1211_1( x, x.1 ) @ #NOW) ⇒
    ((x = x.1) ⇒ (⊥))"
  // safety formula

// process: let <'tag', =x.10>=overlap(c(<'tag', x.10>), guard)
rule (modulo E) lettagxoverlapctagxguard_5_1211[color=#408052,
                                                issapicrule, role='Bound']:
   [ Let_121101( destructor.22, x.10 ) ]
  --[
  Restr_lettagxoverlapctagxguard_5_1211_1( <'tag', x.10>, destructor.22 )
  ]->
   [ State_12112( x.10 ) ]

// process: event Bound( x.10 );
rule (modulo E) eventBoundx_0_12111[color=#408052, issapicrule, role='Bound']:
   [ State_12111( x.10 ) ] --[ Bound( x.10 ) ]-> [ State_121111( x.10 ) ]

// process: 0
rule (modulo E) p_0_121111[color=#408052, issapicrule,
                           role='Bound']:
   [ State_121111( x.10 ) ] --> [ ]

// process: event Failure( 'Bound' );
rule (modulo E) eventFailureBound_0_12112[color=#408052, issapicrule, role='Bound']:
   [ State_12112( x.10 ) ]
  --[ Failure( 'Bound' ) ]->
   [ State_121121( x.10 ) ]

// process: 0
rule (modulo E) p_0_121121[color=#408052, issapicrule,
                           role='Bound']:
   [ State_121121( x.10 ) ] --> [ ]

// process: BoundFail();
rule (modulo E) BoundFail_0_2[color=#ffffff,
                              issapicrule, role='Process']:
   [ State_2( ) ] --> [ State_21( ) ]

// process: new x.11;
rule (modulo E) newx_0_21[color=#805e40,
                          issapicrule, role='BoundFail']:
   [ State_21( ), Fr( x.11 ) ] --> [ State_211( x.11 ) ]

// process: let <'tag', =x.11>=overlap(c(<'tag', 'other'>), guard)
rule (modulo E) lettagxoverlapctagotherguard_0_211[color=#805e40,
                                                   issapicrule, role='BoundFail']:
   [ State_211( x.11 ) ]
  -->
   [ Let_2111( <c(<'tag', 'other'>), guard>, x.11 ) ]

// process: let <'tag', =x.11>=overlap(c(<'tag', 'other'>), guard)
rule (modulo E) lettagxoverlapctagotherguard_1_211[color=#805e40,
                                                   no_derivcheck, issapicrule, role='BoundFail']:
   [ Let_2111( <c(x.12), y.12>, x.11 ) ] --> [ Let_21101( x.12, x.11 ) ]

// process: let <'tag', =x.11>=overlap(c(<'tag', 'other'>), guard)
rule (modulo E) lettagxoverlapctagotherguard_2_211[color=#805e40,
                                                   no_derivcheck, issapicrule, role='BoundFail']:
   [ Let_2111( <c(x.12), guard>, x.11 ) ] --> [ Let_21101( x.12, x.11 ) ]

restriction Restr_lettagxoverlapctagotherguard_3_211_1:
  "∀ #NOW.
    (Restr_lettagxoverlapctagotherguard_3_211_1( ) @ #NOW) ⇒
    (∀ x y. (<c(x), y> = <c(<'tag', 'other'>), guard>) ⇒ (⊥))"
  // safety formula

restriction Restr_lettagxoverlapctagotherguard_3_211_2:
  "∀ #NOW.
    (Restr_lettagxoverlapctagotherguard_3_211_2( ) @ #NOW) ⇒
    (∀ x. (<c(x), guard> = <c(<'tag', 'other'>), guard>) ⇒ (⊥))"
  // safety formula

// process: let <'tag', =x.11>=overlap(c(<'tag', 'other'>), guard)
rule (modulo E) lettagxoverlapctagotherguard_3_211[color=#805e40,
                                                   issapicrule, role='BoundFail']:
   [ Let_2111( <c(<'tag', 'other'>), guard>, x.11 ) ]
  --[
  Restr_lettagxoverlapctagotherguard_3_211_1( ),
  Restr_lettagxoverlapctagotherguard_3_211_2( )
  ]->
   [ State_2112( x.11 ) ]

// process: let <'tag', =x.11>=overlap(c(<'tag', 'other'>), guard)
rule (modulo E) lettagxoverlapctagotherguard_4_211[color=#805e40,
                                                   issapicrule, role='BoundFail']:
   [ Let_21101( <'tag', x.11>, x.11 ) ] --> [ State_2111( x.11 ) ]

restriction Restr_lettagxoverlapctagotherguard_5_211_1:
  "∀ x #NOW x.1.
    (Restr_lettagxoverlapctagotherguard_5_211_1( x, x.1 ) @ #NOW) ⇒
    ((x = x.1) ⇒ (⊥))"
  // safety formula

// process: let <'tag', =x.11>=overlap(c(<'tag', 'other'>), guard)
rule (modulo E) lettagxoverlapctagotherguard_5_211[color=#805e40,
                                                   issapicrule, role='BoundFail']:
   [ Let_21101( destructor.23, x.11 ) ]
  --[
  Restr_lettagxoverlapctagotherguard_5_211_1( <'tag', x.11>, destructor.23
  )
  ]->
   [ State_2112( x.11 ) ]

// process: event WrongBound( );
rule (modulo E) eventWrongBound_0_2111[color=#805e40, issapicrule, role='BoundFail']:
   [ State_2111( x.11 ) ] --[ WrongBound( ) ]-> [ State_21111( x.11 ) ]

// process: 0
rule (modulo E) p_0_21111[color=#805e40, issapicrule,
                          role='BoundFail']:
   [ State_21111( x.11 ) ] --> [ ]

// process: event Failure( 'BoundFail' );
rule (modulo E) eventFailureBoundFail_0_2112[color=#805e40, issapicrule,
                                             role='BoundFail']:
   [ State_2112( x.11 ) ]
  --[ Failure( 'BoundFail' ) ]->
   [ State_21121( x.11 ) ]

// process: 0
rule (modulo E) p_0_21121[color=#805e40, issapicrule,
                          role='BoundFail']:
   [ State_21121( x.11 ) ] --> [ ]

restriction single_session:
  "∀ #i #j. ((Init( ) @ #i) ∧ (Init( ) @ #j)) ⇒ (#i = #j)"
  // safety formula

/* All wellformedness checks were successful. */


end
#end_spthy

#tamarin_dylean SoundnessSapicDestructorPatterns.deep as SoundnessSapicDestructorPatterns.Replay
