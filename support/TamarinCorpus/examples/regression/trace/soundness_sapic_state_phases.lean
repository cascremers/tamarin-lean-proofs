-- The theory of `examples/regression/trace/soundness-sapic-state-phases.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `soundness-sapic-state-phases.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory SoundnessSapicStatePhases

begin

// Function signature and definition of the equational theory E

functions: fst/1, pair/2, snd/1
equations: fst(<x.1, x.2>) = x.1, snd(<x.1, x.2>) = x.2

heuristic: p

lemma left_branch:
  exists-trace "∃ #i. Branch( 'left', 'left' ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ #i. (Branch( 'left', 'left' ) @ #i)"
*/
by sorry

lemma right_branch:
  exists-trace "∃ #i. Branch( 'right', 'right' ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ #i. (Branch( 'right', 'right' ) @ #i)"
*/
by sorry

lemma branch_value:
  all-traces "∀ label v #i. (Branch( label, v ) @ #i) ⇒ (label = v)"
/*
guarded formula characterizing all counter-examples:
"∃ label v #i. (Branch( label, v ) @ #i) ∧ ¬(label = v)"
*/
by sorry

lemma parallel_completed:
  exists-trace
  "∃ #i #j.
    (Parallel( 'left', 'value' ) @ #i) ∧ (Parallel( 'right', 'value' ) @ #j)"
/*
guarded formula characterizing all satisfying traces:
"∃ #i #j.
  (Parallel( 'left', 'value' ) @ #i) ∧ (Parallel( 'right', 'value' ) @ #j)"
*/
by sorry

lemma parallel_value:
  all-traces "∀ label v #i. (Parallel( label, v ) @ #i) ⇒ (v = 'value')"
/*
guarded formula characterizing all counter-examples:
"∃ label v #i. (Parallel( label, v ) @ #i) ∧ ¬(v = 'value')"
*/
by sorry

lemma stopped_reachable:
  exists-trace "∃ #i. Stopped( 'value' ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ #i. (Stopped( 'value' ) @ #i)"
*/
by sorry

lemma stopped_value:
  all-traces "∀ v #i. (Stopped( v ) @ #i) ⇒ (v = 'value')"
/*
guarded formula characterizing all counter-examples:
"∃ v #i. (Stopped( v ) @ #i) ∧ ¬(v = 'value')"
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

// process: Branch();
rule (modulo E) Branch_0_11[color=#ffffff,
                            issapicrule, role='Process']:
   [ State_11( ) ] --> [ State_111( ) ]

// process: new s.1;
rule (modulo E) news_0_111[color=#404d80,
                           issapicrule, role='Branch']:
   [ State_111( ), Fr( s.1 ) ] --> [ State_1111( s.1 ) ]

// process: new StateChannel:channel;
rule (modulo E) newStateChannelchannel_0_1111[color=#ffffff, issapicrule,
                                              role='Process']:
   [ State_1111( s.1 ), Fr( StateChannel ) ]
  -->
   [ State_11111( StateChannel, s.1 ) ]

// process: in(choice.1);
rule (modulo E) inchoice_0_11111[color=#404d80,
                                 issapicrule, role='Branch']:
   [ State_11111( StateChannel, s.1 ), In( choice.1 ) ]
  -->
   [ State_111111( StateChannel, choice.1, s.1 ) ]

// process: if choice.1='left'
rule (modulo E) ifchoiceleft_0_111111[color=#404d80, issapicrule, role='Branch']:
   [ State_111111( StateChannel, choice.1, s.1 ) ]
  --[ Pred_Eq( choice.1, 'left' ) ]->
   [ State_1111111( StateChannel, choice.1, s.1 ) ]

// process: if choice.1='left'
rule (modulo E) ifchoiceleft_1_111111[color=#404d80, issapicrule, role='Branch']:
   [ State_111111( StateChannel, choice.1, s.1 ) ]
  --[ Pred_Not_Eq( choice.1, 'left' ) ]->
   [ State_1111112( StateChannel, choice.1, s.1 ) ]

// process: insert s.1,'left';
rule (modulo E) insertsleft_0_1111111[color=#404d80, issapicrule, role='Branch']:
   [ State_1111111( StateChannel, choice.1, s.1 ) ]
  -->
   [
   State_11111111( StateChannel, choice.1, s.1 ), L_PureState( s.1, 'left' )
   ]

// process: lock s.1;
rule (modulo E) locks_0_11111111[color=#404d80,
                                 issapicrule, role='Branch']:
   [ State_11111111( StateChannel, choice.1, s.1 ) ]
  -->
   [ State_111111111( StateChannel, choice.1, s.1 ) ]

// process: lookup s.1 as v.1
rule (modulo E) lookupsasv_0_111111111[color=#404d80, no_derivcheck, issapicrule,
                                       role='Branch']:
   [
   State_111111111( StateChannel, choice.1, s.1 ), L_PureState( s.1, v.1 ),
   Fr( lock )
   ]
  -->
   [
   State_1111111111( StateChannel, lock, choice.1, s.1, v.1 ),
   L_CellLocked( s.1, lock )
   ]

// process: event Branch( 'left', v.1 );
rule (modulo E) eventBranchleftv_0_1111111111[color=#404d80, issapicrule,
                                              role='Branch']:
   [ State_1111111111( StateChannel, lock, choice.1, s.1, v.1 ) ]
  --[ Branch( 'left', v.1 ) ]->
   [ State_11111111111( StateChannel, lock, choice.1, s.1, v.1 ) ]

// process: 0
rule (modulo E) p_0_11111111111[color=#404d80, issapicrule,
                                role='Branch']:
   [ State_11111111111( StateChannel, lock, choice.1, s.1, v.1 ) ] --> [ ]

// process: insert s.1,'right';
rule (modulo E) insertsright_0_1111112[color=#404d80, issapicrule, role='Branch']:
   [ State_1111112( StateChannel, choice.1, s.1 ) ]
  -->
   [
   State_11111121( StateChannel, choice.1, s.1 ),
   L_PureState( s.1, 'right' )
   ]

// process: lock s.1;
rule (modulo E) locks_0_11111121[color=#404d80,
                                 issapicrule, role='Branch']:
   [ State_11111121( StateChannel, choice.1, s.1 ) ]
  -->
   [ State_111111211( StateChannel, choice.1, s.1 ) ]

// process: lookup s.1 as v.2
rule (modulo E) lookupsasv_0_111111211[color=#404d80, no_derivcheck, issapicrule,
                                       role='Branch']:
   [
   State_111111211( StateChannel, choice.1, s.1 ), L_PureState( s.1, v.2 ),
   Fr( lock.1 )
   ]
  -->
   [
   State_1111112111( StateChannel, choice.1, lock.1, s.1, v.2 ),
   L_CellLocked( s.1, lock.1 )
   ]

// process: event Branch( 'right', v.2 );
rule (modulo E) eventBranchrightv_0_1111112111[color=#404d80, issapicrule,
                                               role='Branch']:
   [ State_1111112111( StateChannel, choice.1, lock.1, s.1, v.2 ) ]
  --[ Branch( 'right', v.2 ) ]->
   [ State_11111121111( StateChannel, choice.1, lock.1, s.1, v.2 ) ]

// process: 0
rule (modulo E) p_0_11111121111[color=#404d80, issapicrule,
                                role='Branch']:
   [ State_11111121111( StateChannel, choice.1, lock.1, s.1, v.2 ) ] --> [ ]

// process: Parallel();
rule (modulo E) Parallel_0_12[color=#ffffff,
                              issapicrule, role='Process']:
   [ State_12( ) ] --> [ State_121( ) ]

// process: new s.2;
rule (modulo E) news_0_121[color=#807940,
                           issapicrule, role='Parallel']:
   [ State_121( ), Fr( s.2 ) ] --> [ State_1211( s.2 ) ]

// process: new StateChannel.1:channel;
rule (modulo E) newStateChannelchannel_0_1211[color=#ffffff, issapicrule,
                                              role='Process']:
   [ State_1211( s.2 ), Fr( StateChannel.1 ) ]
  -->
   [ State_12111( StateChannel.1, s.2 ) ]

// process: insert s.2,'value';
rule (modulo E) insertsvalue_0_12111[color=#807940, issapicrule, role='Parallel']:
   [ State_12111( StateChannel.1, s.2 ) ]
  -->
   [ State_121111( StateChannel.1, s.2 ), L_PureState( s.2, 'value' ) ]

// process: |
rule (modulo E) p_0_121111[color=#807940, issapicrule,
                           role='Parallel']:
   [ State_121111( StateChannel.1, s.2 ) ]
  -->
   [
   State_1211111( StateChannel.1, s.2 ),
   State_1211112( StateChannel.1, s.2 )
   ]

// process: lock s.2;
rule (modulo E) locks_0_1211111[color=#807940,
                                issapicrule, role='Parallel']:
   [ State_1211111( StateChannel.1, s.2 ) ]
  -->
   [ State_12111111( StateChannel.1, s.2 ) ]

// process: lookup s.2 as v.3
rule (modulo E) lookupsasv_0_12111111[color=#807940, no_derivcheck, issapicrule,
                                      role='Parallel']:
   [
   State_12111111( StateChannel.1, s.2 ), L_PureState( s.2, v.3 ),
   Fr( lock.2 )
   ]
  -->
   [
   State_121111111( StateChannel.1, lock.2, s.2, v.3 ),
   L_CellLocked( s.2, lock.2 )
   ]

// process: event Parallel( 'left', v.3 );
rule (modulo E) eventParallelleftv_0_121111111[color=#807940, issapicrule,
                                               role='Parallel']:
   [ State_121111111( StateChannel.1, lock.2, s.2, v.3 ) ]
  --[ Parallel( 'left', v.3 ) ]->
   [ State_1211111111( StateChannel.1, lock.2, s.2, v.3 ) ]

// process: insert s.2,v.3;
rule (modulo E) insertsv_0_1211111111[color=#807940, issapicrule, role='Parallel']:
   [
   State_1211111111( StateChannel.1, lock.2, s.2, v.3 ),
   L_CellLocked( s.2, lock.2 )
   ]
  -->
   [
   State_12111111111( StateChannel.1, lock.2, s.2, v.3 ),
   L_PureState( s.2, v.3 )
   ]

// process: unlock s.2;
rule (modulo E) unlocks_0_12111111111[color=#807940, issapicrule, role='Parallel']:
   [ State_12111111111( StateChannel.1, lock.2, s.2, v.3 ) ]
  -->
   [ State_121111111111( StateChannel.1, lock.2, s.2, v.3 ) ]

// process: 0
rule (modulo E) p_0_121111111111[color=#807940, issapicrule,
                                 role='Parallel']:
   [ State_121111111111( StateChannel.1, lock.2, s.2, v.3 ) ] --> [ ]

// process: lock s.2;
rule (modulo E) locks_0_1211112[color=#807940,
                                issapicrule, role='Parallel']:
   [ State_1211112( StateChannel.1, s.2 ) ]
  -->
   [ State_12111121( StateChannel.1, s.2 ) ]

// process: lookup s.2 as v.4
rule (modulo E) lookupsasv_0_12111121[color=#807940, no_derivcheck, issapicrule,
                                      role='Parallel']:
   [
   State_12111121( StateChannel.1, s.2 ), L_PureState( s.2, v.4 ),
   Fr( lock.3 )
   ]
  -->
   [
   State_121111211( StateChannel.1, s.2, lock.3, v.4 ),
   L_CellLocked( s.2, lock.3 )
   ]

// process: event Parallel( 'right', v.4 );
rule (modulo E) eventParallelrightv_0_121111211[color=#807940, issapicrule,
                                                role='Parallel']:
   [ State_121111211( StateChannel.1, s.2, lock.3, v.4 ) ]
  --[ Parallel( 'right', v.4 ) ]->
   [ State_1211112111( StateChannel.1, s.2, lock.3, v.4 ) ]

// process: insert s.2,v.4;
rule (modulo E) insertsv_0_1211112111[color=#807940, issapicrule, role='Parallel']:
   [
   State_1211112111( StateChannel.1, s.2, lock.3, v.4 ),
   L_CellLocked( s.2, lock.3 )
   ]
  -->
   [
   State_12111121111( StateChannel.1, s.2, lock.3, v.4 ),
   L_PureState( s.2, v.4 )
   ]

// process: unlock s.2;
rule (modulo E) unlocks_0_12111121111[color=#807940, issapicrule, role='Parallel']:
   [ State_12111121111( StateChannel.1, s.2, lock.3, v.4 ) ]
  -->
   [ State_121111211111( StateChannel.1, s.2, lock.3, v.4 ) ]

// process: 0
rule (modulo E) p_0_121111211111[color=#807940, issapicrule,
                                 role='Parallel']:
   [ State_121111211111( StateChannel.1, s.2, lock.3, v.4 ) ] --> [ ]

// process: StopLocked();
rule (modulo E) StopLocked_0_2[color=#ffffff,
                               issapicrule, role='Process']:
   [ State_2( ) ] --> [ State_21( ) ]

// process: new s.3;
rule (modulo E) news_0_21[color=#578040, issapicrule,
                          role='StopLocked']:
   [ State_21( ), Fr( s.3 ) ] --> [ State_211( s.3 ) ]

// process: new StateChannel.2:channel;
rule (modulo E) newStateChannelchannel_0_211[color=#ffffff, issapicrule,
                                             role='Process']:
   [ State_211( s.3 ), Fr( StateChannel.2 ) ]
  -->
   [ State_2111( StateChannel.2, s.3 ) ]

// process: insert s.3,'value';
rule (modulo E) insertsvalue_0_2111[color=#578040, issapicrule, role='StopLocked']:
   [ State_2111( StateChannel.2, s.3 ) ]
  -->
   [ State_21111( StateChannel.2, s.3 ), L_PureState( s.3, 'value' ) ]

// process: lock s.3;
rule (modulo E) locks_0_21111[color=#578040,
                              issapicrule, role='StopLocked']:
   [ State_21111( StateChannel.2, s.3 ) ]
  -->
   [ State_211111( StateChannel.2, s.3 ) ]

// process: lookup s.3 as v.5
rule (modulo E) lookupsasv_0_211111[color=#578040, no_derivcheck, issapicrule,
                                    role='StopLocked']:
   [
   State_211111( StateChannel.2, s.3 ), L_PureState( s.3, v.5 ),
   Fr( lock.4 )
   ]
  -->
   [
   State_2111111( StateChannel.2, s.3, lock.4, v.5 ),
   L_CellLocked( s.3, lock.4 )
   ]

// process: event Stopped( v.5 );
rule (modulo E) eventStoppedv_0_2111111[color=#578040, issapicrule, role='StopLocked']:
   [ State_2111111( StateChannel.2, s.3, lock.4, v.5 ) ]
  --[ Stopped( v.5 ) ]->
   [ State_21111111( StateChannel.2, s.3, lock.4, v.5 ) ]

// process: 0
rule (modulo E) p_0_21111111[color=#578040, issapicrule,
                             role='StopLocked']:
   [ State_21111111( StateChannel.2, s.3, lock.4, v.5 ) ] --> [ ]

restriction predicate_eq:
  "∀ #i a b. (Pred_Eq( a, b ) @ #i) ⇒ (a = b)"
  // safety formula

restriction predicate_not_eq:
  "∀ #i a b. (Pred_Not_Eq( a, b ) @ #i) ⇒ (¬(a = b))"
  // safety formula

restriction single_session:
  "∀ #i #j. ((Init( ) @ #i) ∧ (Init( ) @ #j)) ⇒ (#i = #j)"
  // safety formula

/* All wellformedness checks were successful. */


end
#end_spthy

#tamarin_dylean SoundnessSapicStatePhases.deep as SoundnessSapicStatePhases.Replay
