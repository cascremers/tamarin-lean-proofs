-- The theory of `examples/regression/trace/soundness-sapic-destructor-generated-binders.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `soundness-sapic-destructor-generated-binders.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory SoundnessSapicDestructorGeneratedBinders

begin

// Function signature and definition of the equational theory E

functions: d/1 [destructor], e/1 [destructor], fst/1, pair/2, snd/1
equations:
    d(<x, StateChannel>) = x,
    e(<x, lock>) = x,
    fst(<x.1, x.2>) = x.1,
    snd(<x.1, x.2>) = x.2

heuristic: p

lemma state_success_reachable:
  exists-trace "∃ #i. Success( 'state', 'ok' ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ #i. (Success( 'state', 'ok' ) @ #i)"
*/
by sorry

lemma lock_success_reachable:
  exists-trace "∃ #i. Success( 'lock', 'ok' ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ #i. (Success( 'lock', 'ok' ) @ #i)"
*/
by sorry

lemma no_state_success:
  all-traces "∀ y #i. (Success( 'state', y ) @ #i) ⇒ (⊥)"
/*
guarded formula characterizing all counter-examples:
"∃ y #i. (Success( 'state', y ) @ #i)"
*/
by sorry

lemma no_lock_success:
  all-traces "∀ z #i. (Success( 'lock', z ) @ #i) ⇒ (⊥)"
/*
guarded formula characterizing all counter-examples:
"∃ z #i. (Success( 'lock', z ) @ #i)"
*/
by sorry

lemma state_failure_unreachable:
  all-traces "∀ #i. (Fail( 'state' ) @ #i) ⇒ (⊥)"
/*
guarded formula characterizing all counter-examples:
"∃ #i. (Fail( 'state' ) @ #i)"
*/
by sorry

lemma lock_failure_unreachable:
  all-traces "∀ #i. (Fail( 'lock' ) @ #i) ⇒ (⊥)"
/*
guarded formula characterizing all counter-examples:
"∃ #i. (Fail( 'lock' ) @ #i)"
*/
by sorry

// process: new StateChannel.5:channel;
rule (modulo E) Init[color=#ffffff, issapicrule, role='Process']:
   [ ] --[ Init( ) ]-> [ State_( ) ]

// process: new StateChannel.5:channel;
rule (modulo E) newStateChannelchannel_0_[color=#ffffff, issapicrule, role='Process']:
   [ State_( ), Fr( StateChannel.5 ) ] --> [ State_1( StateChannel.5 ) ]

// process: new StateChannel.4:channel;
rule (modulo E) newStateChannelchannel_0_1[color=#ffffff, issapicrule,
                                           role='Process']:
   [ State_1( StateChannel.5 ), Fr( StateChannel.4 ) ]
  -->
   [ State_11( StateChannel.4, StateChannel.5 ) ]

// process: new StateChannel.3:channel;
rule (modulo E) newStateChannelchannel_0_11[color=#ffffff, issapicrule,
                                            role='Process']:
   [ State_11( StateChannel.4, StateChannel.5 ), Fr( StateChannel.3 ) ]
  -->
   [ State_111( StateChannel.3, StateChannel.4, StateChannel.5 ) ]

// process: |
rule (modulo E) p_0_111[color=#ffffff, issapicrule,
                        role='Process']:
   [ State_111( StateChannel.3, StateChannel.4, StateChannel.5 ) ]
  -->
   [
   State_1111( StateChannel.3, StateChannel.4, StateChannel.5 ),
   State_1112( StateChannel.3, StateChannel.4, StateChannel.5 )
   ]

// process: new StateChannel.1;
rule (modulo E) newStateChannel_0_1111[color=#ffffff, issapicrule, role='Process']:
   [
   State_1111( StateChannel.3, StateChannel.4, StateChannel.5 ),
   Fr( StateChannel.1 )
   ]
  -->
   [
   State_11111( StateChannel.1, StateChannel.3, StateChannel.4,
                StateChannel.5
   )
   ]

// process: new StateChannel.6:channel;
rule (modulo E) newStateChannelchannel_0_11111[color=#ffffff, issapicrule,
                                               role='Process']:
   [
   State_11111( StateChannel.1, StateChannel.3, StateChannel.4,
                StateChannel.5
   ),
   Fr( StateChannel.6 )
   ]
  -->
   [
   State_111111( StateChannel.1, StateChannel.3, StateChannel.4,
                 StateChannel.5, StateChannel.6
   )
   ]

// process: insert StateChannel.1,'value';
rule (modulo E) insertStateChannelvalue_0_111111[color=#ffffff, issapicrule,
                                                 role='Process']:
   [
   State_111111( StateChannel.1, StateChannel.3, StateChannel.4,
                 StateChannel.5, StateChannel.6
   )
   ]
  -->
   [
   State_1111111( StateChannel.1, StateChannel.3, StateChannel.4,
                  StateChannel.5, StateChannel.6
   ),
   L_PureState( StateChannel.1, 'value' )
   ]

// process: let y.1=d(<'ok', 'tag'>)
rule (modulo E) letydoktag_0_1111111[color=#ffffff, issapicrule, role='Process']:
   [
   State_1111111( StateChannel.1, StateChannel.3, StateChannel.4,
                  StateChannel.5, StateChannel.6
   )
   ]
  -->
   [
   Let_11111111( <'ok', 'tag'>, StateChannel.1, StateChannel.3,
                 StateChannel.4, StateChannel.5, StateChannel.6
   )
   ]

// process: let y.1=d(<'ok', 'tag'>)
rule (modulo E) letydoktag_1_1111111[color=#ffffff, no_derivcheck, issapicrule,
                                     role='Process']:
   [
   Let_11111111( <x.2, StateChannel.2>, StateChannel.1, StateChannel.3,
                 StateChannel.4, StateChannel.5, StateChannel.6
   )
   ]
  -->
   [
   Let_111111101( x.2, StateChannel.1, StateChannel.3, StateChannel.4,
                  StateChannel.5, StateChannel.6
   )
   ]

restriction Restr_letydoktag_2_1111111_1:
  "∀ #NOW.
    (Restr_letydoktag_2_1111111_1( ) @ #NOW) ⇒
    (∀ StateChannel x. (<x, StateChannel> = <'ok', 'tag'>) ⇒ (⊥))"
  // safety formula

// process: let y.1=d(<'ok', 'tag'>)
rule (modulo E) letydoktag_2_1111111[color=#ffffff, issapicrule, role='Process']:
   [
   Let_11111111( <'ok', 'tag'>, StateChannel.1, StateChannel.3,
                 StateChannel.4, StateChannel.5, StateChannel.6
   )
   ]
  --[ Restr_letydoktag_2_1111111_1( ) ]->
   [
   State_11111112( StateChannel.1, StateChannel.3, StateChannel.4,
                   StateChannel.5, StateChannel.6
   )
   ]

// process: let y.1=d(<'ok', 'tag'>)
rule (modulo E) letydoktag_3_1111111[color=#ffffff, issapicrule, role='Process']:
   [
   Let_111111101( y.1, StateChannel.1, StateChannel.3, StateChannel.4,
                  StateChannel.5, StateChannel.6
   )
   ]
  -->
   [
   State_11111111( StateChannel.1, y.1, StateChannel.3, StateChannel.4,
                   StateChannel.5, StateChannel.6
   )
   ]

restriction Restr_letydoktag_4_1111111_1:
  "∀ x #NOW.
    (Restr_letydoktag_4_1111111_1( x ) @ #NOW) ⇒ (∀ y. (y = x) ⇒ (⊥))"
  // safety formula

// process: let y.1=d(<'ok', 'tag'>)
rule (modulo E) letydoktag_4_1111111[color=#ffffff, issapicrule, role='Process']:
   [
   Let_111111101( destructor.4, StateChannel.1, StateChannel.3,
                  StateChannel.4, StateChannel.5, StateChannel.6
   )
   ]
  --[ Restr_letydoktag_4_1111111_1( destructor.4 ) ]->
   [
   State_11111112( StateChannel.1, StateChannel.3, StateChannel.4,
                   StateChannel.5, StateChannel.6
   )
   ]

// process: event Success( 'state', y.1 );
rule (modulo E) eventSuccessstatey_0_11111111[color=#ffffff, issapicrule,
                                              role='Process']:
   [
   State_11111111( StateChannel.1, y.1, StateChannel.3, StateChannel.4,
                   StateChannel.5, StateChannel.6
   )
   ]
  --[ Success( 'state', y.1 ) ]->
   [
   State_111111111( StateChannel.1, y.1, StateChannel.3, StateChannel.4,
                    StateChannel.5, StateChannel.6
   )
   ]

// process: 0
rule (modulo E) p_0_111111111[color=#ffffff, issapicrule,
                              role='Process']:
   [
   State_111111111( StateChannel.1, y.1, StateChannel.3, StateChannel.4,
                    StateChannel.5, StateChannel.6
   )
   ]
  -->
   [ ]

// process: event Fail( 'state' );
rule (modulo E) eventFailstate_0_11111112[color=#ffffff, issapicrule, role='Process']:
   [
   State_11111112( StateChannel.1, StateChannel.3, StateChannel.4,
                   StateChannel.5, StateChannel.6
   )
   ]
  --[ Fail( 'state' ) ]->
   [
   State_111111121( StateChannel.1, StateChannel.3, StateChannel.4,
                    StateChannel.5, StateChannel.6
   )
   ]

// process: 0
rule (modulo E) p_0_111111121[color=#ffffff, issapicrule,
                              role='Process']:
   [
   State_111111121( StateChannel.1, StateChannel.3, StateChannel.4,
                    StateChannel.5, StateChannel.6
   )
   ]
  -->
   [ ]

// process: lock 'a';
rule (modulo E) locka_0_1112[color=#ffffff,
                             issapicrule, role='Process']:
   [
   State_1112( StateChannel.3, StateChannel.4, StateChannel.5 ),
   Fr( lock.3 )
   ]
  --[ Lock_3( '3', lock.3, 'a' ), Lock( '3', lock.3, 'a' ) ]->
   [ State_11121( StateChannel.3, lock.3, StateChannel.4, StateChannel.5 ) ]

// process: lock 'b';
rule (modulo E) lockb_0_11121[color=#ffffff,
                              issapicrule, role='Process']:
   [
   State_11121( StateChannel.3, lock.3, StateChannel.4, StateChannel.5 ),
   Fr( lock.4 )
   ]
  --[ Lock_4( '4', lock.4, 'b' ), Lock( '4', lock.4, 'b' ) ]->
   [
   State_111211( StateChannel.3, lock.3, StateChannel.4, lock.4,
                 StateChannel.5
   )
   ]

// process: lock 'c';
rule (modulo E) lockc_0_111211[color=#ffffff,
                               issapicrule, role='Process']:
   [
   State_111211( StateChannel.3, lock.3, StateChannel.4, lock.4,
                 StateChannel.5
   ),
   Fr( lock.5 )
   ]
  --[ Lock_5( '5', lock.5, 'c' ), Lock( '5', lock.5, 'c' ) ]->
   [
   State_1112111( StateChannel.3, lock.3, StateChannel.4, lock.4,
                  StateChannel.5, lock.5
   )
   ]

// process: let z.1=e(<'ok', 'tag'>)
rule (modulo E) letzeoktag_0_1112111[color=#ffffff, issapicrule, role='Process']:
   [
   State_1112111( StateChannel.3, lock.3, StateChannel.4, lock.4,
                  StateChannel.5, lock.5
   )
   ]
  -->
   [
   Let_11121111( <'ok', 'tag'>, StateChannel.3, lock.3, StateChannel.4,
                 lock.4, StateChannel.5, lock.5
   )
   ]

// process: let z.1=e(<'ok', 'tag'>)
rule (modulo E) letzeoktag_1_1112111[color=#ffffff, no_derivcheck, issapicrule,
                                     role='Process']:
   [
   Let_11121111( <x.2, lock.2>, StateChannel.3, lock.3, StateChannel.4,
                 lock.4, StateChannel.5, lock.5
   )
   ]
  -->
   [
   Let_111211101( x.2, StateChannel.3, lock.3, StateChannel.4, lock.4,
                  StateChannel.5, lock.5
   )
   ]

restriction Restr_letzeoktag_2_1112111_1:
  "∀ #NOW.
    (Restr_letzeoktag_2_1112111_1( ) @ #NOW) ⇒
    (∀ lock x. (<x, lock> = <'ok', 'tag'>) ⇒ (⊥))"
  // safety formula

// process: let z.1=e(<'ok', 'tag'>)
rule (modulo E) letzeoktag_2_1112111[color=#ffffff, issapicrule, role='Process']:
   [
   Let_11121111( <'ok', 'tag'>, StateChannel.3, lock.3, StateChannel.4,
                 lock.4, StateChannel.5, lock.5
   )
   ]
  --[ Restr_letzeoktag_2_1112111_1( ) ]->
   [
   State_11121112( StateChannel.3, lock.3, StateChannel.4, lock.4,
                   StateChannel.5, lock.5
   )
   ]

// process: let z.1=e(<'ok', 'tag'>)
rule (modulo E) letzeoktag_3_1112111[color=#ffffff, issapicrule, role='Process']:
   [
   Let_111211101( z.1, StateChannel.3, lock.3, StateChannel.4, lock.4,
                  StateChannel.5, lock.5
   )
   ]
  -->
   [
   State_11121111( z.1, StateChannel.3, lock.3, StateChannel.4, lock.4,
                   StateChannel.5, lock.5
   )
   ]

restriction Restr_letzeoktag_4_1112111_1:
  "∀ x #NOW.
    (Restr_letzeoktag_4_1112111_1( x ) @ #NOW) ⇒ (∀ z. (z = x) ⇒ (⊥))"
  // safety formula

// process: let z.1=e(<'ok', 'tag'>)
rule (modulo E) letzeoktag_4_1112111[color=#ffffff, issapicrule, role='Process']:
   [
   Let_111211101( destructor.5, StateChannel.3, lock.3, StateChannel.4,
                  lock.4, StateChannel.5, lock.5
   )
   ]
  --[ Restr_letzeoktag_4_1112111_1( destructor.5 ) ]->
   [
   State_11121112( StateChannel.3, lock.3, StateChannel.4, lock.4,
                   StateChannel.5, lock.5
   )
   ]

// process: event Success( 'lock', z.1 );
rule (modulo E) eventSuccesslockz_0_11121111[color=#ffffff, issapicrule,
                                             role='Process']:
   [
   State_11121111( z.1, StateChannel.3, lock.3, StateChannel.4, lock.4,
                   StateChannel.5, lock.5
   )
   ]
  --[ Success( 'lock', z.1 ) ]->
   [
   State_111211111( z.1, StateChannel.3, lock.3, StateChannel.4, lock.4,
                    StateChannel.5, lock.5
   )
   ]

// process: 0
rule (modulo E) p_0_111211111[color=#ffffff, issapicrule,
                              role='Process']:
   [
   State_111211111( z.1, StateChannel.3, lock.3, StateChannel.4, lock.4,
                    StateChannel.5, lock.5
   )
   ]
  -->
   [ ]

// process: event Fail( 'lock' );
rule (modulo E) eventFaillock_0_11121112[color=#ffffff, issapicrule, role='Process']:
   [
   State_11121112( StateChannel.3, lock.3, StateChannel.4, lock.4,
                   StateChannel.5, lock.5
   )
   ]
  --[ Fail( 'lock' ) ]->
   [
   State_111211121( StateChannel.3, lock.3, StateChannel.4, lock.4,
                    StateChannel.5, lock.5
   )
   ]

// process: 0
rule (modulo E) p_0_111211121[color=#ffffff, issapicrule,
                              role='Process']:
   [
   State_111211121( StateChannel.3, lock.3, StateChannel.4, lock.4,
                    StateChannel.5, lock.5
   )
   ]
  -->
   [ ]

restriction single_session:
  "∀ #i #j. ((Init( ) @ #i) ∧ (Init( ) @ #j)) ⇒ (#i = #j)"
  // safety formula

restriction locking_3:
  "∀ p pp l x lp #t1 #t3.
    ((Lock_3( p, l, x ) @ #t1) ∧ (Lock( pp, lp, x ) @ #t3)) ⇒
    ((#t3 < #t1) ∨ (#t1 = #t3))"
  // safety formula

restriction locking_4:
  "∀ p pp l x lp #t1 #t3.
    ((Lock_4( p, l, x ) @ #t1) ∧ (Lock( pp, lp, x ) @ #t3)) ⇒
    ((#t3 < #t1) ∨ (#t1 = #t3))"
  // safety formula

restriction locking_5:
  "∀ p pp l x lp #t1 #t3.
    ((Lock_5( p, l, x ) @ #t1) ∧ (Lock( pp, lp, x ) @ #t3)) ⇒
    ((#t3 < #t1) ∨ (#t1 = #t3))"
  // safety formula

/* All wellformedness checks were successful. */


end
#end_spthy

#tamarin_dylean SoundnessSapicDestructorGeneratedBinders.deep as SoundnessSapicDestructorGeneratedBinders.Replay
