-- The theory of `examples/regression/trace/soundness-sapic-state-supported.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `soundness-sapic-state-supported.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory SoundnessSapicStateSupported

begin

// Function signature and definition of the equational theory E

functions: fst/1, pair/2, snd/1
equations: fst(<x.1, x.2>) = x.1, snd(<x.1, x.2>) = x.2

heuristic: p

lemma initial_value:
  all-traces "∀ v #i. (Before( v ) @ #i) ⇒ (v = '0')"
/*
guarded formula characterizing all counter-examples:
"∃ v #i. (Before( v ) @ #i) ∧ ¬(v = '0')"
*/
by sorry

lemma updated_value:
  all-traces "∀ w #i. (After( w ) @ #i) ⇒ (w = '1')"
/*
guarded formula characterizing all counter-examples:
"∃ w #i. (After( w ) @ #i) ∧ ¬(w = '1')"
*/
by sorry

lemma completed:
  exists-trace
  "∃ #i #j. ((Before( '0' ) @ #i) ∧ (After( '1' ) @ #j)) ∧ (#i < #j)"
/*
guarded formula characterizing all satisfying traces:
"∃ #i #j. (Before( '0' ) @ #i) ∧ (After( '1' ) @ #j) ∧ #i < #j"
*/
by sorry

// process: new s.1;
rule (modulo E) Init[color=#ffffff, issapicrule,
                     role='Process']:
   [ ] --[ Init( ) ]-> [ State_( ) ]

// process: new s.1;
rule (modulo E) news_0_[color=#ffffff, issapicrule,
                        role='Process']:
   [ State_( ), Fr( s.1 ) ] --> [ State_1( s.1 ) ]

// process: new StateChannel:channel;
rule (modulo E) newStateChannelchannel_0_1[color=#ffffff, issapicrule, role='Process']:
   [ State_1( s.1 ), Fr( StateChannel ) ]
  -->
   [ State_11( StateChannel, s.1 ) ]

// process: insert s.1,'0';
rule (modulo E) inserts_0_11[color=#ffffff,
                             issapicrule, role='Process']:
   [ State_11( StateChannel, s.1 ) ]
  -->
   [ State_111( StateChannel, s.1 ), L_PureState( s.1, '0' ) ]

// process: new other.1;
rule (modulo E) newother_0_111[color=#ffffff,
                               issapicrule, role='Process']:
   [ State_111( StateChannel, s.1 ), Fr( other.1 ) ]
  -->
   [ State_1111( StateChannel, other.1, s.1 ) ]

// process: new StateChannel.1:channel;
rule (modulo E) newStateChannelchannel_0_1111[color=#ffffff, issapicrule,
                                              role='Process']:
   [ State_1111( StateChannel, other.1, s.1 ), Fr( StateChannel.1 ) ]
  -->
   [ State_11111( StateChannel, StateChannel.1, other.1, s.1 ) ]

// process: insert other.1,'x';
rule (modulo E) insertotherx_0_11111[color=#ffffff, issapicrule, role='Process']:
   [ State_11111( StateChannel, StateChannel.1, other.1, s.1 ) ]
  --[ Insert( other.1, 'x' ) ]->
   [ State_111111( StateChannel, StateChannel.1, other.1, s.1 ) ]

// process: delete other.1;
rule (modulo E) deleteother_0_111111[color=#ffffff, issapicrule, role='Process']:
   [ State_111111( StateChannel, StateChannel.1, other.1, s.1 ) ]
  --[ Delete( other.1 ) ]->
   [ State_1111111( StateChannel, StateChannel.1, other.1, s.1 ) ]

// process: lock s.1;
rule (modulo E) locks_0_1111111[color=#ffffff,
                                issapicrule, role='Process']:
   [ State_1111111( StateChannel, StateChannel.1, other.1, s.1 ) ]
  -->
   [ State_11111111( StateChannel, StateChannel.1, other.1, s.1 ) ]

// process: lookup s.1 as v.1
rule (modulo E) lookupsasv_0_11111111[color=#ffffff, no_derivcheck, issapicrule,
                                      role='Process']:
   [
   State_11111111( StateChannel, StateChannel.1, other.1, s.1 ),
   L_PureState( s.1, v.1 ), Fr( lock )
   ]
  -->
   [
   State_111111111( StateChannel, lock, StateChannel.1, other.1, s.1, v.1 ),
   L_CellLocked( s.1, lock )
   ]

// process: event Before( v.1 );
rule (modulo E) eventBeforev_0_111111111[color=#ffffff, issapicrule, role='Process']:
   [
   State_111111111( StateChannel, lock, StateChannel.1, other.1, s.1, v.1 )
   ]
  --[ Before( v.1 ) ]->
   [
   State_1111111111( StateChannel, lock, StateChannel.1, other.1, s.1, v.1 )
   ]

// process: insert s.1,'1';
rule (modulo E) inserts_0_1111111111[color=#ffffff, issapicrule, role='Process']:
   [
   State_1111111111( StateChannel, lock, StateChannel.1, other.1, s.1, v.1
   ),
   L_CellLocked( s.1, lock )
   ]
  -->
   [
   State_11111111111( StateChannel, lock, StateChannel.1, other.1, s.1, v.1
   ),
   L_PureState( s.1, '1' )
   ]

// process: unlock s.1;
rule (modulo E) unlocks_0_11111111111[color=#ffffff, issapicrule, role='Process']:
   [
   State_11111111111( StateChannel, lock, StateChannel.1, other.1, s.1, v.1
   )
   ]
  -->
   [
   State_111111111111( StateChannel, lock, StateChannel.1, other.1, s.1, v.1
   )
   ]

// process: lock s.1;
rule (modulo E) locks_0_111111111111[color=#ffffff,
                                     issapicrule, role='Process']:
   [
   State_111111111111( StateChannel, lock, StateChannel.1, other.1, s.1, v.1
   )
   ]
  -->
   [
   State_1111111111111( StateChannel, lock, StateChannel.1, other.1, s.1,
                        v.1
   )
   ]

// process: lookup s.1 as w.1
rule (modulo E) lookupsasw_0_1111111111111[color=#ffffff, no_derivcheck, issapicrule,
                                           role='Process']:
   [
   State_1111111111111( StateChannel, lock, StateChannel.1, other.1, s.1,
                        v.1
   ),
   L_PureState( s.1, w.1 ), Fr( lock.1 )
   ]
  -->
   [
   State_11111111111111( StateChannel, lock, StateChannel.1, lock.1,
                         other.1, s.1, v.1, w.1
   ),
   L_CellLocked( s.1, lock.1 )
   ]

// process: event After( w.1 );
rule (modulo E) eventAfterw_0_11111111111111[color=#ffffff, issapicrule, role='Process']:
   [
   State_11111111111111( StateChannel, lock, StateChannel.1, lock.1,
                         other.1, s.1, v.1, w.1
   )
   ]
  --[ After( w.1 ) ]->
   [
   State_111111111111111( StateChannel, lock, StateChannel.1, lock.1,
                          other.1, s.1, v.1, w.1
   )
   ]

// process: insert s.1,w.1;
rule (modulo E) insertsw_0_111111111111111[color=#ffffff, issapicrule, role='Process']:
   [
   State_111111111111111( StateChannel, lock, StateChannel.1, lock.1,
                          other.1, s.1, v.1, w.1
   ),
   L_CellLocked( s.1, lock.1 )
   ]
  -->
   [
   State_1111111111111111( StateChannel, lock, StateChannel.1, lock.1,
                           other.1, s.1, v.1, w.1
   ),
   L_PureState( s.1, w.1 )
   ]

// process: unlock s.1;
rule (modulo E) unlocks_0_1111111111111111[color=#ffffff, issapicrule, role='Process']:
   [
   State_1111111111111111( StateChannel, lock, StateChannel.1, lock.1,
                           other.1, s.1, v.1, w.1
   )
   ]
  -->
   [
   State_11111111111111111( StateChannel, lock, StateChannel.1, lock.1,
                            other.1, s.1, v.1, w.1
   )
   ]

// process: 0
rule (modulo E) p_0_11111111111111111[color=#ffffff,
                                      issapicrule, role='Process']:
   [
   State_11111111111111111( StateChannel, lock, StateChannel.1, lock.1,
                            other.1, s.1, v.1, w.1
   )
   ]
  -->
   [ ]

restriction single_session:
  "∀ #i #j. ((Init( ) @ #i) ∧ (Init( ) @ #j)) ⇒ (#i = #j)"
  // safety formula

/* All wellformedness checks were successful. */


end
#end_spthy

#tamarin_dylean SoundnessSapicStateSupported.deep as SoundnessSapicStateSupported.Replay
