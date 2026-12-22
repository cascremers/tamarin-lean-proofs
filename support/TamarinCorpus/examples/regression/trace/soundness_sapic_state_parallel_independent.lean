-- The theory of `examples/regression/trace/soundness-sapic-state-parallel-independent.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `soundness-sapic-state-parallel-independent.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory SoundnessSapicStateParallelIndependent

begin

// Function signature and definition of the equational theory E

functions: fst/1, newvalue/0, oldvalue/0, pair/2, snd/1
equations: fst(<x.1, x.2>) = x.1, snd(<x.1, x.2>) = x.2

heuristic: p

lemma latest:
  all-traces "∀ v #i. (Read( v ) @ #i) ⇒ (v = newvalue)"
/*
guarded formula characterizing all counter-examples:
"∃ v #i. (Read( v ) @ #i) ∧ ¬(v = newvalue)"
*/
by sorry

lemma read_reachable:
  exists-trace "∃ #i. Read( newvalue ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ #i. (Read( newvalue ) @ #i)"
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

// process: |
rule (modulo E) p_0_11[color=#ffffff, issapicrule,
                       role='Process']:
   [ State_11( StateChannel, s.1 ) ]
  -->
   [ State_111( StateChannel, s.1 ), State_112( StateChannel, s.1 ) ]

// process: insert s.1,oldvalue;
rule (modulo E) insertsoldvalue_0_111[color=#ffffff, issapicrule, role='Process']:
   [ State_111( StateChannel, s.1 ) ]
  -->
   [ State_1111( StateChannel, s.1 ), L_PureState( s.1, oldvalue ) ]

// process: lock s.1;
rule (modulo E) locks_0_1111[color=#ffffff,
                             issapicrule, role='Process']:
   [ State_1111( StateChannel, s.1 ) ]
  -->
   [ State_11111( StateChannel, s.1 ) ]

// process: lookup s.1 as before.1
rule (modulo E) lookupsasbefore_0_11111[color=#ffffff, no_derivcheck, issapicrule,
                                        role='Process']:
   [
   State_11111( StateChannel, s.1 ), L_PureState( s.1, before.1 ),
   Fr( lock )
   ]
  -->
   [
   State_111111( StateChannel, lock, before.1, s.1 ),
   L_CellLocked( s.1, lock )
   ]

// process: insert s.1,newvalue;
rule (modulo E) insertsnewvalue_0_111111[color=#ffffff, issapicrule, role='Process']:
   [
   State_111111( StateChannel, lock, before.1, s.1 ),
   L_CellLocked( s.1, lock )
   ]
  -->
   [
   State_1111111( StateChannel, lock, before.1, s.1 ),
   L_PureState( s.1, newvalue )
   ]

// process: unlock s.1;
rule (modulo E) unlocks_0_1111111[color=#ffffff,
                                  issapicrule, role='Process']:
   [ State_1111111( StateChannel, lock, before.1, s.1 ) ]
  -->
   [ State_11111111( StateChannel, lock, before.1, s.1 ) ]

// process: lock s.1;
rule (modulo E) locks_0_11111111[color=#ffffff,
                                 issapicrule, role='Process']:
   [ State_11111111( StateChannel, lock, before.1, s.1 ) ]
  -->
   [ State_111111111( StateChannel, lock, before.1, s.1 ) ]

// process: lookup s.1 as after.1
rule (modulo E) lookupsasafter_0_111111111[color=#ffffff, no_derivcheck, issapicrule,
                                           role='Process']:
   [
   State_111111111( StateChannel, lock, before.1, s.1 ),
   L_PureState( s.1, after.1 ), Fr( lock.1 )
   ]
  -->
   [
   State_1111111111( StateChannel, lock, after.1, before.1, lock.1, s.1 ),
   L_CellLocked( s.1, lock.1 )
   ]

// process: event Read( after.1 );
rule (modulo E) eventReadafter_0_1111111111[color=#ffffff, issapicrule, role='Process']:
   [ State_1111111111( StateChannel, lock, after.1, before.1, lock.1, s.1 )
   ]
  --[ Read( after.1 ) ]->
   [ State_11111111111( StateChannel, lock, after.1, before.1, lock.1, s.1 )
   ]

// process: insert s.1,after.1;
rule (modulo E) insertsafter_0_11111111111[color=#ffffff, issapicrule, role='Process']:
   [
   State_11111111111( StateChannel, lock, after.1, before.1, lock.1, s.1 ),
   L_CellLocked( s.1, lock.1 )
   ]
  -->
   [
   State_111111111111( StateChannel, lock, after.1, before.1, lock.1, s.1 ),
   L_PureState( s.1, after.1 )
   ]

// process: unlock s.1;
rule (modulo E) unlocks_0_111111111111[color=#ffffff, issapicrule, role='Process']:
   [
   State_111111111111( StateChannel, lock, after.1, before.1, lock.1, s.1 )
   ]
  -->
   [
   State_1111111111111( StateChannel, lock, after.1, before.1, lock.1, s.1 )
   ]

// process: 0
rule (modulo E) p_0_1111111111111[color=#ffffff,
                                  issapicrule, role='Process']:
   [
   State_1111111111111( StateChannel, lock, after.1, before.1, lock.1, s.1 )
   ]
  -->
   [ ]

// process: event Independent( );
rule (modulo E) eventIndependent_0_112[color=#ffffff, issapicrule, role='Process']:
   [ State_112( StateChannel, s.1 ) ]
  --[ Independent( ) ]->
   [ State_1121( StateChannel, s.1 ) ]

// process: 0
rule (modulo E) p_0_1121[color=#ffffff, issapicrule,
                         role='Process']:
   [ State_1121( StateChannel, s.1 ) ] --> [ ]

restriction single_session:
  "∀ #i #j. ((Init( ) @ #i) ∧ (Init( ) @ #j)) ⇒ (#i = #j)"
  // safety formula

/* All wellformedness checks were successful. */


end
#end_spthy

#tamarin_dylean SoundnessSapicStateParallelIndependent.deep as SoundnessSapicStateParallelIndependent.Replay
