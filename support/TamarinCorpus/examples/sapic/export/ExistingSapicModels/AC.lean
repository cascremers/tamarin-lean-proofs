-- The theory of `examples/sapic/export/ExistingSapicModels/AC.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `AC.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory AttestedComputation

begin

// Function signature and definition of the equational theory E

builtins: dest-pairing
functions: check_rep/2 [destructor], get_rep/1 [destructor], list/2, pair/2, prog/3,
           rep/2 [private], report/1
equations:
    check_rep(rep(x.1, x.2), x.2) = x.1,
    fst(<x.1, x.2>) = x.1,
    get_rep(rep(x.1, x.2)) = x.1,
    snd(<x.1, x.2>) = x.2

heuristic: S

predicate: Report( x, y )<=>¬(y = 'loc')

lemma can_run_v:
  exists-trace "∃ #i m. Local( m, 'loc' ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ #i m. (Local( m, 'loc' ) @ #i)"
*/
by sorry

lemma simp [reuse]:
  all-traces
  "∀ #i m. (!KU( rep(m, 'loc') ) @ #i) ⇒ (∃ #j. Remote( m, 'loc' ) @ #j)"
/*
guarded formula characterizing all counter-examples:
"∃ #i m.
  (!KU( rep(m, 'loc') ) @ #i) ∧ ∀ #j. (Remote( m, 'loc' ) @ #j) ⇒ ⊥"
*/
by sorry

lemma attested_comput:
  all-traces
  "∀ #i m. (Local( m, 'loc' ) @ #i) ⇒ (∃ #j. Remote( m, 'loc' ) @ #j)"
/*
guarded formula characterizing all counter-examples:
"∃ #i m. (Local( m, 'loc' ) @ #i) ∧ ∀ #j. (Remote( m, 'loc' ) @ #j) ⇒ ⊥"
*/
by sorry

restriction Restr_ReportRule_1:
  "∀ x #NOW. (Restr_ReportRule_1( x ) @ #NOW) ⇒ (¬(x = 'loc'))"
  // safety formula

// process: !
rule (modulo E) ReportRule[color=#ffffff, issapicrule,
                           role='Process']:
   [ In( <x, loc> ) ]
  --[ Restr_ReportRule_1( loc ) ]->
   [ Out( rep(x, loc) ) ]

// process: !
rule (modulo E) Init[color=#ffffff, issapicrule,
                     role='Process']:
   [ ] --[ Init( ) ]-> [ State_( ) ]

// process: !
rule (modulo E) p_0_[color=#ffffff, issapicrule,
                     role='Process']:
   [ State_( ) ] --> [ !Semistate_1( ) ]

// process: !
rule (modulo E) p_1_[color=#ffffff, issapicrule,
                     role='Process']:
   [ !Semistate_1( ) ] --> [ State_1( ) ]

// process: |
rule (modulo E) p_0_1[color=#ffffff, issapicrule,
                      role='Process']:
   [ State_1( ) ] --> [ State_11( ), State_12( ) ]

// process: new state.1;
rule (modulo E) newstate_0_11[color=#ffffff,
                              issapicrule, role='Process']:
   [ State_11( ), Fr( state.1 ) ] --> [ State_111( state.1 ) ]

// process: new StateChannel:channel;
rule (modulo E) newStateChannelchannel_0_111[color=#ffffff, issapicrule,
                                             role='Process']:
   [ State_111( state.1 ), Fr( StateChannel ) ]
  -->
   [ State_1111( StateChannel, state.1 ) ]

// process: insert state.1,'init';
rule (modulo E) insertstateinit_0_1111[color=#ffffff, issapicrule, role='Process']:
   [ State_1111( StateChannel, state.1 ) ]
  -->
   [ State_11111( StateChannel, state.1 ), L_PureState( state.1, 'init' ) ]

// process: !
rule (modulo E) p_0_11111[color=#ffffff, issapicrule,
                          role='Process']:
   [ State_11111( StateChannel, state.1 ) ]
  -->
   [ !Semistate_111111( StateChannel, state.1 ) ]

// process: !
rule (modulo E) p_1_11111[color=#ffffff, issapicrule,
                          role='Process']:
   [ !Semistate_111111( StateChannel, state.1 ) ]
  -->
   [ State_111111( StateChannel, state.1 ) ]

// process: r();
rule (modulo E) r_0_111111[color=#ffffff, issapicrule,
                           role='Process']:
   [ State_111111( StateChannel, state.1 ) ]
  -->
   [ State_1111111( StateChannel, state.1 ) ]

// process: lock state.1;
rule (modulo E) lockstate_0_1111111[color=#405280, issapicrule, role='r']:
   [ State_1111111( StateChannel, state.1 ) ]
  -->
   [ State_11111111( StateChannel, state.1 ) ]

// process: lookup state.1 as lio.1
rule (modulo E) lookupstateaslio_0_11111111[color=#405280, no_derivcheck, issapicrule,
                                            role='r']:
   [
   State_11111111( StateChannel, state.1 ), L_PureState( state.1, lio.1 ),
   Fr( lock )
   ]
  -->
   [
   State_111111111( StateChannel, lock, lio.1, state.1 ),
   L_CellLocked( state.1, lock )
   ]

// process: event Read( lio.1 );
rule (modulo E) eventReadlio_0_111111111[color=#405280, issapicrule, role='r']:
   [ State_111111111( StateChannel, lock, lio.1, state.1 ) ]
  --[ Read( lio.1 ) ]->
   [ State_1111111111( StateChannel, lock, lio.1, state.1 ) ]

// process: in(i.1);
rule (modulo E) ini_0_1111111111[color=#405280,
                                 issapicrule, role='r']:
   [ State_1111111111( StateChannel, lock, lio.1, state.1 ), In( i.1 ) ]
  -->
   [ State_11111111111( StateChannel, lock, i.1, lio.1, state.1 ) ]

// process: new r.1;
rule (modulo E) newr_0_11111111111[color=#405280,
                                   issapicrule, role='r']:
   [ State_11111111111( StateChannel, lock, i.1, lio.1, state.1 ), Fr( r.1 )
   ]
  -->
   [ State_111111111111( StateChannel, lock, i.1, lio.1, r.1, state.1 ) ]

// process: event Remote( <prog(r.1, i.1, lio.1), i.1, lio.1>, 'loc' );
rule (modulo E) eventRemoteprogrilioilioloc_0_111111111111[color=#405280,
                                                           issapicrule, role='r']:
   [ State_111111111111( StateChannel, lock, i.1, lio.1, r.1, state.1 ) ]
  --[ Remote( <prog(r.1, i.1, lio.1), i.1, lio.1>, 'loc' ) ]->
   [ State_1111111111111( StateChannel, lock, i.1, lio.1, r.1, state.1 ) ]

// process: out(<prog(r.1, i.1, lio.1), rep(<prog(r.1, i.1, lio.1), i.1, lio.1>, 'loc')>);
rule (modulo E) outprogriliorepprogrilioilioloc_0_1111111111111[color=#405280,
                                                                issapicrule, role='r']:
   [ State_1111111111111( StateChannel, lock, i.1, lio.1, r.1, state.1 ) ]
  -->
   [
   State_11111111111111( StateChannel, lock, i.1, lio.1, r.1, state.1 ),
   Out( <prog(r.1, i.1, lio.1), 
         rep(<prog(r.1, i.1, lio.1), i.1, lio.1>, 'loc')>
   )
   ]

// process: insert state.1,list(prog(r.1, i.1, lio.1), list(i.1, lio.1));
rule (modulo E) insertstatelistprogriliolistilio_0_11111111111111[color=#405280,
                                                                  issapicrule, role='r']:
   [
   State_11111111111111( StateChannel, lock, i.1, lio.1, r.1, state.1 ),
   L_CellLocked( state.1, lock )
   ]
  -->
   [
   State_111111111111111( StateChannel, lock, i.1, lio.1, r.1, state.1 ),
   L_PureState( state.1, list(prog(r.1, i.1, lio.1), list(i.1, lio.1)) )
   ]

// process: unlock state.1;
rule (modulo E) unlockstate_0_111111111111111[color=#405280, issapicrule, role='r']:
   [ State_111111111111111( StateChannel, lock, i.1, lio.1, r.1, state.1 ) ]
  -->
   [ State_1111111111111111( StateChannel, lock, i.1, lio.1, r.1, state.1 )
   ]

// process: 0
rule (modulo E) p_0_1111111111111111[color=#405280,
                                     issapicrule, role='r']:
   [ State_1111111111111111( StateChannel, lock, i.1, lio.1, r.1, state.1 )
   ]
  -->
   [ ]

// process: !
rule (modulo E) p_0_12[color=#ffffff, issapicrule,
                       role='Process']:
   [ State_12( ) ] --> [ !Semistate_121( ) ]

// process: !
rule (modulo E) p_1_12[color=#ffffff, issapicrule,
                       role='Process']:
   [ !Semistate_121( ) ] --> [ State_121( ) ]

// process: new state2.1;
rule (modulo E) newstate_0_121[color=#ffffff,
                               issapicrule, role='Process']:
   [ State_121( ), Fr( state2.1 ) ] --> [ State_1211( state2.1 ) ]

// process: new StateChannel.1:channel;
rule (modulo E) newStateChannelchannel_0_1211[color=#ffffff, issapicrule,
                                              role='Process']:
   [ State_1211( state2.1 ), Fr( StateChannel.1 ) ]
  -->
   [ State_12111( StateChannel.1, state2.1 ) ]

// process: insert state2.1,'init';
rule (modulo E) insertstateinit_0_12111[color=#ffffff, issapicrule, role='Process']:
   [ State_12111( StateChannel.1, state2.1 ) ]
  -->
   [
   State_121111( StateChannel.1, state2.1 ), L_PureState( state2.1, 'init' )
   ]

// process: !
rule (modulo E) p_0_121111[color=#ffffff, issapicrule,
                           role='Process']:
   [ State_121111( StateChannel.1, state2.1 ) ]
  -->
   [ !Semistate_1211111( StateChannel.1, state2.1 ) ]

// process: !
rule (modulo E) p_1_121111[color=#ffffff, issapicrule,
                           role='Process']:
   [ !Semistate_1211111( StateChannel.1, state2.1 ) ]
  -->
   [ State_1211111( StateChannel.1, state2.1 ) ]

// process: v();
rule (modulo E) v_0_1211111[color=#ffffff, issapicrule,
                            role='Process']:
   [ State_1211111( StateChannel.1, state2.1 ) ]
  -->
   [ State_12111111( StateChannel.1, state2.1 ) ]

// process: in(<i.2, o.2, r.2>);
rule (modulo E) inior_0_12111111[color=#658040, issapicrule, role='v']:
   [ State_12111111( StateChannel.1, state2.1 ), In( <i.2, o.2, r.2> ) ]
  -->
   [ State_121111111( StateChannel.1, state2.1, i.2, o.2, r.2 ) ]

// process: lock state2.1;
rule (modulo E) lockstate_0_121111111[color=#658040, issapicrule, role='v']:
   [ State_121111111( StateChannel.1, state2.1, i.2, o.2, r.2 ) ]
  -->
   [ State_1211111111( StateChannel.1, state2.1, i.2, o.2, r.2 ) ]

// process: lookup state2.1 as lio.2
rule (modulo E) lookupstateaslio_0_1211111111[color=#658040, no_derivcheck, issapicrule,
                                              role='v']:
   [
   State_1211111111( StateChannel.1, state2.1, i.2, o.2, r.2 ),
   L_PureState( state2.1, lio.2 ), Fr( lock.1 )
   ]
  -->
   [
   State_12111111111( StateChannel.1, lock.1, state2.1, i.2, lio.2, o.2, r.2
   ),
   L_CellLocked( state2.1, lock.1 )
   ]

// process: event Read( lio.2 );
rule (modulo E) eventReadlio_0_12111111111[color=#658040, issapicrule, role='v']:
   [
   State_12111111111( StateChannel.1, lock.1, state2.1, i.2, lio.2, o.2, r.2
   )
   ]
  --[ Read( lio.2 ) ]->
   [
   State_121111111111( StateChannel.1, lock.1, state2.1, i.2, lio.2, o.2,
                       r.2
   )
   ]

// process: if <o.2, i.2, lio.2>=check_rep(r.2, 'loc')
rule (modulo E) ifoiliocheckreprloc_0_121111111111[color=#658040,
                                                   issapicrule, role='v']:
   [
   State_121111111111( StateChannel.1, lock.1, state2.1, i.2, lio.2, o.2,
                       r.2
   )
   ]
  --[ Pred_Eq( <o.2, i.2, lio.2>, check_rep(r.2, 'loc') ) ]->
   [
   State_1211111111111( StateChannel.1, lock.1, state2.1, i.2, lio.2, o.2,
                        r.2
   )
   ]

// process: if <o.2, i.2, lio.2>=check_rep(r.2, 'loc')
rule (modulo E) ifoiliocheckreprloc_1_121111111111[color=#658040,
                                                   issapicrule, role='v']:
   [
   State_121111111111( StateChannel.1, lock.1, state2.1, i.2, lio.2, o.2,
                       r.2
   )
   ]
  --[ Pred_Not_Eq( <o.2, i.2, lio.2>, check_rep(r.2, 'loc') ) ]->
   [
   State_1211111111112( StateChannel.1, lock.1, state2.1, i.2, lio.2, o.2,
                        r.2
   )
   ]

// process: event Local( <o.2, i.2, lio.2>, 'loc' );
rule (modulo E) eventLocaloilioloc_0_1211111111111[color=#658040,
                                                   issapicrule, role='v']:
   [
   State_1211111111111( StateChannel.1, lock.1, state2.1, i.2, lio.2, o.2,
                        r.2
   )
   ]
  --[ Local( <o.2, i.2, lio.2>, 'loc' ) ]->
   [
   State_12111111111111( StateChannel.1, lock.1, state2.1, i.2, lio.2, o.2,
                         r.2
   )
   ]

// process: insert state2.1,list(o.2, list(i.2, lio.2));
rule (modulo E) insertstatelistolistilio_0_12111111111111[color=#658040,
                                                          issapicrule, role='v']:
   [
   State_12111111111111( StateChannel.1, lock.1, state2.1, i.2, lio.2, o.2,
                         r.2
   ),
   L_CellLocked( state2.1, lock.1 )
   ]
  -->
   [
   State_121111111111111( StateChannel.1, lock.1, state2.1, i.2, lio.2, o.2,
                          r.2
   ),
   L_PureState( state2.1, list(o.2, list(i.2, lio.2)) )
   ]

// process: unlock state2.1;
rule (modulo E) unlockstate_0_121111111111111[color=#658040, issapicrule, role='v']:
   [
   State_121111111111111( StateChannel.1, lock.1, state2.1, i.2, lio.2, o.2,
                          r.2
   )
   ]
  -->
   [
   State_1211111111111111( StateChannel.1, lock.1, state2.1, i.2, lio.2,
                           o.2, r.2
   )
   ]

// process: 0
rule (modulo E) p_0_1211111111111111[color=#658040,
                                     issapicrule, role='v']:
   [
   State_1211111111111111( StateChannel.1, lock.1, state2.1, i.2, lio.2,
                           o.2, r.2
   )
   ]
  -->
   [ ]

// process: insert state2.1,lio.2;
rule (modulo E) insertstatelio_0_1211111111112[color=#658040, issapicrule, role='v']:
   [
   State_1211111111112( StateChannel.1, lock.1, state2.1, i.2, lio.2, o.2,
                        r.2
   ),
   L_CellLocked( state2.1, lock.1 )
   ]
  -->
   [
   State_12111111111121( StateChannel.1, lock.1, state2.1, i.2, lio.2, o.2,
                         r.2
   ),
   L_PureState( state2.1, lio.2 )
   ]

// process: unlock state2.1;
rule (modulo E) unlockstate_0_12111111111121[color=#658040, issapicrule, role='v']:
   [
   State_12111111111121( StateChannel.1, lock.1, state2.1, i.2, lio.2, o.2,
                         r.2
   )
   ]
  -->
   [
   State_121111111111211( StateChannel.1, lock.1, state2.1, i.2, lio.2, o.2,
                          r.2
   )
   ]

// process: 0
rule (modulo E) p_0_121111111111211[color=#658040,
                                    issapicrule, role='v']:
   [
   State_121111111111211( StateChannel.1, lock.1, state2.1, i.2, lio.2, o.2,
                          r.2
   )
   ]
  -->
   [ ]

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

#tamarin_dylean AttestedComputation.deep as AttestedComputation.Replay
