-- The theory of `examples/sapic/export/ExistingSapicModels/AC_counter_with_attack.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `AC_counter_with_attack.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory AC_counter

begin

// Function signature and definition of the equational theory E

builtins: dest-pairing
functions: check_rep/2 [destructor], get_rep/1 [destructor], list/2, null/0, pair/2, prog/3,
           rep/2 [private], report/1, succ/1
equations:
    check_rep(rep(x.1, x.2), x.2) = x.1,
    fst(<x.1, x.2>) = x.1,
    get_rep(rep(x.1, x.2)) = x.1,
    snd(<x.1, x.2>) = x.2

heuristic: S

predicate: Report( x, y )<=>¬(y = 'l')

lemma attested_comput_second_step:
  all-traces
  "∀ #t1 o2 i2 o i.
    (Voutput( <o2, i2, o, list(i, 'init')> ) @ #t1) ⇒
    (∃ #t2. (Poutput( <o2, i2, o, list(i, 'init')> ) @ #t2) ∧ (#t2 < #t1))"
/*
guarded formula characterizing all counter-examples:
"∃ #t1 o2 i2 o i.
  (Voutput( <o2, i2, o, list(i, 'init')> ) @ #t1)
 ∧
  ∀ #t2. (Poutput( <o2, i2, o, list(i, 'init')> ) @ #t2) ⇒ ¬(#t2 < #t1)"
*/
by sorry

restriction Restr_ReportRule_1:
  "∀ x #NOW. (Restr_ReportRule_1( x ) @ #NOW) ⇒ (¬(x = 'l'))"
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

// process: insert state.1,<'init', null>;
rule (modulo E) insertstateinitnull_0_1111[color=#ffffff, issapicrule,
                                           role='Process']:
   [ State_1111( StateChannel, state.1 ) ]
  -->
   [
   State_11111( StateChannel, state.1 ),
   L_PureState( state.1, <'init', null> )
   ]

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

// process: lookup state.1 as st.1
rule (modulo E) lookupstateasst_0_11111111[color=#405280, no_derivcheck, issapicrule,
                                           role='r']:
   [
   State_11111111( StateChannel, state.1 ), L_PureState( state.1, st.1 ),
   Fr( lock )
   ]
  -->
   [
   State_111111111( StateChannel, lock, st.1, state.1 ),
   L_CellLocked( state.1, lock )
   ]

// process: let ipo.1=fst(st.1)
rule (modulo E) letipofstst_0_111111111[color=#405280, issapicrule, role='r']:
   [ State_111111111( StateChannel, lock, st.1, state.1 ) ]
  -->
   [ Let_1111111111( st.1, StateChannel, lock, st.1, state.1 ) ]

// process: let ipo.1=fst(st.1)
rule (modulo E) letipofstst_1_111111111[color=#405280, no_derivcheck, issapicrule, role='r']:
   [ Let_1111111111( <x.3, x.4>, StateChannel, lock, st.1, state.1 ) ]
  -->
   [ Let_11111111101( x.3, StateChannel, lock, st.1, state.1 ) ]

// process: let ipo.1=fst(st.1)
rule (modulo E) letipofstst_2_111111111[color=#405280, issapicrule, role='r']:
   [ Let_11111111101( ipo.1, StateChannel, lock, st.1, state.1 ) ]
  -->
   [ State_1111111111( StateChannel, lock, ipo.1, st.1, state.1 ) ]

// process: let counter.1=snd(st.1)
rule (modulo E) letcountersndst_0_1111111111[color=#405280, issapicrule, role='r']:
   [ State_1111111111( StateChannel, lock, ipo.1, st.1, state.1 ) ]
  -->
   [ Let_11111111111( st.1, StateChannel, lock, ipo.1, st.1, state.1 ) ]

// process: let counter.1=snd(st.1)
rule (modulo E) letcountersndst_1_1111111111[color=#405280, no_derivcheck, issapicrule,
                                             role='r']:
   [ Let_11111111111( <x.3, x.4>, StateChannel, lock, ipo.1, st.1, state.1 )
   ]
  -->
   [ Let_111111111101( x.4, StateChannel, lock, ipo.1, st.1, state.1 ) ]

// process: let counter.1=snd(st.1)
rule (modulo E) letcountersndst_2_1111111111[color=#405280, issapicrule, role='r']:
   [ Let_111111111101( counter.1, StateChannel, lock, ipo.1, st.1, state.1 )
   ]
  -->
   [
   State_11111111111( StateChannel, lock, counter.1, ipo.1, st.1, state.1 )
   ]

// process: in(ip.1);
rule (modulo E) inip_0_11111111111[color=#405280,
                                   issapicrule, role='r']:
   [
   State_11111111111( StateChannel, lock, counter.1, ipo.1, st.1, state.1 ),
   In( ip.1 )
   ]
  -->
   [
   State_111111111111( StateChannel, lock, counter.1, ip.1, ipo.1, st.1,
                       state.1
   )
   ]

// process: new r.1;
rule (modulo E) newr_0_111111111111[color=#405280,
                                    issapicrule, role='r']:
   [
   State_111111111111( StateChannel, lock, counter.1, ip.1, ipo.1, st.1,
                       state.1
   ),
   Fr( r.1 )
   ]
  -->
   [
   State_1111111111111( StateChannel, lock, counter.1, ip.1, ipo.1, r.1,
                        st.1, state.1
   )
   ]

// process: event Poutput( <prog(r.1, ip.1, ipo.1), ip.1, ipo.1> );
rule (modulo E) eventPoutputprogripipoipipo_0_1111111111111[color=#405280,
                                                            issapicrule, role='r']:
   [
   State_1111111111111( StateChannel, lock, counter.1, ip.1, ipo.1, r.1,
                        st.1, state.1
   )
   ]
  --[ Poutput( <prog(r.1, ip.1, ipo.1), ip.1, ipo.1> ) ]->
   [
   State_11111111111111( StateChannel, lock, counter.1, ip.1, ipo.1, r.1,
                         st.1, state.1
   )
   ]

// process: out(<prog(r.1, ip.1, ipo.1), rep(<prog(r.1, ip.1, ipo.1), ip.1, counter.1>, 'l')>);
rule (modulo E) outprogripiporepprogripipoipcounterl_0_11111111111111[color=#405280,
                                                                      issapicrule, role='r']:
   [
   State_11111111111111( StateChannel, lock, counter.1, ip.1, ipo.1, r.1,
                         st.1, state.1
   )
   ]
  -->
   [
   State_111111111111111( StateChannel, lock, counter.1, ip.1, ipo.1, r.1,
                          st.1, state.1
   ),
   Out( <prog(r.1, ip.1, ipo.1), 
         rep(<prog(r.1, ip.1, ipo.1), ip.1, counter.1>, 'l')>
   )
   ]

// process: insert state.1,<<prog(r.1, ip.1, ipo.1), list(ip.1, ipo.1)>, succ(counter.1)>;
rule (modulo E) insertstateprogripipolistipiposucccounter_0_111111111111111[color=#405280,
                                                                            issapicrule, role='r']:
   [
   State_111111111111111( StateChannel, lock, counter.1, ip.1, ipo.1, r.1,
                          st.1, state.1
   ),
   L_CellLocked( state.1, lock )
   ]
  -->
   [
   State_1111111111111111( StateChannel, lock, counter.1, ip.1, ipo.1, r.1,
                           st.1, state.1
   ),
   L_PureState( state.1,
                <<prog(r.1, ip.1, ipo.1), list(ip.1, ipo.1)>, succ(counter.1)>
   )
   ]

// process: unlock state.1;
rule (modulo E) unlockstate_0_1111111111111111[color=#405280, issapicrule, role='r']:
   [
   State_1111111111111111( StateChannel, lock, counter.1, ip.1, ipo.1, r.1,
                           st.1, state.1
   )
   ]
  -->
   [
   State_11111111111111111( StateChannel, lock, counter.1, ip.1, ipo.1, r.1,
                            st.1, state.1
   )
   ]

// process: 0
rule (modulo E) p_0_11111111111111111[color=#405280,
                                      issapicrule, role='r']:
   [
   State_11111111111111111( StateChannel, lock, counter.1, ip.1, ipo.1, r.1,
                            st.1, state.1
   )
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

// process: new state.2;
rule (modulo E) newstate_0_121[color=#ffffff,
                               issapicrule, role='Process']:
   [ State_121( ), Fr( state.2 ) ] --> [ State_1211( state.2 ) ]

// process: new StateChannel.1:channel;
rule (modulo E) newStateChannelchannel_0_1211[color=#ffffff, issapicrule,
                                              role='Process']:
   [ State_1211( state.2 ), Fr( StateChannel.1 ) ]
  -->
   [ State_12111( StateChannel.1, state.2 ) ]

// process: insert state.2,<'init', null>;
rule (modulo E) insertstateinitnull_0_12111[color=#ffffff, issapicrule,
                                            role='Process']:
   [ State_12111( StateChannel.1, state.2 ) ]
  -->
   [
   State_121111( StateChannel.1, state.2 ),
   L_PureState( state.2, <'init', null> )
   ]

// process: !
rule (modulo E) p_0_121111[color=#ffffff, issapicrule,
                           role='Process']:
   [ State_121111( StateChannel.1, state.2 ) ]
  -->
   [ !Semistate_1211111( StateChannel.1, state.2 ) ]

// process: !
rule (modulo E) p_1_121111[color=#ffffff, issapicrule,
                           role='Process']:
   [ !Semistate_1211111( StateChannel.1, state.2 ) ]
  -->
   [ State_1211111( StateChannel.1, state.2 ) ]

// process: v();
rule (modulo E) v_0_1211111[color=#ffffff, issapicrule,
                            role='Process']:
   [ State_1211111( StateChannel.1, state.2 ) ]
  -->
   [ State_12111111( StateChannel.1, state.2 ) ]

// process: lock state.2;
rule (modulo E) lockstate_0_12111111[color=#658040, issapicrule, role='v']:
   [ State_12111111( StateChannel.1, state.2 ) ]
  -->
   [ State_121111111( StateChannel.1, state.2 ) ]

// process: lookup state.2 as st.2
rule (modulo E) lookupstateasst_0_121111111[color=#658040, no_derivcheck, issapicrule,
                                            role='v']:
   [
   State_121111111( StateChannel.1, state.2 ), L_PureState( state.2, st.2 ),
   Fr( lock.1 )
   ]
  -->
   [
   State_1211111111( StateChannel.1, lock.1, st.2, state.2 ),
   L_CellLocked( state.2, lock.1 )
   ]

// process: let ipo.2=fst(st.2)
rule (modulo E) letipofstst_0_1211111111[color=#658040, issapicrule, role='v']:
   [ State_1211111111( StateChannel.1, lock.1, st.2, state.2 ) ]
  -->
   [ Let_12111111111( st.2, StateChannel.1, lock.1, st.2, state.2 ) ]

// process: let ipo.2=fst(st.2)
rule (modulo E) letipofstst_1_1211111111[color=#658040, no_derivcheck, issapicrule, role='v']:
   [ Let_12111111111( <x.3, x.4>, StateChannel.1, lock.1, st.2, state.2 ) ]
  -->
   [ Let_121111111101( x.3, StateChannel.1, lock.1, st.2, state.2 ) ]

// process: let ipo.2=fst(st.2)
rule (modulo E) letipofstst_2_1211111111[color=#658040, issapicrule, role='v']:
   [ Let_121111111101( ipo.2, StateChannel.1, lock.1, st.2, state.2 ) ]
  -->
   [ State_12111111111( StateChannel.1, lock.1, ipo.2, st.2, state.2 ) ]

// process: let counter.2=snd(st.2)
rule (modulo E) letcountersndst_0_12111111111[color=#658040, issapicrule, role='v']:
   [ State_12111111111( StateChannel.1, lock.1, ipo.2, st.2, state.2 ) ]
  -->
   [ Let_121111111111( st.2, StateChannel.1, lock.1, ipo.2, st.2, state.2 )
   ]

// process: let counter.2=snd(st.2)
rule (modulo E) letcountersndst_1_12111111111[color=#658040, no_derivcheck, issapicrule,
                                              role='v']:
   [
   Let_121111111111( <x.3, x.4>, StateChannel.1, lock.1, ipo.2, st.2,
                     state.2
   )
   ]
  -->
   [ Let_1211111111101( x.4, StateChannel.1, lock.1, ipo.2, st.2, state.2 )
   ]

// process: let counter.2=snd(st.2)
rule (modulo E) letcountersndst_2_12111111111[color=#658040, issapicrule, role='v']:
   [
   Let_1211111111101( counter.2, StateChannel.1, lock.1, ipo.2, st.2,
                      state.2
   )
   ]
  -->
   [
   State_121111111111( StateChannel.1, lock.1, counter.2, ipo.2, st.2,
                       state.2
   )
   ]

// process: in(ip.2);
rule (modulo E) inip_0_121111111111[color=#658040,
                                    issapicrule, role='v']:
   [
   State_121111111111( StateChannel.1, lock.1, counter.2, ipo.2, st.2,
                       state.2
   ),
   In( ip.2 )
   ]
  -->
   [
   State_1211111111111( StateChannel.1, lock.1, counter.2, ip.2, ipo.2,
                        st.2, state.2
   )
   ]

// process: in(<o.2, signedios.1>);
rule (modulo E) inosignedios_0_1211111111111[color=#658040, issapicrule, role='v']:
   [
   State_1211111111111( StateChannel.1, lock.1, counter.2, ip.2, ipo.2,
                        st.2, state.2
   ),
   In( <o.2, signedios.1> )
   ]
  -->
   [
   State_12111111111111( StateChannel.1, lock.1, signedios.1, counter.2,
                         ip.2, ipo.2, o.2, st.2, state.2
   )
   ]

// process: if <o.2, ip.2, counter.2>=check_rep(signedios.1, 'l')
rule (modulo E) ifoipcountercheckrepsignediosl_0_12111111111111[color=#658040,
                                                                issapicrule, role='v']:
   [
   State_12111111111111( StateChannel.1, lock.1, signedios.1, counter.2,
                         ip.2, ipo.2, o.2, st.2, state.2
   )
   ]
  --[ Pred_Eq( <o.2, ip.2, counter.2>, check_rep(signedios.1, 'l') ) ]->
   [
   State_121111111111111( StateChannel.1, lock.1, signedios.1, counter.2,
                          ip.2, ipo.2, o.2, st.2, state.2
   )
   ]

// process: if <o.2, ip.2, counter.2>=check_rep(signedios.1, 'l')
rule (modulo E) ifoipcountercheckrepsignediosl_1_12111111111111[color=#658040,
                                                                issapicrule, role='v']:
   [
   State_12111111111111( StateChannel.1, lock.1, signedios.1, counter.2,
                         ip.2, ipo.2, o.2, st.2, state.2
   )
   ]
  --[ Pred_Not_Eq( <o.2, ip.2, counter.2>, check_rep(signedios.1, 'l') )
  ]->
   [
   State_121111111111112( StateChannel.1, lock.1, signedios.1, counter.2,
                          ip.2, ipo.2, o.2, st.2, state.2
   )
   ]

// process: event Voutput( <o.2, ip.2, ipo.2> );
rule (modulo E) eventVoutputoipipo_0_121111111111111[color=#658040,
                                                     issapicrule, role='v']:
   [
   State_121111111111111( StateChannel.1, lock.1, signedios.1, counter.2,
                          ip.2, ipo.2, o.2, st.2, state.2
   )
   ]
  --[ Voutput( <o.2, ip.2, ipo.2> ) ]->
   [
   State_1211111111111111( StateChannel.1, lock.1, signedios.1, counter.2,
                           ip.2, ipo.2, o.2, st.2, state.2
   )
   ]

// process: insert state.2,<<o.2, list(ip.2, ipo.2)>, succ(counter.2)>;
rule (modulo E) insertstateolistipiposucccounter_0_1211111111111111[color=#658040,
                                                                    issapicrule, role='v']:
   [
   State_1211111111111111( StateChannel.1, lock.1, signedios.1, counter.2,
                           ip.2, ipo.2, o.2, st.2, state.2
   ),
   L_CellLocked( state.2, lock.1 )
   ]
  -->
   [
   State_12111111111111111( StateChannel.1, lock.1, signedios.1, counter.2,
                            ip.2, ipo.2, o.2, st.2, state.2
   ),
   L_PureState( state.2, <<o.2, list(ip.2, ipo.2)>, succ(counter.2)> )
   ]

// process: unlock state.2;
rule (modulo E) unlockstate_0_12111111111111111[color=#658040, issapicrule, role='v']:
   [
   State_12111111111111111( StateChannel.1, lock.1, signedios.1, counter.2,
                            ip.2, ipo.2, o.2, st.2, state.2
   )
   ]
  -->
   [
   State_121111111111111111( StateChannel.1, lock.1, signedios.1, counter.2,
                             ip.2, ipo.2, o.2, st.2, state.2
   )
   ]

// process: 0
rule (modulo E) p_0_121111111111111111[color=#658040,
                                       issapicrule, role='v']:
   [
   State_121111111111111111( StateChannel.1, lock.1, signedios.1, counter.2,
                             ip.2, ipo.2, o.2, st.2, state.2
   )
   ]
  -->
   [ ]

// process: event Fail( );
rule (modulo E) eventFail_0_121111111111112[color=#658040, issapicrule, role='v']:
   [
   State_121111111111112( StateChannel.1, lock.1, signedios.1, counter.2,
                          ip.2, ipo.2, o.2, st.2, state.2
   )
   ]
  --[ Fail( ) ]->
   [
   State_1211111111111121( StateChannel.1, lock.1, signedios.1, counter.2,
                           ip.2, ipo.2, o.2, st.2, state.2
   )
   ]

// process: 0
rule (modulo E) p_0_1211111111111121[color=#658040,
                                     issapicrule, role='v']:
   [
   State_1211111111111121( StateChannel.1, lock.1, signedios.1, counter.2,
                           ip.2, ipo.2, o.2, st.2, state.2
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

#tamarin_dylean AC_counter.deep as AC_counter.Replay
