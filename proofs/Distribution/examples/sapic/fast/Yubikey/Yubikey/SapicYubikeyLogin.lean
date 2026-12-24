/- The spthy file from `Yubikey.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import Tamarin.DSL

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory Yubikey

begin

// Function signature and definition of the equational theory E

builtins: multiset
functions: fst/1, pair/2, sdec/2, senc/2, snd/1
equations:
    fst(<x.1, x.2>) = x.1,
    sdec(senc(x.1, x.2), x.2) = x.1,
    snd(<x.1, x.2>) = x.2

heuristic: p

section{* The Yubikey-Protocol *}

lemma secrecy_enc [sources, reuse]:
  all-traces "∀ k #i. (Sec( k ) @ #i) ⇒ (¬(∃ #j. !KU( k ) @ #j))"
/*
guarded formula characterizing all counter-examples:
"∃ k #i. (Sec( k ) @ #i) ∧ ∃ #j. (!KU( k ) @ #j)"
*/
by sorry

lemma init_server [sources]:
  all-traces
  "∀ pid sid k tuple otc tc #i.
    (InitStuff( pid, sid, k, tuple, otc, tc ) @ #i) ⇒
    ((tuple = <sid, k, otc>) ∧
     (∃ #j. (YubiInit( pid, sid, k ) @ #j) ∧ (#j < #i)))"
/*
guarded formula characterizing all counter-examples:
"∃ pid sid k tuple otc tc #i.
  (InitStuff( pid, sid, k, tuple, otc, tc ) @ #i)
 ∧
  ((¬(tuple = <sid, k, otc>)) ∨
   (∀ #j. (YubiInit( pid, sid, k ) @ #j) ⇒ ¬(#j < #i)))"
*/
by sorry

lemma init_server_secrecy [use_induction, reuse]:
  all-traces
  "∀ pid sid k tuple otc tc #i.
    (InitStuff( pid, sid, k, tuple, otc, tc ) @ #i) ⇒
    (¬(∃ #j. !KU( k ) @ #j))"
/*
guarded formula characterizing all counter-examples:
"∃ pid sid k tuple otc tc #i.
  (InitStuff( pid, sid, k, tuple, otc, tc ) @ #i) ∧ ∃ #j. (!KU( k ) @ #j)"
*/
by sorry

restriction slightly_weaker_invariant:
  "∀ pid k tc1 tc2 #t1 #t2.
    ((Login( pid, k, tc1 ) @ #t1) ∧ (Login( pid, k, tc2 ) @ #t2)) ⇒
    ((((#t1 < #t2) ∧ (∃ z. (tc1++z) = tc2)) ∨ (#t2 < #t1)) ∨ (#t1 = #t2))"

lemma Login_reachable:
  exists-trace "∃ #i pid k. Login( pid, k, ('one'++'zero') ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ #i pid k. (Login( pid, k, ('one'++'zero') ) @ #i)"
*/
by sorry

lemma Login_reachable_two:
  exists-trace "∃ #i pid k. Login( pid, k, ('one'++'one'++'zero') ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ #i pid k. (Login( pid, k, ('one'++'one'++'zero') ) @ #i)"
*/
by sorry

lemma one_count_foreach_login [reuse, use_induction,
                               heuristic=O "oracle"]:
  all-traces
  "∀ pid k x #t2.
    (Login( pid, k, x ) @ #t2) ⇒
    (∃ #t1 sid. (YubiPress( pid, sid, k, x ) @ #t1) ∧ (#t1 < #t2))"
/*
guarded formula characterizing all counter-examples:
"∃ pid k x #t2.
  (Login( pid, k, x ) @ #t2)
 ∧
  ∀ #t1 sid. (YubiPress( pid, sid, k, x ) @ #t1) ⇒ ¬(#t1 < #t2)"
*/
by sorry

lemma no_replay [reuse]:
  all-traces
  "¬(∃ #i #j pid k x.
      ((Login( pid, k, x ) @ #i) ∧ (Login( pid, k, x ) @ #j)) ∧ (¬(#i = #j)))"
/*
guarded formula characterizing all counter-examples:
"∃ #i #j pid k x.
  (Login( pid, k, x ) @ #i) ∧ (Login( pid, k, x ) @ #j) ∧ ¬(#i = #j)"
*/
by sorry

lemma injective_correspondance [use_induction]:
  all-traces
  "∀ pid k x #t2.
    (Login( pid, k, x ) @ #t2) ⇒
    ((∃ #t1 sid. (YubiPress( pid, sid, k, x ) @ #t1) ∧ (#t1 < #t2)) ∧
     (∀ #t3. (Login( pid, k, x ) @ #t3) ⇒ (#t3 = #t2)))"
/*
guarded formula characterizing all counter-examples:
"∃ pid k x #t2.
  (Login( pid, k, x ) @ #t2)
 ∧
  ((∀ #t1 sid. (YubiPress( pid, sid, k, x ) @ #t1) ⇒ ¬(#t1 < #t2)) ∨
   (∃ #t3. (Login( pid, k, x ) @ #t3) ∧ ¬(#t3 = #t2)))"
*/
by sorry

lemma Login_invalidates_smaller_counters:
  all-traces
  "∀ pid k tc1 tc2 #t1 #t2.
    (((Login( pid, k, tc1 ) @ #t1) ∧ (Login( pid, k, tc2 ) @ #t2)) ∧
     (∃ z. (tc1++z) = tc2)) ⇒
    (#t1 < #t2)"
/*
guarded formula characterizing all counter-examples:
"∃ pid k tc1 tc2 #t1 #t2.
  (Login( pid, k, tc1 ) @ #t1) ∧ (Login( pid, k, tc2 ) @ #t2)
 ∧
  (∃ z. ((tc1++z) = tc2)) ∧ (¬(#t1 < #t2))"
*/
by sorry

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

// process: new SL_pid.1;
rule (modulo E) newSLpid_0_1[color=#ffffff,
                             issapicrule, role='Process']:
   [ State_1( ), Fr( SL_pid.1 ) ] --> [ State_11( SL_pid.1 ) ]

// process: new StateChannel:channel;
rule (modulo E) newStateChannelchannel_0_11[color=#ffffff, issapicrule, role='Process']:
   [ State_11( SL_pid.1 ), Fr( StateChannel ) ]
  -->
   [ State_111( StateChannel, SL_pid.1 ) ]

// process: new YL_pid.1;
rule (modulo E) newYLpid_0_111[color=#ffffff,
                               issapicrule, role='Process']:
   [ State_111( StateChannel, SL_pid.1 ), Fr( YL_pid.1 ) ]
  -->
   [ State_1111( StateChannel, SL_pid.1, YL_pid.1 ) ]

// process: new StateChannel.1:channel;
rule (modulo E) newStateChannelchannel_0_1111[color=#ffffff, issapicrule,
                                              role='Process']:
   [ State_1111( StateChannel, SL_pid.1, YL_pid.1 ), Fr( StateChannel.1 ) ]
  -->
   [ State_11111( StateChannel, SL_pid.1, StateChannel.1, YL_pid.1 ) ]

// process: new L_pid.1;
rule (modulo E) newLpid_0_11111[color=#ffffff,
                                issapicrule, role='Process']:
   [
   State_11111( StateChannel, SL_pid.1, StateChannel.1, YL_pid.1 ),
   Fr( L_pid.1 )
   ]
  -->
   [
   State_111111( StateChannel, L_pid.1, SL_pid.1, StateChannel.1, YL_pid.1 )
   ]

// process: out(L_pid.1);
rule (modulo E) outLpid_0_111111[color=#ffffff,
                                 issapicrule, role='Process']:
   [
   State_111111( StateChannel, L_pid.1, SL_pid.1, StateChannel.1, YL_pid.1 )
   ]
  -->
   [
   State_1111111( StateChannel, L_pid.1, SL_pid.1, StateChannel.1, YL_pid.1
   ),
   Out( L_pid.1 )
   ]

// process: !
rule (modulo E) p_0_1111111[color=#ffffff, issapicrule,
                            role='Process']:
   [
   State_1111111( StateChannel, L_pid.1, SL_pid.1, StateChannel.1, YL_pid.1
   )
   ]
  -->
   [
   !Semistate_11111111( StateChannel, L_pid.1, SL_pid.1, StateChannel.1,
                        YL_pid.1
   )
   ]

// process: !
rule (modulo E) p_1_1111111[color=#ffffff, issapicrule,
                            role='Process']:
   [
   !Semistate_11111111( StateChannel, L_pid.1, SL_pid.1, StateChannel.1,
                        YL_pid.1
   )
   ]
  -->
   [
   State_11111111( StateChannel, L_pid.1, SL_pid.1, StateChannel.1, YL_pid.1
   )
   ]

// process: |
rule (modulo E) p_0_11111111[color=#ffffff, issapicrule,
                             role='Process']:
   [
   State_11111111( StateChannel, L_pid.1, SL_pid.1, StateChannel.1, YL_pid.1
   )
   ]
  -->
   [
   State_111111111( StateChannel, L_pid.1, SL_pid.1, StateChannel.1,
                    YL_pid.1
   ),
   State_111111112( StateChannel, L_pid.1, SL_pid.1, StateChannel.1,
                    YL_pid.1
   )
   ]

// process: Server(SL_pid.1, L_pid.1);
rule (modulo E) ServerSLpidLpid_0_111111111[color=#ffffff, issapicrule,
                                            role='Process']:
   [
   State_111111111( StateChannel, L_pid.1, SL_pid.1, StateChannel.1,
                    YL_pid.1
   )
   ]
  -->
   [
   State_1111111111( StateChannel, L_pid.1, SL_pid.1, StateChannel.1,
                     YL_pid.1
   )
   ]

// process: in(<=L_pid.1, nonce.1, senc(<secretid.1, tc.1, npr.1>, k.1)>);
rule (modulo E) inLpidnoncesencsecretidtcnprk_0_1111111111[color=#806040,
                                                           issapicrule, role='Server']:
   [
   State_1111111111( StateChannel, L_pid.1, SL_pid.1, StateChannel.1,
                     YL_pid.1
   ),
   In( <L_pid.1, nonce.1, senc(<secretid.1, tc.1, npr.1>, k.1)> )
   ]
  -->
   [
   State_11111111111( StateChannel, L_pid.1, SL_pid.1, StateChannel.1,
                      YL_pid.1, k.1, nonce.1, npr.1, secretid.1, tc.1
   )
   ]

// process: lock SL_pid.1;
rule (modulo E) lockSLpid_0_11111111111[color=#806040, issapicrule, role='Server']:
   [
   State_11111111111( StateChannel, L_pid.1, SL_pid.1, StateChannel.1,
                      YL_pid.1, k.1, nonce.1, npr.1, secretid.1, tc.1
   ),
   Fr( lock )
   ]
  --[ Lock_0( '0', lock, SL_pid.1 ), Lock( '0', lock, SL_pid.1 ) ]->
   [
   State_111111111111( StateChannel, lock, L_pid.1, SL_pid.1,
                       StateChannel.1, YL_pid.1, k.1, nonce.1, npr.1, secretid.1, tc.1
   )
   ]

// process: lookup SL_pid.1 as tuple.1
rule (modulo E) lookupSLpidastuple_0_111111111111[color=#806040, no_derivcheck,
                                                  issapicrule, role='Server']:
   [
   State_111111111111( StateChannel, lock, L_pid.1, SL_pid.1,
                       StateChannel.1, YL_pid.1, k.1, nonce.1, npr.1, secretid.1, tc.1
   )
   ]
  --[ IsIn( SL_pid.1, tuple.1 ) ]->
   [
   State_1111111111111( StateChannel, lock, L_pid.1, SL_pid.1,
                        StateChannel.1, YL_pid.1, k.1, nonce.1, npr.1, secretid.1, tc.1, tuple.1
   )
   ]

// process: lookup SL_pid.1 as tuple.1
rule (modulo E) lookupSLpidastuple_1_111111111111[color=#806040, no_derivcheck,
                                                  issapicrule, role='Server']:
   [
   State_111111111111( StateChannel, lock, L_pid.1, SL_pid.1,
                       StateChannel.1, YL_pid.1, k.1, nonce.1, npr.1, secretid.1, tc.1
   )
   ]
  --[ IsNotSet( SL_pid.1 ) ]->
   [
   State_1111111111112( StateChannel, lock, L_pid.1, SL_pid.1,
                        StateChannel.1, YL_pid.1, k.1, nonce.1, npr.1, secretid.1, tc.1
   )
   ]

// process: in(otc.1);
rule (modulo E) inotc_0_1111111111111[color=#806040, issapicrule, role='Server']:
   [
   State_1111111111111( StateChannel, lock, L_pid.1, SL_pid.1,
                        StateChannel.1, YL_pid.1, k.1, nonce.1, npr.1, secretid.1, tc.1, tuple.1
   ),
   In( otc.1 )
   ]
  -->
   [
   State_11111111111111( StateChannel, lock, L_pid.1, SL_pid.1,
                         StateChannel.1, YL_pid.1, k.1, nonce.1, npr.1, otc.1, secretid.1, tc.1,
                         tuple.1
   )
   ]

// process: if tuple.1=<secretid.1, k.1, otc.1>
rule (modulo E) iftuplesecretidkotc_0_11111111111111[color=#806040,
                                                     issapicrule, role='Server']:
   [
   State_11111111111111( StateChannel, lock, L_pid.1, SL_pid.1,
                         StateChannel.1, YL_pid.1, k.1, nonce.1, npr.1, otc.1, secretid.1, tc.1,
                         tuple.1
   )
   ]
  --[ Pred_Eq( tuple.1, <secretid.1, k.1, otc.1> ) ]->
   [
   State_111111111111111( StateChannel, lock, L_pid.1, SL_pid.1,
                          StateChannel.1, YL_pid.1, k.1, nonce.1, npr.1, otc.1, secretid.1, tc.1,
                          tuple.1
   )
   ]

// process: if tuple.1=<secretid.1, k.1, otc.1>
rule (modulo E) iftuplesecretidkotc_1_11111111111111[color=#806040,
                                                     issapicrule, role='Server']:
   [
   State_11111111111111( StateChannel, lock, L_pid.1, SL_pid.1,
                         StateChannel.1, YL_pid.1, k.1, nonce.1, npr.1, otc.1, secretid.1, tc.1,
                         tuple.1
   )
   ]
  --[ Pred_Not_Eq( tuple.1, <secretid.1, k.1, otc.1> ) ]->
   [
   State_111111111111112( StateChannel, lock, L_pid.1, SL_pid.1,
                          StateChannel.1, YL_pid.1, k.1, nonce.1, npr.1, otc.1, secretid.1, tc.1,
                          tuple.1
   )
   ]

restriction Restr_ifSmallerotctc_0_111111111111111_1:
  "∀ x #NOW x.1.
    (Restr_ifSmallerotctc_0_111111111111111_1( x, x.1 ) @ #NOW) ⇒
    (∃ z. x = (z++x.1))"

// process: if Smaller( otc.1, tc.1 )
rule (modulo E) ifSmallerotctc_0_111111111111111[color=#806040, issapicrule,
                                                 role='Server']:
   [
   State_111111111111111( StateChannel, lock, L_pid.1, SL_pid.1,
                          StateChannel.1, YL_pid.1, k.1, nonce.1, npr.1, otc.1, secretid.1, tc.1,
                          tuple.1
   )
   ]
  --[ Restr_ifSmallerotctc_0_111111111111111_1( tc.1, otc.1 ) ]->
   [
   State_1111111111111111( StateChannel, lock, L_pid.1, SL_pid.1,
                           StateChannel.1, YL_pid.1, k.1, nonce.1, npr.1, otc.1, secretid.1, tc.1,
                           tuple.1
   )
   ]

restriction Restr_ifSmallerotctc_1_111111111111111_1:
  "∀ x #NOW x.1.
    (Restr_ifSmallerotctc_1_111111111111111_1( x, x.1 ) @ #NOW) ⇒
    (¬(∃ z. x = (z++x.1)))"
  // safety formula

// process: if Smaller( otc.1, tc.1 )
rule (modulo E) ifSmallerotctc_1_111111111111111[color=#806040, issapicrule,
                                                 role='Server']:
   [
   State_111111111111111( StateChannel, lock, L_pid.1, SL_pid.1,
                          StateChannel.1, YL_pid.1, k.1, nonce.1, npr.1, otc.1, secretid.1, tc.1,
                          tuple.1
   )
   ]
  --[ Restr_ifSmallerotctc_1_111111111111111_1( tc.1, otc.1 ) ]->
   [
   State_1111111111111112( StateChannel, lock, L_pid.1, SL_pid.1,
                           StateChannel.1, YL_pid.1, k.1, nonce.1, npr.1, otc.1, secretid.1, tc.1,
                           tuple.1
   )
   ]

// process: event InitStuff( L_pid.1, secretid.1, k.1, tuple.1, otc.1, tc.1 );
rule (modulo E) eventInitStuffLpidsecretidktupleotctc_0_1111111111111111[color=#806040,
                                                                         issapicrule, role='Server']:
   [
   State_1111111111111111( StateChannel, lock, L_pid.1, SL_pid.1,
                           StateChannel.1, YL_pid.1, k.1, nonce.1, npr.1, otc.1, secretid.1, tc.1,
                           tuple.1
   )
   ]
  --[ InitStuff( L_pid.1, secretid.1, k.1, tuple.1, otc.1, tc.1 ) ]->
   [
   State_11111111111111111( StateChannel, lock, L_pid.1, SL_pid.1,
                            StateChannel.1, YL_pid.1, k.1, nonce.1, npr.1, otc.1, secretid.1, tc.1,
                            tuple.1
   )
   ]

// process: event Login( L_pid.1, k.1, tc.1 );
rule (modulo E) eventLoginLpidktc_0_11111111111111111[color=#806040,
                                                      issapicrule, role='Server']:
   [
   State_11111111111111111( StateChannel, lock, L_pid.1, SL_pid.1,
                            StateChannel.1, YL_pid.1, k.1, nonce.1, npr.1, otc.1, secretid.1, tc.1,
                            tuple.1
   )
   ]
  --[ Login( L_pid.1, k.1, tc.1 ) ]->
   [
   State_111111111111111111( StateChannel, lock, L_pid.1, SL_pid.1,
                             StateChannel.1, YL_pid.1, k.1, nonce.1, npr.1, otc.1, secretid.1, tc.1,
                             tuple.1
   )
   ]

// process: insert SL_pid.1,<secretid.1, k.1, tc.1>;
rule (modulo E) insertSLpidsecretidktc_0_111111111111111111[color=#806040,
                                                            issapicrule, role='Server']:
   [
   State_111111111111111111( StateChannel, lock, L_pid.1, SL_pid.1,
                             StateChannel.1, YL_pid.1, k.1, nonce.1, npr.1, otc.1, secretid.1, tc.1,
                             tuple.1
   )
   ]
  --[ Insert( SL_pid.1, <secretid.1, k.1, tc.1> ) ]->
   [
   State_1111111111111111111( StateChannel, lock, L_pid.1, SL_pid.1,
                              StateChannel.1, YL_pid.1, k.1, nonce.1, npr.1, otc.1, secretid.1, tc.1,
                              tuple.1
   )
   ]

// process: unlock SL_pid.1;
rule (modulo E) unlockSLpid_0_1111111111111111111[color=#806040, issapicrule, role='Server']:
   [
   State_1111111111111111111( StateChannel, lock, L_pid.1, SL_pid.1,
                              StateChannel.1, YL_pid.1, k.1, nonce.1, npr.1, otc.1, secretid.1, tc.1,
                              tuple.1
   )
   ]
  --[ Unlock_0( '0', lock, SL_pid.1 ), Unlock( '0', lock, SL_pid.1 ) ]->
   [
   State_11111111111111111111( StateChannel, lock, L_pid.1, SL_pid.1,
                               StateChannel.1, YL_pid.1, k.1, nonce.1, npr.1, otc.1, secretid.1, tc.1,
                               tuple.1
   )
   ]

// process: 0
rule (modulo E) p_0_11111111111111111111[color=#806040,
                                         issapicrule, role='Server']:
   [
   State_11111111111111111111( StateChannel, lock, L_pid.1, SL_pid.1,
                               StateChannel.1, YL_pid.1, k.1, nonce.1, npr.1, otc.1, secretid.1, tc.1,
                               tuple.1
   )
   ]
  -->
   [ ]

// process: 0
rule (modulo E) p_0_1111111111111112[color=#806040,
                                     issapicrule, role='Server']:
   [
   State_1111111111111112( StateChannel, lock, L_pid.1, SL_pid.1,
                           StateChannel.1, YL_pid.1, k.1, nonce.1, npr.1, otc.1, secretid.1, tc.1,
                           tuple.1
   )
   ]
  -->
   [ ]

// process: 0
rule (modulo E) p_0_111111111111112[color=#806040,
                                    issapicrule, role='Server']:
   [
   State_111111111111112( StateChannel, lock, L_pid.1, SL_pid.1,
                          StateChannel.1, YL_pid.1, k.1, nonce.1, npr.1, otc.1, secretid.1, tc.1,
                          tuple.1
   )
   ]
  -->
   [ ]

// process: 0
rule (modulo E) p_0_1111111111112[color=#806040,
                                  issapicrule, role='Server']:
   [
   State_1111111111112( StateChannel, lock, L_pid.1, SL_pid.1,
                        StateChannel.1, YL_pid.1, k.1, nonce.1, npr.1, secretid.1, tc.1
   )
   ]
  -->
   [ ]

// process: new k.2;
rule (modulo E) newk_0_111111112[color=#ffffff,
                                 issapicrule, role='Process']:
   [
   State_111111112( StateChannel, L_pid.1, SL_pid.1, StateChannel.1,
                    YL_pid.1
   ),
   Fr( k.2 )
   ]
  -->
   [
   State_1111111121( StateChannel, L_pid.1, SL_pid.1, StateChannel.1,
                     YL_pid.1, k.2
   )
   ]

// process: event Sec( k.2 );
rule (modulo E) eventSeck_0_1111111121[color=#ffffff, issapicrule, role='Process']:
   [
   State_1111111121( StateChannel, L_pid.1, SL_pid.1, StateChannel.1,
                     YL_pid.1, k.2
   )
   ]
  --[ Sec( k.2 ) ]->
   [
   State_11111111211( StateChannel, L_pid.1, SL_pid.1, StateChannel.1,
                      YL_pid.1, k.2
   )
   ]

// process: new secretid.2;
rule (modulo E) newsecretid_0_11111111211[color=#ffffff, issapicrule, role='Process']:
   [
   State_11111111211( StateChannel, L_pid.1, SL_pid.1, StateChannel.1,
                      YL_pid.1, k.2
   ),
   Fr( secretid.2 )
   ]
  -->
   [
   State_111111112111( StateChannel, L_pid.1, SL_pid.1, StateChannel.1,
                       YL_pid.1, k.2, secretid.2
   )
   ]

// process: insert SL_pid.1,<secretid.2, k.2, 'zero'>;
rule (modulo E) insertSLpidsecretidkzero_0_111111112111[color=#ffffff,
                                                        issapicrule, role='Process']:
   [
   State_111111112111( StateChannel, L_pid.1, SL_pid.1, StateChannel.1,
                       YL_pid.1, k.2, secretid.2
   )
   ]
  --[ Insert( SL_pid.1, <secretid.2, k.2, 'zero'> ) ]->
   [
   State_1111111121111( StateChannel, L_pid.1, SL_pid.1, StateChannel.1,
                        YL_pid.1, k.2, secretid.2
   )
   ]

// process: insert YL_pid.1,('one'++'zero');
rule (modulo E) insertYLpidonezero_0_1111111121111[color=#ffffff, issapicrule,
                                                   role='Process']:
   [
   State_1111111121111( StateChannel, L_pid.1, SL_pid.1, StateChannel.1,
                        YL_pid.1, k.2, secretid.2
   )
   ]
  --[ Insert( YL_pid.1, ('one'++'zero') ) ]->
   [
   State_11111111211111( StateChannel, L_pid.1, SL_pid.1, StateChannel.1,
                         YL_pid.1, k.2, secretid.2
   )
   ]

// process: event YubiInit( L_pid.1, secretid.2, k.2 );
rule (modulo E) eventYubiInitLpidsecretidk_0_11111111211111[color=#ffffff,
                                                            issapicrule, role='Process']:
   [
   State_11111111211111( StateChannel, L_pid.1, SL_pid.1, StateChannel.1,
                         YL_pid.1, k.2, secretid.2
   )
   ]
  --[ YubiInit( L_pid.1, secretid.2, k.2 ) ]->
   [
   State_111111112111111( StateChannel, L_pid.1, SL_pid.1, StateChannel.1,
                          YL_pid.1, k.2, secretid.2
   )
   ]

// process: !
rule (modulo E) p_0_111111112111111[color=#ffffff,
                                    issapicrule, role='Process']:
   [
   State_111111112111111( StateChannel, L_pid.1, SL_pid.1, StateChannel.1,
                          YL_pid.1, k.2, secretid.2
   )
   ]
  -->
   [
   !Semistate_1111111121111111( StateChannel, L_pid.1, SL_pid.1,
                                StateChannel.1, YL_pid.1, k.2, secretid.2
   )
   ]

// process: !
rule (modulo E) p_1_111111112111111[color=#ffffff,
                                    issapicrule, role='Process']:
   [
   !Semistate_1111111121111111( StateChannel, L_pid.1, SL_pid.1,
                                StateChannel.1, YL_pid.1, k.2, secretid.2
   )
   ]
  -->
   [
   State_1111111121111111( StateChannel, L_pid.1, SL_pid.1, StateChannel.1,
                           YL_pid.1, k.2, secretid.2
   )
   ]

// process: Yubikey(L_pid.1, YL_pid.1, SL_pid.1, secretid.2, k.2);
rule (modulo E) YubikeyLpidYLpidSLpidsecretidk_0_1111111121111111[color=#ffffff,
                                                                  issapicrule, role='Process']:
   [
   State_1111111121111111( StateChannel, L_pid.1, SL_pid.1, StateChannel.1,
                           YL_pid.1, k.2, secretid.2
   )
   ]
  -->
   [
   State_11111111211111111( StateChannel, L_pid.1, SL_pid.1, StateChannel.1,
                            YL_pid.1, k.2, secretid.2
   )
   ]

// process: !
rule (modulo E) p_0_11111111211111111[color=#805140,
                                      issapicrule, role='Yubikey']:
   [
   State_11111111211111111( StateChannel, L_pid.1, SL_pid.1, StateChannel.1,
                            YL_pid.1, k.2, secretid.2
   )
   ]
  -->
   [
   !Semistate_111111112111111111( StateChannel, L_pid.1, SL_pid.1,
                                  StateChannel.1, YL_pid.1, k.2, secretid.2
   )
   ]

// process: !
rule (modulo E) p_1_11111111211111111[color=#805140,
                                      issapicrule, role='Yubikey']:
   [
   !Semistate_111111112111111111( StateChannel, L_pid.1, SL_pid.1,
                                  StateChannel.1, YL_pid.1, k.2, secretid.2
   )
   ]
  -->
   [
   State_111111112111111111( StateChannel, L_pid.1, SL_pid.1,
                             StateChannel.1, YL_pid.1, k.2, secretid.2
   )
   ]

// process: |
rule (modulo E) p_0_111111112111111111[color=#805140,
                                       issapicrule, role='Yubikey']:
   [
   State_111111112111111111( StateChannel, L_pid.1, SL_pid.1,
                             StateChannel.1, YL_pid.1, k.2, secretid.2
   )
   ]
  -->
   [
   State_1111111121111111111( StateChannel, L_pid.1, SL_pid.1,
                              StateChannel.1, YL_pid.1, k.2, secretid.2
   ),
   State_1111111121111111112( StateChannel, L_pid.1, SL_pid.1,
                              StateChannel.1, YL_pid.1, k.2, secretid.2
   )
   ]

// process: lock YL_pid.1;
rule (modulo E) lockYLpid_0_1111111121111111111[color=#805140, issapicrule, role='Yubikey']:
   [
   State_1111111121111111111( StateChannel, L_pid.1, SL_pid.1,
                              StateChannel.1, YL_pid.1, k.2, secretid.2
   ),
   Fr( lock.1 )
   ]
  --[ Lock_1( '1', lock.1, YL_pid.1 ), Lock( '1', lock.1, YL_pid.1 ) ]->
   [
   State_11111111211111111111( StateChannel, L_pid.1, SL_pid.1,
                               StateChannel.1, YL_pid.1, lock.1, k.2, secretid.2
   )
   ]

// process: lookup YL_pid.1 as sc.1
rule (modulo E) lookupYLpidassc_0_11111111211111111111[color=#805140, no_derivcheck,
                                                       issapicrule, role='Yubikey']:
   [
   State_11111111211111111111( StateChannel, L_pid.1, SL_pid.1,
                               StateChannel.1, YL_pid.1, lock.1, k.2, secretid.2
   )
   ]
  --[ IsIn( YL_pid.1, sc.1 ) ]->
   [
   State_111111112111111111111( StateChannel, L_pid.1, SL_pid.1,
                                StateChannel.1, YL_pid.1, lock.1, sc.1, k.2, secretid.2
   )
   ]

// process: lookup YL_pid.1 as sc.1
rule (modulo E) lookupYLpidassc_1_11111111211111111111[color=#805140, no_derivcheck,
                                                       issapicrule, role='Yubikey']:
   [
   State_11111111211111111111( StateChannel, L_pid.1, SL_pid.1,
                               StateChannel.1, YL_pid.1, lock.1, k.2, secretid.2
   )
   ]
  --[ IsNotSet( YL_pid.1 ) ]->
   [
   State_111111112111111111112( StateChannel, L_pid.1, SL_pid.1,
                                StateChannel.1, YL_pid.1, lock.1, k.2, secretid.2
   )
   ]

// process: in(=sc.1);
rule (modulo E) insc_0_111111112111111111111[color=#805140, issapicrule, role='Yubikey']:
   [
   State_111111112111111111111( StateChannel, L_pid.1, SL_pid.1,
                                StateChannel.1, YL_pid.1, lock.1, sc.1, k.2, secretid.2
   ),
   In( sc.1 )
   ]
  -->
   [
   State_1111111121111111111111( StateChannel, L_pid.1, SL_pid.1,
                                 StateChannel.1, YL_pid.1, lock.1, sc.1, k.2, secretid.2
   )
   ]

// process: insert YL_pid.1,('one'++sc.1);
rule (modulo E) insertYLpidonesc_0_1111111121111111111111[color=#805140,
                                                          issapicrule, role='Yubikey']:
   [
   State_1111111121111111111111( StateChannel, L_pid.1, SL_pid.1,
                                 StateChannel.1, YL_pid.1, lock.1, sc.1, k.2, secretid.2
   )
   ]
  --[ Insert( YL_pid.1, ('one'++sc.1) ) ]->
   [
   State_11111111211111111111111( StateChannel, L_pid.1, SL_pid.1,
                                  StateChannel.1, YL_pid.1, lock.1, sc.1, k.2, secretid.2
   )
   ]

// process: unlock YL_pid.1;
rule (modulo E) unlockYLpid_0_11111111211111111111111[color=#805140, issapicrule,
                                                      role='Yubikey']:
   [
   State_11111111211111111111111( StateChannel, L_pid.1, SL_pid.1,
                                  StateChannel.1, YL_pid.1, lock.1, sc.1, k.2, secretid.2
   )
   ]
  --[ Unlock_1( '1', lock.1, YL_pid.1 ), Unlock( '1', lock.1, YL_pid.1 )
  ]->
   [
   State_111111112111111111111111( StateChannel, L_pid.1, SL_pid.1,
                                   StateChannel.1, YL_pid.1, lock.1, sc.1, k.2, secretid.2
   )
   ]

// process: 0
rule (modulo E) p_0_111111112111111111111111[color=#805140,
                                             issapicrule, role='Yubikey']:
   [
   State_111111112111111111111111( StateChannel, L_pid.1, SL_pid.1,
                                   StateChannel.1, YL_pid.1, lock.1, sc.1, k.2, secretid.2
   )
   ]
  -->
   [ ]

// process: 0
rule (modulo E) p_0_111111112111111111112[color=#805140,
                                          issapicrule, role='Yubikey']:
   [
   State_111111112111111111112( StateChannel, L_pid.1, SL_pid.1,
                                StateChannel.1, YL_pid.1, lock.1, k.2, secretid.2
   )
   ]
  -->
   [ ]

// process: lock YL_pid.1;
rule (modulo E) lockYLpid_0_1111111121111111112[color=#805140, issapicrule, role='Yubikey']:
   [
   State_1111111121111111112( StateChannel, L_pid.1, SL_pid.1,
                              StateChannel.1, YL_pid.1, k.2, secretid.2
   ),
   Fr( lock.2 )
   ]
  --[ Lock_2( '2', lock.2, YL_pid.1 ), Lock( '2', lock.2, YL_pid.1 ) ]->
   [
   State_11111111211111111121( StateChannel, L_pid.1, SL_pid.1,
                               StateChannel.1, YL_pid.1, k.2, lock.2, secretid.2
   )
   ]

// process: lookup YL_pid.1 as tc.2
rule (modulo E) lookupYLpidastc_0_11111111211111111121[color=#805140, no_derivcheck,
                                                       issapicrule, role='Yubikey']:
   [
   State_11111111211111111121( StateChannel, L_pid.1, SL_pid.1,
                               StateChannel.1, YL_pid.1, k.2, lock.2, secretid.2
   )
   ]
  --[ IsIn( YL_pid.1, tc.2 ) ]->
   [
   State_111111112111111111211( StateChannel, L_pid.1, SL_pid.1,
                                StateChannel.1, YL_pid.1, k.2, lock.2, secretid.2, tc.2
   )
   ]

// process: lookup YL_pid.1 as tc.2
rule (modulo E) lookupYLpidastc_1_11111111211111111121[color=#805140, no_derivcheck,
                                                       issapicrule, role='Yubikey']:
   [
   State_11111111211111111121( StateChannel, L_pid.1, SL_pid.1,
                               StateChannel.1, YL_pid.1, k.2, lock.2, secretid.2
   )
   ]
  --[ IsNotSet( YL_pid.1 ) ]->
   [
   State_111111112111111111212( StateChannel, L_pid.1, SL_pid.1,
                                StateChannel.1, YL_pid.1, k.2, lock.2, secretid.2
   )
   ]

// process: in(sc.2);
rule (modulo E) insc_0_111111112111111111211[color=#805140, issapicrule, role='Yubikey']:
   [
   State_111111112111111111211( StateChannel, L_pid.1, SL_pid.1,
                                StateChannel.1, YL_pid.1, k.2, lock.2, secretid.2, tc.2
   ),
   In( sc.2 )
   ]
  -->
   [
   State_1111111121111111112111( StateChannel, L_pid.1, SL_pid.1,
                                 StateChannel.1, YL_pid.1, k.2, lock.2, sc.2, secretid.2, tc.2
   )
   ]

// process: new nonce.2;
rule (modulo E) newnonce_0_1111111121111111112111[color=#805140, issapicrule, role='Yubikey']:
   [
   State_1111111121111111112111( StateChannel, L_pid.1, SL_pid.1,
                                 StateChannel.1, YL_pid.1, k.2, lock.2, sc.2, secretid.2, tc.2
   ),
   Fr( nonce.2 )
   ]
  -->
   [
   State_11111111211111111121111( StateChannel, L_pid.1, SL_pid.1,
                                  StateChannel.1, YL_pid.1, k.2, lock.2, nonce.2, sc.2, secretid.2, tc.2
   )
   ]

// process: new npr.2;
rule (modulo E) newnpr_0_11111111211111111121111[color=#805140, issapicrule, role='Yubikey']:
   [
   State_11111111211111111121111( StateChannel, L_pid.1, SL_pid.1,
                                  StateChannel.1, YL_pid.1, k.2, lock.2, nonce.2, sc.2, secretid.2, tc.2
   ),
   Fr( npr.2 )
   ]
  -->
   [
   State_111111112111111111211111( StateChannel, L_pid.1, SL_pid.1,
                                   StateChannel.1, YL_pid.1, k.2, lock.2, nonce.2, npr.2, sc.2, secretid.2,
                                   tc.2
   )
   ]

// process: event YubiPress( L_pid.1, secretid.2, k.2, tc.2 );
rule (modulo E) eventYubiPressLpidsecretidktc_0_111111112111111111211111[color=#805140,
                                                                         issapicrule, role='Yubikey']:
   [
   State_111111112111111111211111( StateChannel, L_pid.1, SL_pid.1,
                                   StateChannel.1, YL_pid.1, k.2, lock.2, nonce.2, npr.2, sc.2, secretid.2,
                                   tc.2
   )
   ]
  --[ YubiPress( L_pid.1, secretid.2, k.2, tc.2 ) ]->
   [
   State_1111111121111111112111111( StateChannel, L_pid.1, SL_pid.1,
                                    StateChannel.1, YL_pid.1, k.2, lock.2, nonce.2, npr.2, sc.2, secretid.2,
                                    tc.2
   )
   ]

// process: out(<L_pid.1, nonce.2, senc(<secretid.2, tc.2, npr.2>, k.2)>);
rule (modulo E) outLpidnoncesencsecretidtcnprk_0_1111111121111111112111111[color=#805140,
                                                                           issapicrule, role='Yubikey']:
   [
   State_1111111121111111112111111( StateChannel, L_pid.1, SL_pid.1,
                                    StateChannel.1, YL_pid.1, k.2, lock.2, nonce.2, npr.2, sc.2, secretid.2,
                                    tc.2
   )
   ]
  -->
   [
   State_11111111211111111121111111( StateChannel, L_pid.1, SL_pid.1,
                                     StateChannel.1, YL_pid.1, k.2, lock.2, nonce.2, npr.2, sc.2, secretid.2,
                                     tc.2
   ),
   Out( <L_pid.1, nonce.2, senc(<secretid.2, tc.2, npr.2>, k.2)> )
   ]

// process: insert YL_pid.1,('one'++tc.2);
rule (modulo E) insertYLpidonetc_0_11111111211111111121111111[color=#805140,
                                                              issapicrule, role='Yubikey']:
   [
   State_11111111211111111121111111( StateChannel, L_pid.1, SL_pid.1,
                                     StateChannel.1, YL_pid.1, k.2, lock.2, nonce.2, npr.2, sc.2, secretid.2,
                                     tc.2
   )
   ]
  --[ Insert( YL_pid.1, ('one'++tc.2) ) ]->
   [
   State_111111112111111111211111111( StateChannel, L_pid.1, SL_pid.1,
                                      StateChannel.1, YL_pid.1, k.2, lock.2, nonce.2, npr.2, sc.2, secretid.2,
                                      tc.2
   )
   ]

// process: unlock YL_pid.1;
rule (modulo E) unlockYLpid_0_111111112111111111211111111[color=#805140, issapicrule,
                                                          role='Yubikey']:
   [
   State_111111112111111111211111111( StateChannel, L_pid.1, SL_pid.1,
                                      StateChannel.1, YL_pid.1, k.2, lock.2, nonce.2, npr.2, sc.2, secretid.2,
                                      tc.2
   )
   ]
  --[ Unlock_2( '2', lock.2, YL_pid.1 ), Unlock( '2', lock.2, YL_pid.1 )
  ]->
   [
   State_1111111121111111112111111111( StateChannel, L_pid.1, SL_pid.1,
                                       StateChannel.1, YL_pid.1, k.2, lock.2, nonce.2, npr.2, sc.2,
                                       secretid.2, tc.2
   )
   ]

// process: 0
rule (modulo E) p_0_1111111121111111112111111111[color=#805140, issapicrule, role='Yubikey']:
   [
   State_1111111121111111112111111111( StateChannel, L_pid.1, SL_pid.1,
                                       StateChannel.1, YL_pid.1, k.2, lock.2, nonce.2, npr.2, sc.2,
                                       secretid.2, tc.2
   )
   ]
  -->
   [ ]

// process: 0
rule (modulo E) p_0_111111112111111111212[color=#805140,
                                          issapicrule, role='Yubikey']:
   [
   State_111111112111111111212( StateChannel, L_pid.1, SL_pid.1,
                                StateChannel.1, YL_pid.1, k.2, lock.2, secretid.2
   )
   ]
  -->
   [ ]

restriction set_in:
  "∀ x y #t3.
    (IsIn( x, y ) @ #t3) ⇒
    (∃ #t2.
      ((Insert( x, y ) @ #t2) ∧ (#t2 < #t3)) ∧
      (∀ #t1 yp.
        (Insert( x, yp ) @ #t1) ⇒ (((#t1 < #t2) ∨ (#t1 = #t2)) ∨ (#t3 < #t1))))"

restriction set_notin:
  "∀ x #t3.
    (IsNotSet( x ) @ #t3) ⇒ (∀ #t1 y. (Insert( x, y ) @ #t1) ⇒ (#t3 < #t1))"
  // safety formula

restriction predicate_eq:
  "∀ #i a b. (Pred_Eq( a, b ) @ #i) ⇒ (a = b)"
  // safety formula

restriction predicate_not_eq:
  "∀ #i a b. (Pred_Not_Eq( a, b ) @ #i) ⇒ (¬(a = b))"
  // safety formula

restriction single_session:
  "∀ #i #j. ((Init( ) @ #i) ∧ (Init( ) @ #j)) ⇒ (#i = #j)"
  // safety formula

restriction locking_0:
  "∀ p pp l x lp #t1 #t3.
    ((Lock_0( p, l, x ) @ #t1) ∧ (Lock( pp, lp, x ) @ #t3)) ⇒
    ((((#t1 < #t3) ∧
       (∃ #t2.
         (((((Unlock_0( p, l, x ) @ #t2) ∧ (#t1 < #t2)) ∧ (#t2 < #t3)) ∧
           (∀ #t0 pp.1. (Unlock( pp.1, l, x ) @ #t0) ⇒ (#t0 = #t2))) ∧
          (∀ pp.1 lpp #t0.
            (Lock( pp.1, lpp, x ) @ #t0) ⇒
            (((#t0 < #t1) ∨ (#t0 = #t1)) ∨ (#t2 < #t0)))) ∧
         (∀ pp.1 lpp #t0.
           (Unlock( pp.1, lpp, x ) @ #t0) ⇒
           (((#t0 < #t1) ∨ (#t2 < #t0)) ∨ (#t2 = #t0))))) ∨
      (#t3 < #t1)) ∨
     (#t1 = #t3))"

restriction locking_1:
  "∀ p pp l x lp #t1 #t3.
    ((Lock_1( p, l, x ) @ #t1) ∧ (Lock( pp, lp, x ) @ #t3)) ⇒
    ((((#t1 < #t3) ∧
       (∃ #t2.
         (((((Unlock_1( p, l, x ) @ #t2) ∧ (#t1 < #t2)) ∧ (#t2 < #t3)) ∧
           (∀ #t0 pp.1. (Unlock( pp.1, l, x ) @ #t0) ⇒ (#t0 = #t2))) ∧
          (∀ pp.1 lpp #t0.
            (Lock( pp.1, lpp, x ) @ #t0) ⇒
            (((#t0 < #t1) ∨ (#t0 = #t1)) ∨ (#t2 < #t0)))) ∧
         (∀ pp.1 lpp #t0.
           (Unlock( pp.1, lpp, x ) @ #t0) ⇒
           (((#t0 < #t1) ∨ (#t2 < #t0)) ∨ (#t2 = #t0))))) ∨
      (#t3 < #t1)) ∨
     (#t1 = #t3))"

restriction locking_2:
  "∀ p pp l x lp #t1 #t3.
    ((Lock_2( p, l, x ) @ #t1) ∧ (Lock( pp, lp, x ) @ #t3)) ⇒
    ((((#t1 < #t3) ∧
       (∃ #t2.
         (((((Unlock_2( p, l, x ) @ #t2) ∧ (#t1 < #t2)) ∧ (#t2 < #t3)) ∧
           (∀ #t0 pp.1. (Unlock( pp.1, l, x ) @ #t0) ⇒ (#t0 = #t2))) ∧
          (∀ pp.1 lpp #t0.
            (Lock( pp.1, lpp, x ) @ #t0) ⇒
            (((#t0 < #t1) ∨ (#t0 = #t1)) ∨ (#t2 < #t0)))) ∧
         (∀ pp.1 lpp #t0.
           (Unlock( pp.1, lpp, x ) @ #t0) ⇒
           (((#t0 < #t1) ∨ (#t2 < #t0)) ∨ (#t2 = #t0))))) ∨
      (#t3 < #t1)) ∨
     (#t1 = #t3))"

/* All wellformedness checks were successful. */


end
#end_spthy
