/- The spthy file from `encwrapdecunwrap-nolocks.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import Tamarin.DSL

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory EncWrapDecUnwrap

begin

// Function signature and definition of the equational theory E

functions: fst/1, pair/2, sdec/2, senc/2, snd/1
equations:
    fst(<x.1, x.2>) = x.1,
    sdec(senc(x.1, x.2), x.2) = x.1,
    snd(<x.1, x.2>) = x.2

heuristic: p

lemma can_obtain_key:
  exists-trace "∃ #i #j h k. (NewKey( h, k ) @ #i) ∧ (K( k ) @ #j)"
/*
guarded formula characterizing all satisfying traces:
"∃ #i #j h k. (NewKey( h, k ) @ #i) ∧ (K( k ) @ #j)"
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

// process: in('create');
rule (modulo E) increate_0_1111111[color=#ffffff, issapicrule, role='Process']:
   [ State_1111111( ), In( 'create' ) ] --> [ State_11111111( ) ]

// process: new h.1;
rule (modulo E) newh_0_11111111[color=#ffffff,
                                issapicrule, role='Process']:
   [ State_11111111( ), Fr( h.1 ) ] --> [ State_111111111( h.1 ) ]

// process: new k.1;
rule (modulo E) newk_0_111111111[color=#ffffff,
                                 issapicrule, role='Process']:
   [ State_111111111( h.1 ), Fr( k.1 ) ]
  -->
   [ State_1111111111( h.1, k.1 ) ]

// process: event NewKey( h.1, k.1 );
rule (modulo E) eventNewKeyhk_0_1111111111[color=#ffffff, issapicrule, role='Process']:
   [ State_1111111111( h.1, k.1 ) ]
  --[ NewKey( h.1, k.1 ) ]->
   [ State_11111111111( h.1, k.1 ) ]

// process: insert <'key', h.1>,k.1;
rule (modulo E) insertkeyhk_0_11111111111[color=#ffffff, issapicrule, role='Process']:
   [ State_11111111111( h.1, k.1 ) ]
  --[ Insert( <'key', h.1>, k.1 ) ]->
   [ State_111111111111( h.1, k.1 ) ]

// process: insert <'att', h.1>,'init';
rule (modulo E) insertatthinit_0_111111111111[color=#ffffff, issapicrule,
                                              role='Process']:
   [ State_111111111111( h.1, k.1 ) ]
  --[ Insert( <'att', h.1>, 'init' ) ]->
   [ State_1111111111111( h.1, k.1 ) ]

// process: out(h.1);
rule (modulo E) outh_0_1111111111111[color=#ffffff,
                                     issapicrule, role='Process']:
   [ State_1111111111111( h.1, k.1 ) ]
  -->
   [ State_11111111111111( h.1, k.1 ), Out( h.1 ) ]

// process: 0
rule (modulo E) p_0_11111111111111[color=#ffffff,
                                   issapicrule, role='Process']:
   [ State_11111111111111( h.1, k.1 ) ] --> [ ]

// process: in(<'set_wrap', h.2>);
rule (modulo E) insetwraph_0_1111112[color=#ffffff, issapicrule, role='Process']:
   [ State_1111112( ), In( <'set_wrap', h.2> ) ]
  -->
   [ State_11111121( h.2 ) ]

// process: lookup <'att', h.2> as a.1
rule (modulo E) lookupatthasa_0_11111121[color=#ffffff, no_derivcheck, issapicrule,
                                         role='Process']:
   [ State_11111121( h.2 ) ]
  --[ IsIn( <'att', h.2>, a.1 ) ]->
   [ State_111111211( a.1, h.2 ) ]

// process: lookup <'att', h.2> as a.1
rule (modulo E) lookupatthasa_1_11111121[color=#ffffff, no_derivcheck, issapicrule,
                                         role='Process']:
   [ State_11111121( h.2 ) ]
  --[ IsNotSet( <'att', h.2> ) ]->
   [ State_111111212( h.2 ) ]

// process: if a.1='init'
rule (modulo E) ifainit_0_111111211[color=#ffffff, issapicrule, role='Process']:
   [ State_111111211( a.1, h.2 ) ]
  --[ Pred_Eq( a.1, 'init' ) ]->
   [ State_1111112111( a.1, h.2 ) ]

// process: if a.1='init'
rule (modulo E) ifainit_1_111111211[color=#ffffff, issapicrule, role='Process']:
   [ State_111111211( a.1, h.2 ) ]
  --[ Pred_Not_Eq( a.1, 'init' ) ]->
   [ State_1111112112( a.1, h.2 ) ]

// process: delete <'att', h.2>;
rule (modulo E) deleteatth_0_1111112111[color=#ffffff, issapicrule, role='Process']:
   [ State_1111112111( a.1, h.2 ) ]
  --[ Delete( <'att', h.2> ) ]->
   [ State_11111121111( a.1, h.2 ) ]

// process: insert <'att', h.2>,'wrap';
rule (modulo E) insertatthwrap_0_11111121111[color=#ffffff, issapicrule,
                                             role='Process']:
   [ State_11111121111( a.1, h.2 ) ]
  --[ Insert( <'att', h.2>, 'wrap' ) ]->
   [ State_111111211111( a.1, h.2 ) ]

// process: event WrapHandle( h.2 );
rule (modulo E) eventWrapHandleh_0_111111211111[color=#ffffff, issapicrule,
                                                role='Process']:
   [ State_111111211111( a.1, h.2 ) ]
  --[ WrapHandle( h.2 ) ]->
   [ State_1111112111111( a.1, h.2 ) ]

// process: 0
rule (modulo E) p_0_1111112111111[color=#ffffff,
                                  issapicrule, role='Process']:
   [ State_1111112111111( a.1, h.2 ) ] --> [ ]

// process: 0
rule (modulo E) p_0_1111112112[color=#ffffff, issapicrule,
                               role='Process']:
   [ State_1111112112( a.1, h.2 ) ] --> [ ]

// process: 0
rule (modulo E) p_0_111111212[color=#ffffff, issapicrule,
                              role='Process']:
   [ State_111111212( h.2 ) ] --> [ ]

// process: in(<'set_dec', h.3>);
rule (modulo E) insetdech_0_111112[color=#ffffff, issapicrule, role='Process']:
   [ State_111112( ), In( <'set_dec', h.3> ) ] --> [ State_1111121( h.3 ) ]

// process: lookup <'att', h.3> as a.2
rule (modulo E) lookupatthasa_0_1111121[color=#ffffff, no_derivcheck, issapicrule,
                                        role='Process']:
   [ State_1111121( h.3 ) ]
  --[ IsIn( <'att', h.3>, a.2 ) ]->
   [ State_11111211( a.2, h.3 ) ]

// process: lookup <'att', h.3> as a.2
rule (modulo E) lookupatthasa_1_1111121[color=#ffffff, no_derivcheck, issapicrule,
                                        role='Process']:
   [ State_1111121( h.3 ) ]
  --[ IsNotSet( <'att', h.3> ) ]->
   [ State_11111212( h.3 ) ]

// process: if a.2='init'
rule (modulo E) ifainit_0_11111211[color=#ffffff, issapicrule, role='Process']:
   [ State_11111211( a.2, h.3 ) ]
  --[ Pred_Eq( a.2, 'init' ) ]->
   [ State_111112111( a.2, h.3 ) ]

// process: if a.2='init'
rule (modulo E) ifainit_1_11111211[color=#ffffff, issapicrule, role='Process']:
   [ State_11111211( a.2, h.3 ) ]
  --[ Pred_Not_Eq( a.2, 'init' ) ]->
   [ State_111112112( a.2, h.3 ) ]

// process: delete <'att', h.3>;
rule (modulo E) deleteatth_0_111112111[color=#ffffff, issapicrule, role='Process']:
   [ State_111112111( a.2, h.3 ) ]
  --[ Delete( <'att', h.3> ) ]->
   [ State_1111121111( a.2, h.3 ) ]

// process: insert <'att', h.3>,'dec';
rule (modulo E) insertatthdec_0_1111121111[color=#ffffff, issapicrule, role='Process']:
   [ State_1111121111( a.2, h.3 ) ]
  --[ Insert( <'att', h.3>, 'dec' ) ]->
   [ State_11111211111( a.2, h.3 ) ]

// process: 0
rule (modulo E) p_0_11111211111[color=#ffffff, issapicrule,
                                role='Process']:
   [ State_11111211111( a.2, h.3 ) ] --> [ ]

// process: 0
rule (modulo E) p_0_111112112[color=#ffffff, issapicrule,
                              role='Process']:
   [ State_111112112( a.2, h.3 ) ] --> [ ]

// process: 0
rule (modulo E) p_0_11111212[color=#ffffff, issapicrule,
                             role='Process']:
   [ State_11111212( h.3 ) ] --> [ ]

// process: in(<h.4, senc(m.1, k.2)>);
rule (modulo E) inhsencmk_0_11112[color=#ffffff, issapicrule, role='Process']:
   [ State_11112( ), In( <h.4, senc(m.1, k.2)> ) ]
  -->
   [ State_111121( m.1, k.2, h.4 ) ]

// process: lookup <'att', h.4> as a.3
rule (modulo E) lookupatthasa_0_111121[color=#ffffff, no_derivcheck, issapicrule,
                                       role='Process']:
   [ State_111121( m.1, k.2, h.4 ) ]
  --[ IsIn( <'att', h.4>, a.3 ) ]->
   [ State_1111211( m.1, k.2, a.3, h.4 ) ]

// process: lookup <'att', h.4> as a.3
rule (modulo E) lookupatthasa_1_111121[color=#ffffff, no_derivcheck, issapicrule,
                                       role='Process']:
   [ State_111121( m.1, k.2, h.4 ) ]
  --[ IsNotSet( <'att', h.4> ) ]->
   [ State_1111212( m.1, k.2, h.4 ) ]

// process: if a.3='dec'
rule (modulo E) ifadec_0_1111211[color=#ffffff,
                                 issapicrule, role='Process']:
   [ State_1111211( m.1, k.2, a.3, h.4 ) ]
  --[ Pred_Eq( a.3, 'dec' ) ]->
   [ State_11112111( m.1, k.2, a.3, h.4 ) ]

// process: if a.3='dec'
rule (modulo E) ifadec_1_1111211[color=#ffffff,
                                 issapicrule, role='Process']:
   [ State_1111211( m.1, k.2, a.3, h.4 ) ]
  --[ Pred_Not_Eq( a.3, 'dec' ) ]->
   [ State_11112112( m.1, k.2, a.3, h.4 ) ]

// process: lookup <'key', h.4> as kp.1
rule (modulo E) lookupkeyhaskp_0_11112111[color=#ffffff, no_derivcheck, issapicrule,
                                          role='Process']:
   [ State_11112111( m.1, k.2, a.3, h.4 ) ]
  --[ IsIn( <'key', h.4>, kp.1 ) ]->
   [ State_111121111( kp.1, m.1, k.2, a.3, h.4 ) ]

// process: lookup <'key', h.4> as kp.1
rule (modulo E) lookupkeyhaskp_1_11112111[color=#ffffff, no_derivcheck, issapicrule,
                                          role='Process']:
   [ State_11112111( m.1, k.2, a.3, h.4 ) ]
  --[ IsNotSet( <'key', h.4> ) ]->
   [ State_111121112( m.1, k.2, a.3, h.4 ) ]

// process: if kp.1=k.2
rule (modulo E) ifkpk_0_111121111[color=#ffffff,
                                  issapicrule, role='Process']:
   [ State_111121111( kp.1, m.1, k.2, a.3, h.4 ) ]
  --[ Pred_Eq( kp.1, k.2 ) ]->
   [ State_1111211111( kp.1, m.1, k.2, a.3, h.4 ) ]

// process: if kp.1=k.2
rule (modulo E) ifkpk_1_111121111[color=#ffffff,
                                  issapicrule, role='Process']:
   [ State_111121111( kp.1, m.1, k.2, a.3, h.4 ) ]
  --[ Pred_Not_Eq( kp.1, k.2 ) ]->
   [ State_1111211112( kp.1, m.1, k.2, a.3, h.4 ) ]

// process: event DecUsing( k.2, m.1 );
rule (modulo E) eventDecUsingkm_0_1111211111[color=#ffffff, issapicrule,
                                             role='Process']:
   [ State_1111211111( kp.1, m.1, k.2, a.3, h.4 ) ]
  --[ DecUsing( k.2, m.1 ) ]->
   [ State_11112111111( kp.1, m.1, k.2, a.3, h.4 ) ]

// process: out(m.1);
rule (modulo E) outm_0_11112111111[color=#ffffff,
                                   issapicrule, role='Process']:
   [ State_11112111111( kp.1, m.1, k.2, a.3, h.4 ) ]
  -->
   [ State_111121111111( kp.1, m.1, k.2, a.3, h.4 ), Out( m.1 ) ]

// process: 0
rule (modulo E) p_0_111121111111[color=#ffffff, issapicrule,
                                 role='Process']:
   [ State_111121111111( kp.1, m.1, k.2, a.3, h.4 ) ] --> [ ]

// process: 0
rule (modulo E) p_0_1111211112[color=#ffffff, issapicrule,
                               role='Process']:
   [ State_1111211112( kp.1, m.1, k.2, a.3, h.4 ) ] --> [ ]

// process: 0
rule (modulo E) p_0_111121112[color=#ffffff, issapicrule,
                              role='Process']:
   [ State_111121112( m.1, k.2, a.3, h.4 ) ] --> [ ]

// process: 0
rule (modulo E) p_0_11112112[color=#ffffff, issapicrule,
                             role='Process']:
   [ State_11112112( m.1, k.2, a.3, h.4 ) ] --> [ ]

// process: 0
rule (modulo E) p_0_1111212[color=#ffffff, issapicrule,
                            role='Process']:
   [ State_1111212( m.1, k.2, h.4 ) ] --> [ ]

// process: in(<h.5, m.2>);
rule (modulo E) inhm_0_1112[color=#ffffff,
                            issapicrule, role='Process']:
   [ State_1112( ), In( <h.5, m.2> ) ] --> [ State_11121( m.2, h.5 ) ]

// process: lookup <'att', h.5> as a.4
rule (modulo E) lookupatthasa_0_11121[color=#ffffff, no_derivcheck, issapicrule,
                                      role='Process']:
   [ State_11121( m.2, h.5 ) ]
  --[ IsIn( <'att', h.5>, a.4 ) ]->
   [ State_111211( m.2, a.4, h.5 ) ]

// process: lookup <'att', h.5> as a.4
rule (modulo E) lookupatthasa_1_11121[color=#ffffff, no_derivcheck, issapicrule,
                                      role='Process']:
   [ State_11121( m.2, h.5 ) ]
  --[ IsNotSet( <'att', h.5> ) ]->
   [ State_111212( m.2, h.5 ) ]

// process: if a.4='dec'
rule (modulo E) ifadec_0_111211[color=#ffffff,
                                issapicrule, role='Process']:
   [ State_111211( m.2, a.4, h.5 ) ]
  --[ Pred_Eq( a.4, 'dec' ) ]->
   [ State_1112111( m.2, a.4, h.5 ) ]

// process: if a.4='dec'
rule (modulo E) ifadec_1_111211[color=#ffffff,
                                issapicrule, role='Process']:
   [ State_111211( m.2, a.4, h.5 ) ]
  --[ Pred_Not_Eq( a.4, 'dec' ) ]->
   [ State_1112112( m.2, a.4, h.5 ) ]

// process: lookup <'key', h.5> as k.3
rule (modulo E) lookupkeyhask_0_1112111[color=#ffffff, no_derivcheck, issapicrule,
                                        role='Process']:
   [ State_1112111( m.2, a.4, h.5 ) ]
  --[ IsIn( <'key', h.5>, k.3 ) ]->
   [ State_11121111( m.2, k.3, a.4, h.5 ) ]

// process: lookup <'key', h.5> as k.3
rule (modulo E) lookupkeyhask_1_1112111[color=#ffffff, no_derivcheck, issapicrule,
                                        role='Process']:
   [ State_1112111( m.2, a.4, h.5 ) ]
  --[ IsNotSet( <'key', h.5> ) ]->
   [ State_11121112( m.2, a.4, h.5 ) ]

// process: event EncUsing( k.3, m.2 );
rule (modulo E) eventEncUsingkm_0_11121111[color=#ffffff, issapicrule,
                                           role='Process']:
   [ State_11121111( m.2, k.3, a.4, h.5 ) ]
  --[ EncUsing( k.3, m.2 ) ]->
   [ State_111211111( m.2, k.3, a.4, h.5 ) ]

// process: out(senc(m.2, k.3));
rule (modulo E) outsencmk_0_111211111[color=#ffffff, issapicrule, role='Process']:
   [ State_111211111( m.2, k.3, a.4, h.5 ) ]
  -->
   [ State_1112111111( m.2, k.3, a.4, h.5 ), Out( senc(m.2, k.3) ) ]

// process: 0
rule (modulo E) p_0_1112111111[color=#ffffff, issapicrule,
                               role='Process']:
   [ State_1112111111( m.2, k.3, a.4, h.5 ) ] --> [ ]

// process: 0
rule (modulo E) p_0_11121112[color=#ffffff, issapicrule,
                             role='Process']:
   [ State_11121112( m.2, a.4, h.5 ) ] --> [ ]

// process: 0
rule (modulo E) p_0_1112112[color=#ffffff, issapicrule,
                            role='Process']:
   [ State_1112112( m.2, a.4, h.5 ) ] --> [ ]

// process: 0
rule (modulo E) p_0_111212[color=#ffffff, issapicrule,
                           role='Process']:
   [ State_111212( m.2, h.5 ) ] --> [ ]

// process: in(<h1.1, h2.1>);
rule (modulo E) inhh_0_112[color=#ffffff,
                           issapicrule, role='Process']:
   [ State_112( ), In( <h1.1, h2.1> ) ] --> [ State_1121( h1.1, h2.1 ) ]

// process: lookup <'att', h1.1> as a1.1
rule (modulo E) lookupatthasa_0_1121[color=#ffffff, no_derivcheck, issapicrule,
                                     role='Process']:
   [ State_1121( h1.1, h2.1 ) ]
  --[ IsIn( <'att', h1.1>, a1.1 ) ]->
   [ State_11211( a1.1, h1.1, h2.1 ) ]

// process: lookup <'att', h1.1> as a1.1
rule (modulo E) lookupatthasa_1_1121[color=#ffffff, no_derivcheck, issapicrule,
                                     role='Process']:
   [ State_1121( h1.1, h2.1 ) ]
  --[ IsNotSet( <'att', h1.1> ) ]->
   [ State_11212( h1.1, h2.1 ) ]

// process: if a1.1='wrap'
rule (modulo E) ifawrap_0_11211[color=#ffffff,
                                issapicrule, role='Process']:
   [ State_11211( a1.1, h1.1, h2.1 ) ]
  --[ Pred_Eq( a1.1, 'wrap' ) ]->
   [ State_112111( a1.1, h1.1, h2.1 ) ]

// process: if a1.1='wrap'
rule (modulo E) ifawrap_1_11211[color=#ffffff,
                                issapicrule, role='Process']:
   [ State_11211( a1.1, h1.1, h2.1 ) ]
  --[ Pred_Not_Eq( a1.1, 'wrap' ) ]->
   [ State_112112( a1.1, h1.1, h2.1 ) ]

// process: lookup <'key', h1.1> as k1.1
rule (modulo E) lookupkeyhask_0_112111[color=#ffffff, no_derivcheck, issapicrule,
                                       role='Process']:
   [ State_112111( a1.1, h1.1, h2.1 ) ]
  --[ IsIn( <'key', h1.1>, k1.1 ) ]->
   [ State_1121111( a1.1, h1.1, h2.1, k1.1 ) ]

// process: lookup <'key', h1.1> as k1.1
rule (modulo E) lookupkeyhask_1_112111[color=#ffffff, no_derivcheck, issapicrule,
                                       role='Process']:
   [ State_112111( a1.1, h1.1, h2.1 ) ]
  --[ IsNotSet( <'key', h1.1> ) ]->
   [ State_1121112( a1.1, h1.1, h2.1 ) ]

// process: lookup <'key', h2.1> as k2.1
rule (modulo E) lookupkeyhask_0_1121111[color=#ffffff, no_derivcheck, issapicrule,
                                        role='Process']:
   [ State_1121111( a1.1, h1.1, h2.1, k1.1 ) ]
  --[ IsIn( <'key', h2.1>, k2.1 ) ]->
   [ State_11211111( a1.1, h1.1, h2.1, k1.1, k2.1 ) ]

// process: lookup <'key', h2.1> as k2.1
rule (modulo E) lookupkeyhask_1_1121111[color=#ffffff, no_derivcheck, issapicrule,
                                        role='Process']:
   [ State_1121111( a1.1, h1.1, h2.1, k1.1 ) ]
  --[ IsNotSet( <'key', h2.1> ) ]->
   [ State_11211112( a1.1, h1.1, h2.1, k1.1 ) ]

// process: event Wrap( k1.1, k2.1 );
rule (modulo E) eventWrapkk_0_11211111[color=#ffffff, issapicrule, role='Process']:
   [ State_11211111( a1.1, h1.1, h2.1, k1.1, k2.1 ) ]
  --[ Wrap( k1.1, k2.1 ) ]->
   [ State_112111111( a1.1, h1.1, h2.1, k1.1, k2.1 ) ]

// process: out(senc(k2.1, k1.1));
rule (modulo E) outsenckk_0_112111111[color=#ffffff, issapicrule, role='Process']:
   [ State_112111111( a1.1, h1.1, h2.1, k1.1, k2.1 ) ]
  -->
   [
   State_1121111111( a1.1, h1.1, h2.1, k1.1, k2.1 ), Out( senc(k2.1, k1.1) )
   ]

// process: 0
rule (modulo E) p_0_1121111111[color=#ffffff, issapicrule,
                               role='Process']:
   [ State_1121111111( a1.1, h1.1, h2.1, k1.1, k2.1 ) ] --> [ ]

// process: 0
rule (modulo E) p_0_11211112[color=#ffffff, issapicrule,
                             role='Process']:
   [ State_11211112( a1.1, h1.1, h2.1, k1.1 ) ] --> [ ]

// process: 0
rule (modulo E) p_0_1121112[color=#ffffff, issapicrule,
                            role='Process']:
   [ State_1121112( a1.1, h1.1, h2.1 ) ] --> [ ]

// process: 0
rule (modulo E) p_0_112112[color=#ffffff, issapicrule,
                           role='Process']:
   [ State_112112( a1.1, h1.1, h2.1 ) ] --> [ ]

// process: 0
rule (modulo E) p_0_11212[color=#ffffff, issapicrule,
                          role='Process']:
   [ State_11212( h1.1, h2.1 ) ] --> [ ]

// process: in(<h1.2, senc(m.3, k.4)>);
rule (modulo E) inhsencmk_0_12[color=#ffffff, issapicrule, role='Process']:
   [ State_12( ), In( <h1.2, senc(m.3, k.4)> ) ]
  -->
   [ State_121( h1.2, m.3, k.4 ) ]

// process: lookup <'att', h1.2> as a1.2
rule (modulo E) lookupatthasa_0_121[color=#ffffff, no_derivcheck, issapicrule,
                                    role='Process']:
   [ State_121( h1.2, m.3, k.4 ) ]
  --[ IsIn( <'att', h1.2>, a1.2 ) ]->
   [ State_1211( a1.2, h1.2, m.3, k.4 ) ]

// process: lookup <'att', h1.2> as a1.2
rule (modulo E) lookupatthasa_1_121[color=#ffffff, no_derivcheck, issapicrule,
                                    role='Process']:
   [ State_121( h1.2, m.3, k.4 ) ]
  --[ IsNotSet( <'att', h1.2> ) ]->
   [ State_1212( h1.2, m.3, k.4 ) ]

// process: if a1.2='wrap'
rule (modulo E) ifawrap_0_1211[color=#ffffff,
                               issapicrule, role='Process']:
   [ State_1211( a1.2, h1.2, m.3, k.4 ) ]
  --[ Pred_Eq( a1.2, 'wrap' ) ]->
   [ State_12111( a1.2, h1.2, m.3, k.4 ) ]

// process: if a1.2='wrap'
rule (modulo E) ifawrap_1_1211[color=#ffffff,
                               issapicrule, role='Process']:
   [ State_1211( a1.2, h1.2, m.3, k.4 ) ]
  --[ Pred_Not_Eq( a1.2, 'wrap' ) ]->
   [ State_12112( a1.2, h1.2, m.3, k.4 ) ]

// process: lookup <'key', h1.2> as k1.2
rule (modulo E) lookupkeyhask_0_12111[color=#ffffff, no_derivcheck, issapicrule,
                                      role='Process']:
   [ State_12111( a1.2, h1.2, m.3, k.4 ) ]
  --[ IsIn( <'key', h1.2>, k1.2 ) ]->
   [ State_121111( a1.2, h1.2, k1.2, m.3, k.4 ) ]

// process: lookup <'key', h1.2> as k1.2
rule (modulo E) lookupkeyhask_1_12111[color=#ffffff, no_derivcheck, issapicrule,
                                      role='Process']:
   [ State_12111( a1.2, h1.2, m.3, k.4 ) ]
  --[ IsNotSet( <'key', h1.2> ) ]->
   [ State_121112( a1.2, h1.2, m.3, k.4 ) ]

// process: if k1.2=k.4
rule (modulo E) ifkk_0_121111[color=#ffffff,
                              issapicrule, role='Process']:
   [ State_121111( a1.2, h1.2, k1.2, m.3, k.4 ) ]
  --[ Pred_Eq( k1.2, k.4 ) ]->
   [ State_1211111( a1.2, h1.2, k1.2, m.3, k.4 ) ]

// process: if k1.2=k.4
rule (modulo E) ifkk_1_121111[color=#ffffff,
                              issapicrule, role='Process']:
   [ State_121111( a1.2, h1.2, k1.2, m.3, k.4 ) ]
  --[ Pred_Not_Eq( k1.2, k.4 ) ]->
   [ State_1211112( a1.2, h1.2, k1.2, m.3, k.4 ) ]

// process: new h2.2;
rule (modulo E) newh_0_1211111[color=#ffffff,
                               issapicrule, role='Process']:
   [ State_1211111( a1.2, h1.2, k1.2, m.3, k.4 ), Fr( h2.2 ) ]
  -->
   [ State_12111111( a1.2, h1.2, h2.2, k1.2, m.3, k.4 ) ]

// process: event Unwrapped( h2.2, m.3 );
rule (modulo E) eventUnwrappedhm_0_12111111[color=#ffffff, issapicrule,
                                            role='Process']:
   [ State_12111111( a1.2, h1.2, h2.2, k1.2, m.3, k.4 ) ]
  --[ Unwrapped( h2.2, m.3 ) ]->
   [ State_121111111( a1.2, h1.2, h2.2, k1.2, m.3, k.4 ) ]

// process: insert <'key', h2.2>,m.3;
rule (modulo E) insertkeyhm_0_121111111[color=#ffffff, issapicrule, role='Process']:
   [ State_121111111( a1.2, h1.2, h2.2, k1.2, m.3, k.4 ) ]
  --[ Insert( <'key', h2.2>, m.3 ) ]->
   [ State_1211111111( a1.2, h1.2, h2.2, k1.2, m.3, k.4 ) ]

// process: insert <'attr', h2.2>,'wrap';
rule (modulo E) insertattrhwrap_0_1211111111[color=#ffffff, issapicrule,
                                             role='Process']:
   [ State_1211111111( a1.2, h1.2, h2.2, k1.2, m.3, k.4 ) ]
  --[ Insert( <'attr', h2.2>, 'wrap' ) ]->
   [ State_12111111111( a1.2, h1.2, h2.2, k1.2, m.3, k.4 ) ]

// process: 0
rule (modulo E) p_0_12111111111[color=#ffffff, issapicrule,
                                role='Process']:
   [ State_12111111111( a1.2, h1.2, h2.2, k1.2, m.3, k.4 ) ] --> [ ]

// process: 0
rule (modulo E) p_0_1211112[color=#ffffff, issapicrule,
                            role='Process']:
   [ State_1211112( a1.2, h1.2, k1.2, m.3, k.4 ) ] --> [ ]

// process: 0
rule (modulo E) p_0_121112[color=#ffffff, issapicrule,
                           role='Process']:
   [ State_121112( a1.2, h1.2, m.3, k.4 ) ] --> [ ]

// process: 0
rule (modulo E) p_0_12112[color=#ffffff, issapicrule,
                          role='Process']:
   [ State_12112( a1.2, h1.2, m.3, k.4 ) ] --> [ ]

// process: 0
rule (modulo E) p_0_1212[color=#ffffff, issapicrule,
                         role='Process']:
   [ State_1212( h1.2, m.3, k.4 ) ] --> [ ]

restriction set_in:
  "∀ x y #t3.
    (IsIn( x, y ) @ #t3) ⇒
    (∃ #t2.
      (((Insert( x, y ) @ #t2) ∧ (#t2 < #t3)) ∧
       (∀ #t1. (Delete( x ) @ #t1) ⇒ ((#t1 < #t2) ∨ (#t3 < #t1)))) ∧
      (∀ #t1 yp.
        (Insert( x, yp ) @ #t1) ⇒ (((#t1 < #t2) ∨ (#t1 = #t2)) ∨ (#t3 < #t1))))"

restriction set_notin:
  "∀ x #t3.
    (IsNotSet( x ) @ #t3) ⇒
    ((∀ #t1 y. (Insert( x, y ) @ #t1) ⇒ (#t3 < #t1)) ∨
     (∃ #t1.
       ((Delete( x ) @ #t1) ∧ (#t1 < #t3)) ∧
       (∀ #t2 y. ((Insert( x, y ) @ #t2) ∧ (#t2 < #t3)) ⇒ (#t2 < #t1))))"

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
