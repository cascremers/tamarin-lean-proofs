-- The theory of `examples/sapic/export/ExistingSapicModels/AKE.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `AKE.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory AKE

begin

// Function signature and definition of the equational theory E

builtins: dest-pairing
functions: adec/2 [destructor], aenc/2, check_rep/2 [destructor],
           first/1, get_rep/1 [destructor], pair/2, pk/1,
           rep/2 [private], report/1
equations:
    adec(aenc(x.1, pk(x.2)), x.2) = x.1,
    check_rep(rep(x.1, x.2), x.2) = x.1,
    first(<x, y>) = x,
    fst(<x.1, x.2>) = x.1,
    get_rep(rep(x.1, x.2)) = x.1,
    snd(<x.1, x.2>) = x.2

heuristic: p

predicate: Report( x, y )<=>¬(first(y) = 'loc')

lemma can_run_p:
  exists-trace "∃ #t h1 h2. Poutput( h1, h2 ) @ #t"
/*
guarded formula characterizing all satisfying traces:
"∃ #t h1 h2. (Poutput( h1, h2 ) @ #t)"
*/
by sorry

lemma can_run_v:
  exists-trace "∃ #t h1 h2. Voutput( h1, h2 ) @ #t"
/*
guarded formula characterizing all satisfying traces:
"∃ #t h1 h2. (Voutput( h1, h2 ) @ #t)"
*/
by sorry

lemma sanity1:
  exists-trace "∃ pka k #t1. SessionP( pka, k ) @ #t1"
/*
guarded formula characterizing all satisfying traces:
"∃ pka k #t1. (SessionP( pka, k ) @ #t1)"
*/
by sorry

lemma sanity2:
  exists-trace "∃ pka k #t1. SessionV( pka, k ) @ #t1"
/*
guarded formula characterizing all satisfying traces:
"∃ pka k #t1. (SessionV( pka, k ) @ #t1)"
*/
by sorry

lemma sanity3 [reuse]:
  all-traces
  "∀ pka k #t1.
    (SessionV( pka, k ) @ #t1) ⇒
    (∃ #t2. (SessionP( pka, k ) @ #t2) ∧ (#t2 < #t1))"
/*
guarded formula characterizing all counter-examples:
"∃ pka k #t1.
  (SessionV( pka, k ) @ #t1)
 ∧
  ∀ #t2. (SessionP( pka, k ) @ #t2) ⇒ ¬(#t2 < #t1)"
*/
by sorry

lemma secrecy [reuse]:
  all-traces
  "¬(∃ pka k #t1 #t2. (SessionV( pka, k ) @ #t1) ∧ (!KU( k ) @ #t2))"
/*
guarded formula characterizing all counter-examples:
"∃ pka k #t1 #t2. (SessionV( pka, k ) @ #t1) ∧ (!KU( k ) @ #t2)"
*/
by sorry

restriction Restr_ReportRule_1:
  "∀ x #NOW. (Restr_ReportRule_1( x ) @ #NOW) ⇒ (¬(x = 'loc'))"
  // safety formula

// process: |
rule (modulo E) ReportRule[color=#ffffff, issapicrule,
                           role='Process']:
   [ In( <x, loc> ) ]
  --[ Restr_ReportRule_1( first(loc) ) ]->
   [ Out( rep(x, loc) ) ]

// process: |
rule (modulo E) Init[color=#ffffff, issapicrule,
                     role='Process']:
   [ ] --[ Init( ) ]-> [ State_( ) ]

// process: |
rule (modulo E) p_0_[color=#ffffff, issapicrule,
                     role='Process']:
   [ State_( ) ] --> [ State_1( ), State_2( ) ]

// process: !
rule (modulo E) p_0_1[color=#ffffff, issapicrule,
                      role='Process']:
   [ State_1( ) ] --> [ !Semistate_11( ) ]

// process: !
rule (modulo E) p_1_1[color=#ffffff, issapicrule,
                      role='Process']:
   [ !Semistate_11( ) ] --> [ State_11( ) ]

// process: r();
rule (modulo E) r_0_11[color=#ffffff, issapicrule,
                       role='Process']:
   [ State_11( ) ] --> [ State_111( ) ]

// process: in(pkV.1);
rule (modulo E) inpkV_0_111[color=#405280,
                            issapicrule, role='r']:
   [ State_111( ), In( pkV.1 ) ] --> [ State_1111( pkV.1 ) ]

// process: !
rule (modulo E) p_0_1111[color=#405280, issapicrule,
                         role='r']:
   [ State_1111( pkV.1 ) ] --> [ !Semistate_11111( pkV.1 ) ]

// process: !
rule (modulo E) p_1_1111[color=#405280, issapicrule,
                         role='r']:
   [ !Semistate_11111( pkV.1 ) ] --> [ State_11111( pkV.1 ) ]

// process: new k.1;
rule (modulo E) newk_0_11111[color=#405280,
                             issapicrule, role='r']:
   [ State_11111( pkV.1 ), Fr( k.1 ) ] --> [ State_111111( k.1, pkV.1 ) ]

// process: event SessionP( pkV.1, k.1 );
rule (modulo E) eventSessionPpkVk_0_111111[color=#405280, issapicrule, role='r']:
   [ State_111111( k.1, pkV.1 ) ]
  --[ SessionP( pkV.1, k.1 ) ]->
   [ State_1111111( k.1, pkV.1 ) ]

// process: event Poutput( aenc(k.1, pkV.1), rep(aenc(k.1, pkV.1), <'loc', pkV.1>) );
rule (modulo E) eventPoutputaenckpkVrepaenckpkVlocpkV_0_1111111[color=#405280,
                                                                issapicrule, role='r']:
   [ State_1111111( k.1, pkV.1 ) ]
  --[ Poutput( aenc(k.1, pkV.1), rep(aenc(k.1, pkV.1), <'loc', pkV.1>) )
  ]->
   [ State_11111111( k.1, pkV.1 ) ]

// process: out(<aenc(k.1, pkV.1), rep(aenc(k.1, pkV.1), <'loc', pkV.1>)>);
rule (modulo E) outaenckpkVrepaenckpkVlocpkV_0_11111111[color=#405280,
                                                        issapicrule, role='r']:
   [ State_11111111( k.1, pkV.1 ) ]
  -->
   [
   State_111111111( k.1, pkV.1 ),
   Out( <aenc(k.1, pkV.1), rep(aenc(k.1, pkV.1), <'loc', pkV.1>)> )
   ]

// process: 0
rule (modulo E) p_0_111111111[color=#405280, issapicrule,
                              role='r']:
   [ State_111111111( k.1, pkV.1 ) ] --> [ ]

// process: !
rule (modulo E) p_0_2[color=#ffffff, issapicrule,
                      role='Process']:
   [ State_2( ) ] --> [ !Semistate_21( ) ]

// process: !
rule (modulo E) p_1_2[color=#ffffff, issapicrule,
                      role='Process']:
   [ !Semistate_21( ) ] --> [ State_21( ) ]

// process: v();
rule (modulo E) v_0_21[color=#ffffff, issapicrule,
                       role='Process']:
   [ State_21( ) ] --> [ State_211( ) ]

// process: new skV.1:skey;
rule (modulo E) newskVskey_0_211[color=#658040, issapicrule, role='v']:
   [ State_211( ), Fr( skV.1 ) ] --> [ State_2111( skV.1 ) ]

// process: event HonestP( pk(skV.1:skey), 'pubkey' );
rule (modulo E) eventHonestPpkskVskeypubkey_0_2111[color=#658040,
                                                   issapicrule, role='v']:
   [ State_2111( skV.1 ) ]
  --[ HonestP( pk(skV.1), 'pubkey' ) ]->
   [ State_21111( skV.1 ) ]

// process: out(pk(skV.1:skey));
rule (modulo E) outpkskVskey_0_21111[color=#658040, issapicrule, role='v']:
   [ State_21111( skV.1 ) ] --> [ State_211111( skV.1 ), Out( pk(skV.1) ) ]

// process: in(<cypher.1, signed.2>);
rule (modulo E) incyphersigned_0_211111[color=#658040, issapicrule, role='v']:
   [ State_211111( skV.1 ), In( <cypher.1, signed.2> ) ]
  -->
   [ State_2111111( cypher.1, skV.1, signed.2 ) ]

// process: let k.2=adec(cypher.1, skV.1:skey)
rule (modulo E) letkadeccypherskVskey_0_2111111[color=#658040, issapicrule,
                                                role='v']:
   [ State_2111111( cypher.1, skV.1, signed.2 ) ]
  -->
   [ Let_21111111( <cypher.1, skV.1>, cypher.1, skV.1, signed.2 ) ]

// process: let k.2=adec(cypher.1, skV.1:skey)
rule (modulo E) letkadeccypherskVskey_1_2111111[color=#658040, no_derivcheck,
                                                issapicrule, role='v']:
   [ Let_21111111( <aenc(x.3, pk(x.4)), x.4>, cypher.1, skV.1, signed.2 ) ]
  -->
   [ Let_211111101( x.3, cypher.1, skV.1, signed.2 ) ]

// process: let k.2=adec(cypher.1, skV.1:skey)
rule (modulo E) letkadeccypherskVskey_2_2111111[color=#658040, issapicrule,
                                                role='v']:
   [ Let_211111101( k.2, cypher.1, skV.1, signed.2 ) ]
  -->
   [ State_21111111( cypher.1, skV.1, k.2, signed.2 ) ]

// process: event Test( );
rule (modulo E) eventTest_0_21111111[color=#658040, issapicrule, role='v']:
   [ State_21111111( cypher.1, skV.1, k.2, signed.2 ) ]
  --[ Test( ) ]->
   [ State_211111111( cypher.1, skV.1, k.2, signed.2 ) ]

// process: if cypher.1=check_rep(signed.2, <'loc', pk(skV.1:skey)>)
rule (modulo E) ifcyphercheckrepsignedlocpkskVskey_0_211111111[color=#658040,
                                                               issapicrule, role='v']:
   [ State_211111111( cypher.1, skV.1, k.2, signed.2 ) ]
  --[ Pred_Eq( cypher.1, check_rep(signed.2, <'loc', pk(skV.1)>) ) ]->
   [ State_2111111111( cypher.1, skV.1, k.2, signed.2 ) ]

// process: if cypher.1=check_rep(signed.2, <'loc', pk(skV.1:skey)>)
rule (modulo E) ifcyphercheckrepsignedlocpkskVskey_1_211111111[color=#658040,
                                                               issapicrule, role='v']:
   [ State_211111111( cypher.1, skV.1, k.2, signed.2 ) ]
  --[ Pred_Not_Eq( cypher.1, check_rep(signed.2, <'loc', pk(skV.1)>) ) ]->
   [ State_2111111112( cypher.1, skV.1, k.2, signed.2 ) ]

// process: event Voutput( aenc(k.2, pk(skV.1:skey)), signed.2 );
rule (modulo E) eventVoutputaenckpkskVskeysigned_0_2111111111[color=#658040,
                                                              issapicrule, role='v']:
   [ State_2111111111( cypher.1, skV.1, k.2, signed.2 ) ]
  --[ Voutput( aenc(k.2, pk(skV.1)), signed.2 ) ]->
   [ State_21111111111( cypher.1, skV.1, k.2, signed.2 ) ]

// process: event SessionV( pk(skV.1:skey), k.2 );
rule (modulo E) eventSessionVpkskVskeyk_0_21111111111[color=#658040,
                                                      issapicrule, role='v']:
   [ State_21111111111( cypher.1, skV.1, k.2, signed.2 ) ]
  --[ SessionV( pk(skV.1), k.2 ) ]->
   [ State_211111111111( cypher.1, skV.1, k.2, signed.2 ) ]

// process: 0
rule (modulo E) p_0_211111111111[color=#658040, issapicrule,
                                 role='v']:
   [ State_211111111111( cypher.1, skV.1, k.2, signed.2 ) ] --> [ ]

// process: 0
rule (modulo E) p_0_2111111112[color=#658040, issapicrule,
                               role='v']:
   [ State_2111111112( cypher.1, skV.1, k.2, signed.2 ) ] --> [ ]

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

#tamarin_dylean AKE.deep as AKE.Replay
