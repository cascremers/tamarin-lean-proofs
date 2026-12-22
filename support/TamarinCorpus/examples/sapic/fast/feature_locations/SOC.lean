-- The theory of `examples/sapic/fast/feature-locations/SOC.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `SOC.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory SOC

begin

// Function signature and definition of the equational theory E

functions: adec/2, aenc/2, check_rep/2 [destructor], fst/1,
           get_rep/1 [destructor], pair/2, pk/1, prog/2,
           rep/2 [private], report/1, sdec/2, senc/2, snd/1
equations:
    adec(aenc(x.1, pk(x.2)), x.2) = x.1,
    check_rep(rep(x.1, x.2), x.2) = x.1,
    fst(<x.1, x.2>) = x.1,
    get_rep(rep(x.1, x.2)) = x.1,
    sdec(senc(x.1, x.2), x.2) = x.1,
    snd(<x.1, x.2>) = x.2

heuristic: p

predicate: Report( x, y )<=>¬(fst(y) = 'loc')

lemma secrecy [reuse]:
  all-traces
  "¬(∃ pka k #t1 #t2. (SessionV( pka, k ) @ #t1) ∧ (!KU( k ) @ #t2))"
/*
guarded formula characterizing all counter-examples:
"∃ pka k #t1 #t2. (SessionV( pka, k ) @ #t1) ∧ (!KU( k ) @ #t2)"
*/
by sorry

lemma Reach:
  exists-trace "∃ #t1 h. Voutput( h ) @ #t1"
/*
guarded formula characterizing all satisfying traces:
"∃ #t1 h. (Voutput( h ) @ #t1)"
*/
by sorry

lemma attested_computation:
  all-traces
  "∀ #t1 h.
    (Voutput( h ) @ #t1) ⇒ (∃ #t2. (Poutput( h ) @ #t2) ∧ (#t2 < #t1))"
/*
guarded formula characterizing all counter-examples:
"∃ #t1 h.
  (Voutput( h ) @ #t1) ∧ ∀ #t2. (Poutput( h ) @ #t2) ⇒ ¬(#t2 < #t1)"
*/
by sorry

restriction Restr_ReportRule_1:
  "∀ x #NOW. (Restr_ReportRule_1( x ) @ #NOW) ⇒ (¬(x = 'loc'))"
  // safety formula

// process: new init.1;
rule (modulo E) ReportRule[color=#ffffff,
                           issapicrule, role='Process']:
   [ In( <x, loc> ) ]
  --[ Restr_ReportRule_1( fst(loc) ) ]->
   [ Out( rep(x, loc) ) ]

// process: new init.1;
rule (modulo E) Init[color=#ffffff, issapicrule,
                     role='Process']:
   [ ] --[ Init( ) ]-> [ State_( ) ]

// process: new init.1;
rule (modulo E) newinit_0_[color=#ffffff,
                           issapicrule, role='Process']:
   [ State_( ), Fr( init.1 ) ] --> [ State_1( init.1 ) ]

// process: |
rule (modulo E) p_0_1[color=#ffffff, issapicrule,
                      role='Process']:
   [ State_1( init.1 ) ] --> [ State_11( init.1 ), State_12( init.1 ) ]

// process: !
rule (modulo E) p_0_11[color=#ffffff, issapicrule,
                       role='Process']:
   [ State_11( init.1 ) ] --> [ !Semistate_111( init.1 ) ]

// process: !
rule (modulo E) p_1_11[color=#ffffff, issapicrule,
                       role='Process']:
   [ !Semistate_111( init.1 ) ] --> [ State_111( init.1 ) ]

// process: R(init.1);
rule (modulo E) Rinit_0_111[color=#ffffff,
                            issapicrule, role='Process']:
   [ State_111( init.1 ) ] --> [ State_1111( init.1 ) ]

// process: in(pkV.1);
rule (modulo E) inpkV_0_1111[color=#408073,
                             issapicrule, role='R']:
   [ State_1111( init.1 ), In( pkV.1 ) ]
  -->
   [ State_11111( init.1, pkV.1 ) ]

// process: !
rule (modulo E) p_0_11111[color=#408073, issapicrule,
                          role='R']:
   [ State_11111( init.1, pkV.1 ) ]
  -->
   [ !Semistate_111111( init.1, pkV.1 ) ]

// process: !
rule (modulo E) p_1_11111[color=#408073, issapicrule,
                          role='R']:
   [ !Semistate_111111( init.1, pkV.1 ) ]
  -->
   [ State_111111( init.1, pkV.1 ) ]

// process: new shared_k.1;
rule (modulo E) newsharedk_0_111111[color=#408073, issapicrule, role='R']:
   [ State_111111( init.1, pkV.1 ), Fr( shared_k.1 ) ]
  -->
   [ State_1111111( init.1, pkV.1, shared_k.1 ) ]

// process: event SessionP( pkV.1, shared_k.1 );
rule (modulo E) eventSessionPpkVsharedk_0_1111111[color=#408073, issapicrule,
                                                  role='R']:
   [ State_1111111( init.1, pkV.1, shared_k.1 ) ]
  --[ SessionP( pkV.1, shared_k.1 ) ]->
   [ State_11111111( init.1, pkV.1, shared_k.1 ) ]

// process: event Poutput( <aenc(shared_k.1, pkV.1), rep(aenc(shared_k.1, pkV.1), <'loc', pkV.1>)> );
rule (modulo E) eventPoutputaencsharedkpkVrepaencsharedkpkVlocpkV_0_11111111[color=#408073,
                                                                             issapicrule, role='R']:
   [ State_11111111( init.1, pkV.1, shared_k.1 ) ]
  --[
  Poutput( <aenc(shared_k.1, pkV.1), 
            rep(aenc(shared_k.1, pkV.1), <'loc', pkV.1>)>
  )
  ]->
   [ State_111111111( init.1, pkV.1, shared_k.1 ) ]

// process: out(<aenc(shared_k.1, pkV.1), rep(aenc(shared_k.1, pkV.1), <'loc', pkV.1>)>);
rule (modulo E) outaencsharedkpkVrepaencsharedkpkVlocpkV_0_111111111[color=#408073,
                                                                     issapicrule, role='R']:
   [ State_111111111( init.1, pkV.1, shared_k.1 ) ]
  -->
   [
   State_1111111111( init.1, pkV.1, shared_k.1 ),
   Out( <aenc(shared_k.1, pkV.1), 
         rep(aenc(shared_k.1, pkV.1), <'loc', pkV.1>)>
   )
   ]

// process: new storeP.1;
rule (modulo E) newstoreP_0_1111111111[color=#408073, issapicrule, role='R']:
   [ State_1111111111( init.1, pkV.1, shared_k.1 ), Fr( storeP.1 ) ]
  -->
   [ State_11111111111( init.1, pkV.1, shared_k.1, storeP.1 ) ]

// process: insert storeP.1,init.1;
rule (modulo E) insertstorePinit_0_11111111111[color=#408073, issapicrule, role='R']:
   [ State_11111111111( init.1, pkV.1, shared_k.1, storeP.1 ) ]
  --[ Insert( storeP.1, init.1 ) ]->
   [ State_111111111111( init.1, pkV.1, shared_k.1, storeP.1 ) ]

// process: !
rule (modulo E) p_0_111111111111[color=#408073, issapicrule,
                                 role='R']:
   [ State_111111111111( init.1, pkV.1, shared_k.1, storeP.1 ) ]
  -->
   [ !Semistate_1111111111111( init.1, pkV.1, shared_k.1, storeP.1 ) ]

// process: !
rule (modulo E) p_1_111111111111[color=#408073, issapicrule,
                                 role='R']:
   [ !Semistate_1111111111111( init.1, pkV.1, shared_k.1, storeP.1 ) ]
  -->
   [ State_1111111111111( init.1, pkV.1, shared_k.1, storeP.1 ) ]

// process: lock storeP.1;
rule (modulo E) lockstoreP_0_1111111111111[color=#408073, issapicrule, role='R']:
   [ State_1111111111111( init.1, pkV.1, shared_k.1, storeP.1 ), Fr( lock )
   ]
  --[ Lock_0( '0', lock, storeP.1 ), Lock( '0', lock, storeP.1 ) ]->
   [ State_11111111111111( lock, init.1, pkV.1, shared_k.1, storeP.1 ) ]

// process: lookup storeP.1 as old_i.1
rule (modulo E) lookupstorePasoldi_0_11111111111111[color=#408073, no_derivcheck,
                                                    issapicrule, role='R']:
   [ State_11111111111111( lock, init.1, pkV.1, shared_k.1, storeP.1 ) ]
  --[ IsIn( storeP.1, old_i.1 ) ]->
   [
   State_111111111111111( lock, init.1, old_i.1, pkV.1, shared_k.1, storeP.1
   )
   ]

// process: lookup storeP.1 as old_i.1
rule (modulo E) lookupstorePasoldi_1_11111111111111[color=#408073, no_derivcheck,
                                                    issapicrule, role='R']:
   [ State_11111111111111( lock, init.1, pkV.1, shared_k.1, storeP.1 ) ]
  --[ IsNotSet( storeP.1 ) ]->
   [ State_111111111111112( lock, init.1, pkV.1, shared_k.1, storeP.1 ) ]

// process: in(cypher.1);
rule (modulo E) incypher_0_111111111111111[color=#408073, issapicrule, role='R']:
   [
   State_111111111111111( lock, init.1, old_i.1, pkV.1, shared_k.1, storeP.1
   ),
   In( cypher.1 )
   ]
  -->
   [
   State_1111111111111111( lock, cypher.1, init.1, old_i.1, pkV.1,
                           shared_k.1, storeP.1
   )
   ]

// process: let <ip.1, 'input'>=sdec(cypher.1, shared_k.1)
rule (modulo E) letipinputsdeccyphersharedk_0_1111111111111111[color=#408073,
                                                               issapicrule, role='R']:
   [
   State_1111111111111111( lock, cypher.1, init.1, old_i.1, pkV.1,
                           shared_k.1, storeP.1
   )
   ]
  -->
   [
   Let_11111111111111111( sdec(cypher.1, shared_k.1), lock, cypher.1,
                          init.1, old_i.1, pkV.1, shared_k.1, storeP.1
   )
   ]

// process: let <ip.1, 'input'>=sdec(cypher.1, shared_k.1)
rule (modulo E) letipinputsdeccyphersharedk_1_1111111111111111[color=#408073,
                                                               issapicrule, role='R']:
   [
   Let_11111111111111111( <ip.1, 'input'>, lock, cypher.1, init.1, old_i.1,
                          pkV.1, shared_k.1, storeP.1
   )
   ]
  -->
   [
   State_11111111111111111( lock, cypher.1, init.1, ip.1, old_i.1, pkV.1,
                            shared_k.1, storeP.1
   )
   ]

// process: event Poutput( senc(<prog(ip.1, old_i.1), 'output'>, shared_k.1) );
rule (modulo E) eventPoutputsencprogipoldioutputsharedk_0_11111111111111111[color=#408073,
                                                                            issapicrule, role='R']:
   [
   State_11111111111111111( lock, cypher.1, init.1, ip.1, old_i.1, pkV.1,
                            shared_k.1, storeP.1
   )
   ]
  --[ Poutput( senc(<prog(ip.1, old_i.1), 'output'>, shared_k.1) ) ]->
   [
   State_111111111111111111( lock, cypher.1, init.1, ip.1, old_i.1, pkV.1,
                             shared_k.1, storeP.1
   )
   ]

// process: out(senc(<prog(ip.1, old_i.1), 'output'>, shared_k.1));
rule (modulo E) outsencprogipoldioutputsharedk_0_111111111111111111[color=#408073,
                                                                    issapicrule, role='R']:
   [
   State_111111111111111111( lock, cypher.1, init.1, ip.1, old_i.1, pkV.1,
                             shared_k.1, storeP.1
   )
   ]
  -->
   [
   State_1111111111111111111( lock, cypher.1, init.1, ip.1, old_i.1, pkV.1,
                              shared_k.1, storeP.1
   ),
   Out( senc(<prog(ip.1, old_i.1), 'output'>, shared_k.1) )
   ]

// process: insert storeP.1,<ip.1, old_i.1>;
rule (modulo E) insertstorePipoldi_0_1111111111111111111[color=#408073,
                                                         issapicrule, role='R']:
   [
   State_1111111111111111111( lock, cypher.1, init.1, ip.1, old_i.1, pkV.1,
                              shared_k.1, storeP.1
   )
   ]
  --[ Insert( storeP.1, <ip.1, old_i.1> ) ]->
   [
   State_11111111111111111111( lock, cypher.1, init.1, ip.1, old_i.1, pkV.1,
                               shared_k.1, storeP.1
   )
   ]

// process: unlock storeP.1;
rule (modulo E) unlockstoreP_0_11111111111111111111[color=#408073, issapicrule, role='R']:
   [
   State_11111111111111111111( lock, cypher.1, init.1, ip.1, old_i.1, pkV.1,
                               shared_k.1, storeP.1
   )
   ]
  --[ Unlock_0( '0', lock, storeP.1 ), Unlock( '0', lock, storeP.1 ) ]->
   [
   State_111111111111111111111( lock, cypher.1, init.1, ip.1, old_i.1,
                                pkV.1, shared_k.1, storeP.1
   )
   ]

// process: 0
rule (modulo E) p_0_111111111111111111111[color=#408073,
                                          issapicrule, role='R']:
   [
   State_111111111111111111111( lock, cypher.1, init.1, ip.1, old_i.1,
                                pkV.1, shared_k.1, storeP.1
   )
   ]
  -->
   [ ]

// process: 0
rule (modulo E) p_0_111111111111112[color=#408073,
                                    issapicrule, role='R']:
   [ State_111111111111112( lock, init.1, pkV.1, shared_k.1, storeP.1 ) ]
  -->
   [ ]

// process: !
rule (modulo E) p_0_12[color=#ffffff, issapicrule,
                       role='Process']:
   [ State_12( init.1 ) ] --> [ !Semistate_121( init.1 ) ]

// process: !
rule (modulo E) p_1_12[color=#ffffff, issapicrule,
                       role='Process']:
   [ !Semistate_121( init.1 ) ] --> [ State_121( init.1 ) ]

// process: V(init.1);
rule (modulo E) Vinit_0_121[color=#ffffff,
                            issapicrule, role='Process']:
   [ State_121( init.1 ) ] --> [ State_1211( init.1 ) ]

// process: new skV.1;
rule (modulo E) newskV_0_1211[color=#804840,
                              issapicrule, role='V']:
   [ State_1211( init.1 ), Fr( skV.1 ) ]
  -->
   [ State_12111( init.1, skV.1 ) ]

// process: event HonestP( pk(skV.1) );
rule (modulo E) eventHonestPpkskV_0_12111[color=#804840, issapicrule, role='V']:
   [ State_12111( init.1, skV.1 ) ]
  --[ HonestP( pk(skV.1) ) ]->
   [ State_121111( init.1, skV.1 ) ]

// process: out(pk(skV.1));
rule (modulo E) outpkskV_0_121111[color=#804840, issapicrule, role='V']:
   [ State_121111( init.1, skV.1 ) ]
  -->
   [ State_1211111( init.1, skV.1 ), Out( pk(skV.1) ) ]

// process: in(<cypher.2, signed.2>);
rule (modulo E) incyphersigned_0_1211111[color=#804840, issapicrule, role='V']:
   [ State_1211111( init.1, skV.1 ), In( <cypher.2, signed.2> ) ]
  -->
   [ State_12111111( init.1, skV.1, cypher.2, signed.2 ) ]

// process: if aenc(adec(cypher.2, skV.1), pk(skV.1))=check_rep(signed.2, <'loc', pk(skV.1)>)
rule (modulo E) ifaencadeccypherskVpkskVcheckrepsignedlocpkskV_0_12111111[color=#804840,
                                                                          issapicrule, role='V']:
   [ State_12111111( init.1, skV.1, cypher.2, signed.2 ) ]
  --[
  Pred_Eq( aenc(adec(cypher.2, skV.1), pk(skV.1)),
           check_rep(signed.2, <'loc', pk(skV.1)>)
  )
  ]->
   [ State_121111111( init.1, skV.1, cypher.2, signed.2 ) ]

// process: if aenc(adec(cypher.2, skV.1), pk(skV.1))=check_rep(signed.2, <'loc', pk(skV.1)>)
rule (modulo E) ifaencadeccypherskVpkskVcheckrepsignedlocpkskV_1_12111111[color=#804840,
                                                                          issapicrule, role='V']:
   [ State_12111111( init.1, skV.1, cypher.2, signed.2 ) ]
  --[
  Pred_Not_Eq( aenc(adec(cypher.2, skV.1), pk(skV.1)),
               check_rep(signed.2, <'loc', pk(skV.1)>)
  )
  ]->
   [ State_121111112( init.1, skV.1, cypher.2, signed.2 ) ]

// process: event Voutput( <aenc(adec(cypher.2, skV.1), pk(skV.1)), signed.2> );
rule (modulo E) eventVoutputaencadeccypherskVpkskVsigned_0_121111111[color=#804840,
                                                                     issapicrule, role='V']:
   [ State_121111111( init.1, skV.1, cypher.2, signed.2 ) ]
  --[ Voutput( <aenc(adec(cypher.2, skV.1), pk(skV.1)), signed.2> ) ]->
   [ State_1211111111( init.1, skV.1, cypher.2, signed.2 ) ]

// process: event SessionV( pk(skV.1), adec(cypher.2, skV.1) );
rule (modulo E) eventSessionVpkskVadeccypherskV_0_1211111111[color=#804840,
                                                             issapicrule, role='V']:
   [ State_1211111111( init.1, skV.1, cypher.2, signed.2 ) ]
  --[ SessionV( pk(skV.1), adec(cypher.2, skV.1) ) ]->
   [ State_12111111111( init.1, skV.1, cypher.2, signed.2 ) ]

// process: new storeV.1;
rule (modulo E) newstoreV_0_12111111111[color=#804840, issapicrule, role='V']:
   [ State_12111111111( init.1, skV.1, cypher.2, signed.2 ), Fr( storeV.1 )
   ]
  -->
   [ State_121111111111( init.1, skV.1, storeV.1, cypher.2, signed.2 ) ]

// process: insert storeV.1,init.1;
rule (modulo E) insertstoreVinit_0_121111111111[color=#804840, issapicrule, role='V']:
   [ State_121111111111( init.1, skV.1, storeV.1, cypher.2, signed.2 ) ]
  --[ Insert( storeV.1, init.1 ) ]->
   [ State_1211111111111( init.1, skV.1, storeV.1, cypher.2, signed.2 ) ]

// process: !
rule (modulo E) p_0_1211111111111[color=#804840,
                                  issapicrule, role='V']:
   [ State_1211111111111( init.1, skV.1, storeV.1, cypher.2, signed.2 ) ]
  -->
   [
   !Semistate_12111111111111( init.1, skV.1, storeV.1, cypher.2, signed.2 )
   ]

// process: !
rule (modulo E) p_1_1211111111111[color=#804840,
                                  issapicrule, role='V']:
   [
   !Semistate_12111111111111( init.1, skV.1, storeV.1, cypher.2, signed.2 )
   ]
  -->
   [ State_12111111111111( init.1, skV.1, storeV.1, cypher.2, signed.2 ) ]

// process: lock storeV.1;
rule (modulo E) lockstoreV_0_12111111111111[color=#804840, issapicrule, role='V']:
   [
   State_12111111111111( init.1, skV.1, storeV.1, cypher.2, signed.2 ),
   Fr( lock.1 )
   ]
  --[ Lock_1( '1', lock.1, storeV.1 ), Lock( '1', lock.1, storeV.1 ) ]->
   [
   State_121111111111111( init.1, lock.1, skV.1, storeV.1, cypher.2,
                          signed.2
   )
   ]

// process: lookup storeV.1 as old_i.2
rule (modulo E) lookupstoreVasoldi_0_121111111111111[color=#804840, no_derivcheck,
                                                     issapicrule, role='V']:
   [
   State_121111111111111( init.1, lock.1, skV.1, storeV.1, cypher.2,
                          signed.2
   )
   ]
  --[ IsIn( storeV.1, old_i.2 ) ]->
   [
   State_1211111111111111( init.1, lock.1, skV.1, storeV.1, cypher.2,
                           old_i.2, signed.2
   )
   ]

// process: lookup storeV.1 as old_i.2
rule (modulo E) lookupstoreVasoldi_1_121111111111111[color=#804840, no_derivcheck,
                                                     issapicrule, role='V']:
   [
   State_121111111111111( init.1, lock.1, skV.1, storeV.1, cypher.2,
                          signed.2
   )
   ]
  --[ IsNotSet( storeV.1 ) ]->
   [
   State_1211111111111112( init.1, lock.1, skV.1, storeV.1, cypher.2,
                           signed.2
   )
   ]

// process: new ip.2;
rule (modulo E) newip_0_1211111111111111[color=#804840, issapicrule, role='V']:
   [
   State_1211111111111111( init.1, lock.1, skV.1, storeV.1, cypher.2,
                           old_i.2, signed.2
   ),
   Fr( ip.2 )
   ]
  -->
   [
   State_12111111111111111( init.1, lock.1, skV.1, storeV.1, cypher.2, ip.2,
                            old_i.2, signed.2
   )
   ]

// process: event Input( senc(ip.2, adec(cypher.2, skV.1)) );
rule (modulo E) eventInputsencipadeccypherskV_0_12111111111111111[color=#804840,
                                                                  issapicrule, role='V']:
   [
   State_12111111111111111( init.1, lock.1, skV.1, storeV.1, cypher.2, ip.2,
                            old_i.2, signed.2
   )
   ]
  --[ Input( senc(ip.2, adec(cypher.2, skV.1)) ) ]->
   [
   State_121111111111111111( init.1, lock.1, skV.1, storeV.1, cypher.2,
                             ip.2, old_i.2, signed.2
   )
   ]

// process: out(senc(<ip.2, 'input'>, adec(cypher.2, skV.1)));
rule (modulo E) outsencipinputadeccypherskV_0_121111111111111111[color=#804840,
                                                                 issapicrule, role='V']:
   [
   State_121111111111111111( init.1, lock.1, skV.1, storeV.1, cypher.2,
                             ip.2, old_i.2, signed.2
   )
   ]
  -->
   [
   State_1211111111111111111( init.1, lock.1, skV.1, storeV.1, cypher.2,
                              ip.2, old_i.2, signed.2
   ),
   Out( senc(<ip.2, 'input'>, adec(cypher.2, skV.1)) )
   ]

// process: in(cypher2.1);
rule (modulo E) incypher_0_1211111111111111111[color=#804840, issapicrule, role='V']:
   [
   State_1211111111111111111( init.1, lock.1, skV.1, storeV.1, cypher.2,
                              ip.2, old_i.2, signed.2
   ),
   In( cypher2.1 )
   ]
  -->
   [
   State_12111111111111111111( cypher2.1, init.1, lock.1, skV.1, storeV.1,
                               cypher.2, ip.2, old_i.2, signed.2
   )
   ]

// process: let <pr.1, 'output'>=sdec(cypher2.1, adec(cypher.2, skV.1))
rule (modulo E) letproutputsdeccypheradeccypherskV_0_12111111111111111111[color=#804840,
                                                                          issapicrule, role='V']:
   [
   State_12111111111111111111( cypher2.1, init.1, lock.1, skV.1, storeV.1,
                               cypher.2, ip.2, old_i.2, signed.2
   )
   ]
  -->
   [
   Let_121111111111111111111( sdec(cypher2.1, adec(cypher.2, skV.1)),
                              cypher2.1, init.1, lock.1, skV.1, storeV.1, cypher.2, ip.2, old_i.2,
                              signed.2
   )
   ]

// process: let <pr.1, 'output'>=sdec(cypher2.1, adec(cypher.2, skV.1))
rule (modulo E) letproutputsdeccypheradeccypherskV_1_12111111111111111111[color=#804840,
                                                                          issapicrule, role='V']:
   [
   Let_121111111111111111111( <pr.1, 'output'>, cypher2.1, init.1, lock.1,
                              skV.1, storeV.1, cypher.2, ip.2, old_i.2, signed.2
   )
   ]
  -->
   [
   State_121111111111111111111( cypher2.1, init.1, lock.1, pr.1, skV.1,
                                storeV.1, cypher.2, ip.2, old_i.2, signed.2
   )
   ]

// process: if pr.1=prog(ip.2, old_i.2)
rule (modulo E) ifprprogipoldi_0_121111111111111111111[color=#804840, issapicrule,
                                                       role='V']:
   [
   State_121111111111111111111( cypher2.1, init.1, lock.1, pr.1, skV.1,
                                storeV.1, cypher.2, ip.2, old_i.2, signed.2
   )
   ]
  --[ Pred_Eq( pr.1, prog(ip.2, old_i.2) ) ]->
   [
   State_1211111111111111111111( cypher2.1, init.1, lock.1, pr.1, skV.1,
                                 storeV.1, cypher.2, ip.2, old_i.2, signed.2
   )
   ]

// process: if pr.1=prog(ip.2, old_i.2)
rule (modulo E) ifprprogipoldi_1_121111111111111111111[color=#804840, issapicrule,
                                                       role='V']:
   [
   State_121111111111111111111( cypher2.1, init.1, lock.1, pr.1, skV.1,
                                storeV.1, cypher.2, ip.2, old_i.2, signed.2
   )
   ]
  --[ Pred_Not_Eq( pr.1, prog(ip.2, old_i.2) ) ]->
   [
   State_1211111111111111111112( cypher2.1, init.1, lock.1, pr.1, skV.1,
                                 storeV.1, cypher.2, ip.2, old_i.2, signed.2
   )
   ]

// process: event Voutput( senc(<prog(ip.2, old_i.2), 'output'>, adec(cypher.2, skV.1)) );
rule (modulo E) eventVoutputsencprogipoldioutputadeccypherskV_0_1211111111111111111111[color=#804840,
                                                                                       issapicrule, role='V']:
   [
   State_1211111111111111111111( cypher2.1, init.1, lock.1, pr.1, skV.1,
                                 storeV.1, cypher.2, ip.2, old_i.2, signed.2
   )
   ]
  --[
  Voutput( senc(<prog(ip.2, old_i.2), 'output'>, adec(cypher.2, skV.1)) )
  ]->
   [
   State_12111111111111111111111( cypher2.1, init.1, lock.1, pr.1, skV.1,
                                  storeV.1, cypher.2, ip.2, old_i.2, signed.2
   )
   ]

// process: insert storeV.1,<ip.2, old_i.2>;
rule (modulo E) insertstoreVipoldi_0_12111111111111111111111[color=#804840,
                                                             issapicrule, role='V']:
   [
   State_12111111111111111111111( cypher2.1, init.1, lock.1, pr.1, skV.1,
                                  storeV.1, cypher.2, ip.2, old_i.2, signed.2
   )
   ]
  --[ Insert( storeV.1, <ip.2, old_i.2> ) ]->
   [
   State_121111111111111111111111( cypher2.1, init.1, lock.1, pr.1, skV.1,
                                   storeV.1, cypher.2, ip.2, old_i.2, signed.2
   )
   ]

// process: unlock storeV.1;
rule (modulo E) unlockstoreV_0_121111111111111111111111[color=#804840, issapicrule, role='V']:
   [
   State_121111111111111111111111( cypher2.1, init.1, lock.1, pr.1, skV.1,
                                   storeV.1, cypher.2, ip.2, old_i.2, signed.2
   )
   ]
  --[ Unlock_1( '1', lock.1, storeV.1 ), Unlock( '1', lock.1, storeV.1 )
  ]->
   [
   State_1211111111111111111111111( cypher2.1, init.1, lock.1, pr.1, skV.1,
                                    storeV.1, cypher.2, ip.2, old_i.2, signed.2
   )
   ]

// process: 0
rule (modulo E) p_0_1211111111111111111111111[color=#804840,
                                              issapicrule, role='V']:
   [
   State_1211111111111111111111111( cypher2.1, init.1, lock.1, pr.1, skV.1,
                                    storeV.1, cypher.2, ip.2, old_i.2, signed.2
   )
   ]
  -->
   [ ]

// process: 0
rule (modulo E) p_0_1211111111111111111112[color=#804840,
                                           issapicrule, role='V']:
   [
   State_1211111111111111111112( cypher2.1, init.1, lock.1, pr.1, skV.1,
                                 storeV.1, cypher.2, ip.2, old_i.2, signed.2
   )
   ]
  -->
   [ ]

// process: 0
rule (modulo E) p_0_1211111111111112[color=#804840,
                                     issapicrule, role='V']:
   [
   State_1211111111111112( init.1, lock.1, skV.1, storeV.1, cypher.2,
                           signed.2
   )
   ]
  -->
   [ ]

// process: 0
rule (modulo E) p_0_121111112[color=#804840, issapicrule,
                              role='V']:
   [ State_121111112( init.1, skV.1, cypher.2, signed.2 ) ] --> [ ]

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

/* All wellformedness checks were successful. */


end
#end_spthy

#tamarin_dylean SOC.deep as SOC.Replay
