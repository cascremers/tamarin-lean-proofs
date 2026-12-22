/- The spthy file from `OTP+FULL.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import Tamarin.DSL

open Tamarin.DSL
set_option tamarin.corpusLemmas true
set_option tamarin.flags "FULL"
set_option tamarin.namespaceSuffix "_ExistingSapicModels_FULL"

theory OTP

begin

// Function signature and definition of the equational theory E

builtins: dest-pairing
functions: adec/2 [destructor], aenc/2, cde/1, chall/1, chall2/1,
           check_rep/2 [destructor], dcde/1, dchall/1, dchall2/1, dscode/1,
           dshared/1, dsko/1, get_rep/1 [destructor], h/1,
           hash/2, list/2, pair/2, pk/1, prog/2, rep/2 [private],
           report/1, scode/1, sdec/2 [destructor], senc/2, shared/1, sko/1
equations:
    adec(aenc(x.1, pk(x.2)), x.2) = x.1,
    check_rep(rep(x.1, x.2), x.2) = x.1,
    dcde(cde(m)) = m,
    dscode(scode(m)) = m,
    dshared(shared(m)) = m,
    dsko(sko(m)) = m,
    fst(<x.1, x.2>) = x.1,
    get_rep(rep(x.1, x.2)) = x.1,
    sdec(senc(x.1, x.2), x.2) = x.1,
    snd(<x.1, x.2>) = x.2

heuristic: S

predicate: Report( x, y )<=>¬(y = 'loc')

lemma reachV:
  exists-trace "∃ pka k #t1. SessionV( pka, k ) @ #t1"
/*
guarded formula characterizing all satisfying traces:
"∃ pka k #t1. (SessionV( pka, k ) @ #t1)"
*/
by sorry

lemma secrecy_key [reuse]:
  all-traces "¬(∃ k #t1 #t2. (Key( k ) @ #t1) ∧ (!KU( k ) @ #t2))"
/*
guarded formula characterizing all counter-examples:
"∃ k #t1 #t2. (Key( k ) @ #t1) ∧ (!KU( k ) @ #t2)"
*/
by sorry

lemma key_ex [reuse]:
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

lemma secrecy_ex [reuse]:
  all-traces
  "¬(∃ pka k #t1 #t2. (SessionV( pka, k ) @ #t1) ∧ (!KU( k ) @ #t2))"
/*
guarded formula characterizing all counter-examples:
"∃ pka k #t1 #t2. (SessionV( pka, k ) @ #t1) ∧ (!KU( k ) @ #t2)"
*/
by sorry

lemma unic [reuse]:
  all-traces
  "∀ #t1 #t2 pw fr.
    ((AskU( pw, fr ) @ #t1) ∧ (AskU( pw, fr ) @ #t2)) ⇒ (#t1 = #t2)"
/*
guarded formula characterizing all counter-examples:
"∃ #t1 #t2 pw fr.
  (AskU( pw, fr ) @ #t1) ∧ (AskU( pw, fr ) @ #t2) ∧ ¬(#t1 = #t2)"
*/
by sorry

lemma secrecy_chall [reuse]:
  all-traces
  "¬(∃ pw chal fr k #t1 #t2.
      (Ask( pw, chal, fr, k ) @ #t1) ∧ (!KU( chal ) @ #t2))"
/*
guarded formula characterizing all counter-examples:
"∃ pw chal fr k #t1 #t2.
  (Ask( pw, chal, fr, k ) @ #t1) ∧ (!KU( chal ) @ #t2)"
*/
by sorry

lemma valid [reuse]:
  all-traces
  "∀ #t1 pw ch.
    (Accept( pw, ch ) @ #t1) ⇒
    (∃ #t2 #t3 fr k.
      ((Ask( pw, ch, fr, k ) @ #t2) ∧ (AskU( pw, fr ) @ #t3)) ∧ (#t2 < #t1))"
/*
guarded formula characterizing all counter-examples:
"∃ #t1 pw ch.
  (Accept( pw, ch ) @ #t1)
 ∧
  ∀ #t2 #t3 fr k.
   (Ask( pw, ch, fr, k ) @ #t2) ∧ (AskU( pw, fr ) @ #t3) ⇒ ¬(#t2 < #t1)"
*/
by sorry

lemma unic_2 [reuse]:
  all-traces
  "∀ #t1 #t2 pw ch fr k.
    ((Ask( pw, ch, fr, k ) @ #t1) ∧ (Ask( pw, ch, fr, k ) @ #t2)) ⇒
    (#t1 = #t2)"
/*
guarded formula characterizing all counter-examples:
"∃ #t1 #t2 pw ch fr k.
  (Ask( pw, ch, fr, k ) @ #t1) ∧ (Ask( pw, ch, fr, k ) @ #t2)
 ∧
  ¬(#t1 = #t2)"
*/
by sorry

lemma valid_final:
  all-traces
  "∀ #t1 pw ch.
    (Accept( pw, ch ) @ #t1) ⇒
    (∃ #t2 #t3 fr k.
      (((((Ask( pw, ch, fr, k ) @ #t2) ∧ (AskU( pw, fr ) @ #t3)) ∧
         (#t2 < #t1)) ∧
        (#t3 < #t2)) ∧
       (¬(∃ #t5. (Ask( pw, ch, fr, k ) @ #t5) ∧ (¬(#t2 = #t5))))) ∧
      (¬(∃ #t6. (AskU( pw, fr ) @ #t6) ∧ (¬(#t3 = #t6)))))"
/*
guarded formula characterizing all counter-examples:
"∃ #t1 pw ch.
  (Accept( pw, ch ) @ #t1)
 ∧
  ∀ #t2 #t3 fr k.
   (Ask( pw, ch, fr, k ) @ #t2) ∧ (AskU( pw, fr ) @ #t3)
  ⇒
   ((¬(#t2 < #t1)) ∨
    (¬(#t3 < #t2)) ∨
    (∃ #t5. (Ask( pw, ch, fr, k ) @ #t5) ∧ ¬(#t2 = #t5)) ∨
    (∃ #t6. (AskU( pw, fr ) @ #t6) ∧ ¬(#t3 = #t6)))"
*/
by sorry

restriction Restr_ReportRule_1:
  "∀ x #NOW. (Restr_ReportRule_1( x ) @ #NOW) ⇒ (¬(x = 'loc'))"
  // safety formula

// process: new skV.1;
rule (modulo E) ReportRule[color=#ffffff,
                           issapicrule, role='Process']:
   [ In( <x, loc> ) ]
  --[ Restr_ReportRule_1( loc ) ]->
   [ Out( rep(x, loc) ) ]

// process: new skV.1;
rule (modulo E) Init[color=#ffffff, issapicrule,
                     role='Process']:
   [ ] --[ Init( ) ]-> [ State_( ) ]

// process: new skV.1;
rule (modulo E) newskV_0_[color=#ffffff,
                          issapicrule, role='Process']:
   [ State_( ), Fr( skV.1 ) ] --> [ State_1( skV.1 ) ]

// process: new pc.1:channel;
rule (modulo E) newpcchannel_0_1[color=#ffffff, issapicrule, role='Process']:
   [ State_1( skV.1 ), Fr( pc.1 ) ] --> [ State_11( pc.1, skV.1 ) ]

// process: new cu.1:channel;
rule (modulo E) newcuchannel_0_11[color=#ffffff, issapicrule, role='Process']:
   [ State_11( pc.1, skV.1 ), Fr( cu.1 ) ]
  -->
   [ State_111( cu.1, pc.1, skV.1 ) ]

// process: new pw.1;
rule (modulo E) newpw_0_111[color=#ffffff,
                            issapicrule, role='Process']:
   [ State_111( cu.1, pc.1, skV.1 ), Fr( pw.1 ) ]
  -->
   [ State_1111( cu.1, pc.1, pw.1, skV.1 ) ]

// process: event Chan( cu.1:channel );
rule (modulo E) eventChancuchannel_0_1111[color=#ffffff, issapicrule, role='Process']:
   [ State_1111( cu.1, pc.1, pw.1, skV.1 ) ]
  --[ Chan( cu.1 ) ]->
   [ State_11111( cu.1, pc.1, pw.1, skV.1 ) ]

// process: event Chan( pc.1:channel );
rule (modulo E) eventChanpcchannel_0_11111[color=#ffffff, issapicrule,
                                           role='Process']:
   [ State_11111( cu.1, pc.1, pw.1, skV.1 ) ]
  --[ Chan( pc.1 ) ]->
   [ State_111111( cu.1, pc.1, pw.1, skV.1 ) ]

// process: out(pw.1);
rule (modulo E) outpw_0_111111[color=#ffffff,
                               issapicrule, role='Process']:
   [ State_111111( cu.1, pc.1, pw.1, skV.1 ) ]
  -->
   [ State_1111111( cu.1, pc.1, pw.1, skV.1 ), Out( pw.1 ) ]

// process: event Key( skV.1 );
rule (modulo E) eventKeyskV_0_1111111[color=#ffffff, issapicrule, role='Process']:
   [ State_1111111( cu.1, pc.1, pw.1, skV.1 ) ]
  --[ Key( skV.1 ) ]->
   [ State_11111111( cu.1, pc.1, pw.1, skV.1 ) ]

// process: out(pk(skV.1));
rule (modulo E) outpkskV_0_11111111[color=#ffffff, issapicrule, role='Process']:
   [ State_11111111( cu.1, pc.1, pw.1, skV.1 ) ]
  -->
   [ State_111111111( cu.1, pc.1, pw.1, skV.1 ), Out( pk(skV.1) ) ]

// process: !
rule (modulo E) p_0_111111111[color=#ffffff, issapicrule,
                              role='Process']:
   [ State_111111111( cu.1, pc.1, pw.1, skV.1 ) ]
  -->
   [ !Semistate_1111111111( cu.1, pc.1, pw.1, skV.1 ) ]

// process: !
rule (modulo E) p_1_111111111[color=#ffffff, issapicrule,
                              role='Process']:
   [ !Semistate_1111111111( cu.1, pc.1, pw.1, skV.1 ) ]
  -->
   [ State_1111111111( cu.1, pc.1, pw.1, skV.1 ) ]

// process: |
rule (modulo E) p_0_1111111111[color=#ffffff, issapicrule,
                               role='Process']:
   [ State_1111111111( cu.1, pc.1, pw.1, skV.1 ) ]
  -->
   [
   State_11111111111( cu.1, pc.1, pw.1, skV.1 ),
   State_11111111112( cu.1, pc.1, pw.1, skV.1 )
   ]

// process: server();
rule (modulo E) server_0_11111111111[color=#ffffff,
                                     issapicrule, role='Process']:
   [ State_11111111111( cu.1, pc.1, pw.1, skV.1 ) ]
  -->
   [ State_111111111111( cu.1, pc.1, pw.1, skV.1 ) ]

// process: in(share.1);
rule (modulo E) inshare_0_111111111111[color=#658040, issapicrule, role='server']:
   [ State_111111111111( cu.1, pc.1, pw.1, skV.1 ), In( share.1 ) ]
  -->
   [ State_1111111111111( cu.1, pc.1, pw.1, share.1, skV.1 ) ]

// process: let <cypher.1, signed.1>=dshared(share.1)
rule (modulo E) letcyphersigneddsharedshare_0_1111111111111[color=#658040,
                                                            issapicrule, role='server']:
   [ State_1111111111111( cu.1, pc.1, pw.1, share.1, skV.1 ) ]
  -->
   [
   Let_11111111111111( dshared(share.1), cu.1, pc.1, pw.1, share.1, skV.1 )
   ]

// process: let <cypher.1, signed.1>=dshared(share.1)
rule (modulo E) letcyphersigneddsharedshare_1_1111111111111[color=#658040,
                                                            issapicrule, role='server']:
   [
   Let_11111111111111( <cypher.1, signed.1>, cu.1, pc.1, pw.1, share.1,
                       skV.1
   )
   ]
  -->
   [
   State_11111111111111( cu.1, cypher.1, pc.1, pw.1, share.1, signed.1,
                         skV.1
   )
   ]

// process: let shared_k.1=adec(cypher.1, skV.1)
rule (modulo E) letsharedkadeccypherskV_0_11111111111111[color=#658040,
                                                         issapicrule, role='server']:
   [
   State_11111111111111( cu.1, cypher.1, pc.1, pw.1, share.1, signed.1,
                         skV.1
   )
   ]
  -->
   [
   Let_111111111111111( <cypher.1, skV.1>, cu.1, cypher.1, pc.1, pw.1,
                        share.1, signed.1, skV.1
   )
   ]

// process: let shared_k.1=adec(cypher.1, skV.1)
rule (modulo E) letsharedkadeccypherskV_1_11111111111111[color=#658040,
                                                         no_derivcheck, issapicrule, role='server']:
   [
   Let_111111111111111( <aenc(x.4, pk(x.5)), x.5>, cu.1, cypher.1, pc.1,
                        pw.1, share.1, signed.1, skV.1
   )
   ]
  -->
   [
   Let_1111111111111101( x.4, cu.1, cypher.1, pc.1, pw.1, share.1, signed.1,
                         skV.1
   )
   ]

// process: let shared_k.1=adec(cypher.1, skV.1)
rule (modulo E) letsharedkadeccypherskV_2_11111111111111[color=#658040,
                                                         issapicrule, role='server']:
   [
   Let_1111111111111101( shared_k.1, cu.1, cypher.1, pc.1, pw.1, share.1,
                         signed.1, skV.1
   )
   ]
  -->
   [
   State_111111111111111( cu.1, cypher.1, pc.1, pw.1, share.1, shared_k.1,
                          signed.1, skV.1
   )
   ]

// process: if aenc(shared_k.1, pk(skV.1))=check_rep(signed.1, 'loc')
rule (modulo E) ifaencsharedkpkskVcheckrepsignedloc_0_111111111111111[color=#658040,
                                                                      issapicrule, role='server']:
   [
   State_111111111111111( cu.1, cypher.1, pc.1, pw.1, share.1, shared_k.1,
                          signed.1, skV.1
   )
   ]
  --[ Pred_Eq( aenc(shared_k.1, pk(skV.1)), check_rep(signed.1, 'loc') )
  ]->
   [
   State_1111111111111111( cu.1, cypher.1, pc.1, pw.1, share.1, shared_k.1,
                           signed.1, skV.1
   )
   ]

// process: if aenc(shared_k.1, pk(skV.1))=check_rep(signed.1, 'loc')
rule (modulo E) ifaencsharedkpkskVcheckrepsignedloc_1_111111111111111[color=#658040,
                                                                      issapicrule, role='server']:
   [
   State_111111111111111( cu.1, cypher.1, pc.1, pw.1, share.1, shared_k.1,
                          signed.1, skV.1
   )
   ]
  --[
  Pred_Not_Eq( aenc(shared_k.1, pk(skV.1)), check_rep(signed.1, 'loc') )
  ]->
   [
   State_1111111111111112( cu.1, cypher.1, pc.1, pw.1, share.1, shared_k.1,
                           signed.1, skV.1
   )
   ]

// process: event SessionV( pk(skV.1), shared_k.1 );
rule (modulo E) eventSessionVpkskVsharedk_0_1111111111111111[color=#658040,
                                                             issapicrule, role='server']:
   [
   State_1111111111111111( cu.1, cypher.1, pc.1, pw.1, share.1, shared_k.1,
                           signed.1, skV.1
   )
   ]
  --[ SessionV( pk(skV.1), shared_k.1 ) ]->
   [
   State_11111111111111111( cu.1, cypher.1, pc.1, pw.1, share.1, shared_k.1,
                            signed.1, skV.1
   )
   ]

// process: new code.1;
rule (modulo E) newcode_0_11111111111111111[color=#658040, issapicrule, role='server']:
   [
   State_11111111111111111( cu.1, cypher.1, pc.1, pw.1, share.1, shared_k.1,
                            signed.1, skV.1
   ),
   Fr( code.1 )
   ]
  -->
   [
   State_111111111111111111( code.1, cu.1, cypher.1, pc.1, pw.1, share.1,
                             shared_k.1, signed.1, skV.1
   )
   ]

// process: out(pc.1:channel,code.1);
rule (modulo E) outpcchannelcode_0_111111111111111111[color=#658040, issapicrule,
                                                      role='server']:
   [
   State_111111111111111111( code.1, cu.1, cypher.1, pc.1, pw.1, share.1,
                             shared_k.1, signed.1, skV.1
   )
   ]
  -->
   [
   Message( pc.1, code.1 ),
   Semistate_1111111111111111111( code.1, cu.1, cypher.1, pc.1, pw.1,
                                  share.1, shared_k.1, signed.1, skV.1
   )
   ]

// process: out(pc.1:channel,code.1);
rule (modulo E) outpcchannelcode_1_111111111111111111[color=#658040, issapicrule,
                                                      role='server']:
   [
   Semistate_1111111111111111111( code.1, cu.1, cypher.1, pc.1, pw.1,
                                  share.1, shared_k.1, signed.1, skV.1
   ),
   Ack( pc.1, code.1 )
   ]
  -->
   [
   State_1111111111111111111( code.1, cu.1, cypher.1, pc.1, pw.1, share.1,
                              shared_k.1, signed.1, skV.1
   )
   ]

// process: in(sccypher.1);
rule (modulo E) insccypher_0_1111111111111111111[color=#658040, issapicrule, role='server']:
   [
   State_1111111111111111111( code.1, cu.1, cypher.1, pc.1, pw.1, share.1,
                              shared_k.1, signed.1, skV.1
   ),
   In( sccypher.1 )
   ]
  -->
   [
   State_11111111111111111111( code.1, cu.1, cypher.1, pc.1, pw.1,
                               sccypher.1, share.1, shared_k.1, signed.1, skV.1
   )
   ]

// process: let codeb.1=sdec(dscode(sccypher.1), shared_k.1)
rule (modulo E) letcodebsdecdscodesccyphersharedk_0_11111111111111111111[color=#658040,
                                                                         issapicrule, role='server']:
   [
   State_11111111111111111111( code.1, cu.1, cypher.1, pc.1, pw.1,
                               sccypher.1, share.1, shared_k.1, signed.1, skV.1
   )
   ]
  -->
   [
   Let_111111111111111111111( <dscode(sccypher.1), shared_k.1>, code.1,
                              cu.1, cypher.1, pc.1, pw.1, sccypher.1, share.1, shared_k.1, signed.1,
                              skV.1
   )
   ]

// process: let codeb.1=sdec(dscode(sccypher.1), shared_k.1)
rule (modulo E) letcodebsdecdscodesccyphersharedk_1_11111111111111111111[color=#658040,
                                                                         no_derivcheck, issapicrule,
                                                                         role='server']:
   [
   Let_111111111111111111111( <senc(x.4, x.5), x.5>, code.1, cu.1, cypher.1,
                              pc.1, pw.1, sccypher.1, share.1, shared_k.1, signed.1, skV.1
   )
   ]
  -->
   [
   Let_1111111111111111111101( x.4, code.1, cu.1, cypher.1, pc.1, pw.1,
                               sccypher.1, share.1, shared_k.1, signed.1, skV.1
   )
   ]

// process: let codeb.1=sdec(dscode(sccypher.1), shared_k.1)
rule (modulo E) letcodebsdecdscodesccyphersharedk_2_11111111111111111111[color=#658040,
                                                                         issapicrule, role='server']:
   [
   Let_1111111111111111111101( codeb.1, code.1, cu.1, cypher.1, pc.1, pw.1,
                               sccypher.1, share.1, shared_k.1, signed.1, skV.1
   )
   ]
  -->
   [
   State_111111111111111111111( code.1, codeb.1, cu.1, cypher.1, pc.1, pw.1,
                                sccypher.1, share.1, shared_k.1, signed.1, skV.1
   )
   ]

// process: if codeb.1=code.1
rule (modulo E) ifcodebcode_0_111111111111111111111[color=#658040, issapicrule, role='server']:
   [
   State_111111111111111111111( code.1, codeb.1, cu.1, cypher.1, pc.1, pw.1,
                                sccypher.1, share.1, shared_k.1, signed.1, skV.1
   )
   ]
  --[ Pred_Eq( codeb.1, code.1 ) ]->
   [
   State_1111111111111111111111( code.1, codeb.1, cu.1, cypher.1, pc.1,
                                 pw.1, sccypher.1, share.1, shared_k.1, signed.1, skV.1
   )
   ]

// process: if codeb.1=code.1
rule (modulo E) ifcodebcode_1_111111111111111111111[color=#658040, issapicrule, role='server']:
   [
   State_111111111111111111111( code.1, codeb.1, cu.1, cypher.1, pc.1, pw.1,
                                sccypher.1, share.1, shared_k.1, signed.1, skV.1
   )
   ]
  --[ Pred_Not_Eq( codeb.1, code.1 ) ]->
   [
   State_1111111111111111111112( code.1, codeb.1, cu.1, cypher.1, pc.1,
                                 pw.1, sccypher.1, share.1, shared_k.1, signed.1, skV.1
   )
   ]

// process: event ProvS( code.1 );
rule (modulo E) eventProvScode_0_1111111111111111111111[color=#658040, issapicrule,
                                                        role='server']:
   [
   State_1111111111111111111111( code.1, codeb.1, cu.1, cypher.1, pc.1,
                                 pw.1, sccypher.1, share.1, shared_k.1, signed.1, skV.1
   )
   ]
  --[ ProvS( code.1 ) ]->
   [
   State_11111111111111111111111( code.1, codeb.1, cu.1, cypher.1, pc.1,
                                  pw.1, sccypher.1, share.1, shared_k.1, signed.1, skV.1
   )
   ]

// process: new kOTP.1;
rule (modulo E) newkOTP_0_11111111111111111111111[color=#658040, issapicrule, role='server']:
   [
   State_11111111111111111111111( code.1, codeb.1, cu.1, cypher.1, pc.1,
                                  pw.1, sccypher.1, share.1, shared_k.1, signed.1, skV.1
   ),
   Fr( kOTP.1 )
   ]
  -->
   [
   State_111111111111111111111111( code.1, codeb.1, cu.1, cypher.1, kOTP.1,
                                   pc.1, pw.1, sccypher.1, share.1, shared_k.1, signed.1, skV.1
   )
   ]

// process: out(sko(senc(kOTP.1, shared_k.1)));
rule (modulo E) outskosenckOTPsharedk_0_111111111111111111111111[color=#658040,
                                                                 issapicrule, role='server']:
   [
   State_111111111111111111111111( code.1, codeb.1, cu.1, cypher.1, kOTP.1,
                                   pc.1, pw.1, sccypher.1, share.1, shared_k.1, signed.1, skV.1
   )
   ]
  -->
   [
   State_1111111111111111111111111( code.1, codeb.1, cu.1, cypher.1, kOTP.1,
                                    pc.1, pw.1, sccypher.1, share.1, shared_k.1, signed.1, skV.1
   ),
   Out( sko(senc(kOTP.1, shared_k.1)) )
   ]

// process: !
rule (modulo E) p_0_1111111111111111111111111[color=#658040,
                                              issapicrule, role='server']:
   [
   State_1111111111111111111111111( code.1, codeb.1, cu.1, cypher.1, kOTP.1,
                                    pc.1, pw.1, sccypher.1, share.1, shared_k.1, signed.1, skV.1
   )
   ]
  -->
   [
   !Semistate_11111111111111111111111111( code.1, codeb.1, cu.1, cypher.1,
                                          kOTP.1, pc.1, pw.1, sccypher.1, share.1, shared_k.1, signed.1, skV.1
   )
   ]

// process: !
rule (modulo E) p_1_1111111111111111111111111[color=#658040,
                                              issapicrule, role='server']:
   [
   !Semistate_11111111111111111111111111( code.1, codeb.1, cu.1, cypher.1,
                                          kOTP.1, pc.1, pw.1, sccypher.1, share.1, shared_k.1, signed.1, skV.1
   )
   ]
  -->
   [
   State_11111111111111111111111111( code.1, codeb.1, cu.1, cypher.1,
                                     kOTP.1, pc.1, pw.1, sccypher.1, share.1, shared_k.1, signed.1, skV.1
   )
   ]

// process: new challenge.1;
rule (modulo E) newchallenge_0_11111111111111111111111111[color=#658040, issapicrule,
                                                          role='server']:
   [
   State_11111111111111111111111111( code.1, codeb.1, cu.1, cypher.1,
                                     kOTP.1, pc.1, pw.1, sccypher.1, share.1, shared_k.1, signed.1, skV.1
   ),
   Fr( challenge.1 )
   ]
  -->
   [
   State_111111111111111111111111111( challenge.1, code.1, codeb.1, cu.1,
                                      cypher.1, kOTP.1, pc.1, pw.1, sccypher.1, share.1, shared_k.1, signed.1,
                                      skV.1
   )
   ]

// process: event Chall( challenge.1, shared_k.1 );
rule (modulo E) eventChallchallengesharedk_0_111111111111111111111111111[color=#658040,
                                                                         issapicrule, role='server']:
   [
   State_111111111111111111111111111( challenge.1, code.1, codeb.1, cu.1,
                                      cypher.1, kOTP.1, pc.1, pw.1, sccypher.1, share.1, shared_k.1, signed.1,
                                      skV.1
   )
   ]
  --[ Chall( challenge.1, shared_k.1 ) ]->
   [
   State_1111111111111111111111111111( challenge.1, code.1, codeb.1, cu.1,
                                       cypher.1, kOTP.1, pc.1, pw.1, sccypher.1, share.1, shared_k.1,
                                       signed.1, skV.1
   )
   ]

// process: out(senc(challenge.1, shared_k.1));
rule (modulo E) outsencchallengesharedk_0_1111111111111111111111111111[color=#658040,
                                                                       issapicrule, role='server']:
   [
   State_1111111111111111111111111111( challenge.1, code.1, codeb.1, cu.1,
                                       cypher.1, kOTP.1, pc.1, pw.1, sccypher.1, share.1, shared_k.1,
                                       signed.1, skV.1
   )
   ]
  -->
   [
   State_11111111111111111111111111111( challenge.1, code.1, codeb.1, cu.1,
                                        cypher.1, kOTP.1, pc.1, pw.1, sccypher.1, share.1, shared_k.1,
                                        signed.1, skV.1
   ),
   Out( senc(challenge.1, shared_k.1) )
   ]

// process: in(hashed.1);
rule (modulo E) inhashed_0_11111111111111111111111111111[color=#658040, issapicrule, role='server']:
   [
   State_11111111111111111111111111111( challenge.1, code.1, codeb.1, cu.1,
                                        cypher.1, kOTP.1, pc.1, pw.1, sccypher.1, share.1, shared_k.1,
                                        signed.1, skV.1
   ),
   In( hashed.1 )
   ]
  -->
   [
   State_111111111111111111111111111111( challenge.1, code.1, codeb.1, cu.1,
                                         cypher.1, hashed.1, kOTP.1, pc.1, pw.1, sccypher.1, share.1,
                                         shared_k.1, signed.1, skV.1
   )
   ]

// process: if hashed.1=<h(pw.1), hash(kOTP.1, challenge.1)>
rule (modulo E) ifhashedhpwhashkOTPchallenge_0_111111111111111111111111111111[color=#658040,
                                                                              issapicrule, role='server']:
   [
   State_111111111111111111111111111111( challenge.1, code.1, codeb.1, cu.1,
                                         cypher.1, hashed.1, kOTP.1, pc.1, pw.1, sccypher.1, share.1,
                                         shared_k.1, signed.1, skV.1
   )
   ]
  --[ Pred_Eq( hashed.1, <h(pw.1), hash(kOTP.1, challenge.1)> ) ]->
   [
   State_1111111111111111111111111111111( challenge.1, code.1, codeb.1,
                                          cu.1, cypher.1, hashed.1, kOTP.1, pc.1, pw.1, sccypher.1, share.1,
                                          shared_k.1, signed.1, skV.1
   )
   ]

// process: if hashed.1=<h(pw.1), hash(kOTP.1, challenge.1)>
rule (modulo E) ifhashedhpwhashkOTPchallenge_1_111111111111111111111111111111[color=#658040,
                                                                              issapicrule, role='server']:
   [
   State_111111111111111111111111111111( challenge.1, code.1, codeb.1, cu.1,
                                         cypher.1, hashed.1, kOTP.1, pc.1, pw.1, sccypher.1, share.1,
                                         shared_k.1, signed.1, skV.1
   )
   ]
  --[ Pred_Not_Eq( hashed.1, <h(pw.1), hash(kOTP.1, challenge.1)> ) ]->
   [
   State_1111111111111111111111111111112( challenge.1, code.1, codeb.1,
                                          cu.1, cypher.1, hashed.1, kOTP.1, pc.1, pw.1, sccypher.1, share.1,
                                          shared_k.1, signed.1, skV.1
   )
   ]

// process: event Accept( pw.1, challenge.1 );
rule (modulo E) eventAcceptpwchallenge_0_1111111111111111111111111111111[color=#658040,
                                                                         issapicrule, role='server']:
   [
   State_1111111111111111111111111111111( challenge.1, code.1, codeb.1,
                                          cu.1, cypher.1, hashed.1, kOTP.1, pc.1, pw.1, sccypher.1, share.1,
                                          shared_k.1, signed.1, skV.1
   )
   ]
  --[ Accept( pw.1, challenge.1 ) ]->
   [
   State_11111111111111111111111111111111( challenge.1, code.1, codeb.1,
                                           cu.1, cypher.1, hashed.1, kOTP.1, pc.1, pw.1, sccypher.1, share.1,
                                           shared_k.1, signed.1, skV.1
   )
   ]

// process: 0
rule (modulo E) p_0_11111111111111111111111111111111[color=#658040, issapicrule, role='server']:
   [
   State_11111111111111111111111111111111( challenge.1, code.1, codeb.1,
                                           cu.1, cypher.1, hashed.1, kOTP.1, pc.1, pw.1, sccypher.1, share.1,
                                           shared_k.1, signed.1, skV.1
   )
   ]
  -->
   [ ]

// process: 0
rule (modulo E) p_0_1111111111111111111111111111112[color=#658040, issapicrule, role='server']:
   [
   State_1111111111111111111111111111112( challenge.1, code.1, codeb.1,
                                          cu.1, cypher.1, hashed.1, kOTP.1, pc.1, pw.1, sccypher.1, share.1,
                                          shared_k.1, signed.1, skV.1
   )
   ]
  -->
   [ ]

// process: 0
rule (modulo E) p_0_1111111111111111111112[color=#658040,
                                           issapicrule, role='server']:
   [
   State_1111111111111111111112( code.1, codeb.1, cu.1, cypher.1, pc.1,
                                 pw.1, sccypher.1, share.1, shared_k.1, signed.1, skV.1
   )
   ]
  -->
   [ ]

// process: 0
rule (modulo E) p_0_1111111111111112[color=#658040,
                                     issapicrule, role='server']:
   [
   State_1111111111111112( cu.1, cypher.1, pc.1, pw.1, share.1, shared_k.1,
                           signed.1, skV.1
   )
   ]
  -->
   [ ]

// process: !
rule (modulo E) p_0_11111111112[color=#ffffff, issapicrule,
                                role='Process']:
   [ State_11111111112( cu.1, pc.1, pw.1, skV.1 ) ]
  -->
   [ !Semistate_111111111121( cu.1, pc.1, pw.1, skV.1 ) ]

// process: !
rule (modulo E) p_1_11111111112[color=#ffffff, issapicrule,
                                role='Process']:
   [ !Semistate_111111111121( cu.1, pc.1, pw.1, skV.1 ) ]
  -->
   [ State_111111111121( cu.1, pc.1, pw.1, skV.1 ) ]

// process: |
rule (modulo E) p_0_111111111121[color=#ffffff, issapicrule,
                                 role='Process']:
   [ State_111111111121( cu.1, pc.1, pw.1, skV.1 ) ]
  -->
   [
   State_1111111111211( cu.1, pc.1, pw.1, skV.1 ),
   State_1111111111212( cu.1, pc.1, pw.1, skV.1 )
   ]

// process: user();
rule (modulo E) user_0_1111111111211[color=#ffffff,
                                     issapicrule, role='Process']:
   [ State_1111111111211( cu.1, pc.1, pw.1, skV.1 ) ]
  -->
   [ State_11111111112111( cu.1, pc.1, pw.1, skV.1 ) ]

// process: in(pc.1:channel,code.2);
rule (modulo E) inpcchannelcode_0_11111111112111[color=#504080, issapicrule,
                                                 role='user']:
   [ State_11111111112111( cu.1, pc.1, pw.1, skV.1 ), Message( pc.1, x.2 ) ]
  -->
   [ Let_111111111121111( x.2, cu.1, pc.1, pw.1, skV.1 ), Ack( pc.1, x.2 ) ]

// process: in(pc.1:channel,code.2);
rule (modulo E) inpcchannelcode_1_11111111112111[color=#504080, issapicrule,
                                                 role='user']:
   [ Let_111111111121111( code.2, cu.1, pc.1, pw.1, skV.1 ) ]
  -->
   [ State_111111111121111( cu.1, pc.1, pw.1, skV.1, code.2 ) ]

// process: event ProvU( code.2 );
rule (modulo E) eventProvUcode_0_111111111121111[color=#504080, issapicrule, role='user']:
   [ State_111111111121111( cu.1, pc.1, pw.1, skV.1, code.2 ) ]
  --[ ProvU( code.2 ) ]->
   [ State_1111111111211111( cu.1, pc.1, pw.1, skV.1, code.2 ) ]

// process: out(cde(code.2));
rule (modulo E) outcdecode_0_1111111111211111[color=#504080, issapicrule, role='user']:
   [ State_1111111111211111( cu.1, pc.1, pw.1, skV.1, code.2 ) ]
  -->
   [
   State_11111111112111111( cu.1, pc.1, pw.1, skV.1, code.2 ),
   Out( cde(code.2) )
   ]

// process: !
rule (modulo E) p_0_11111111112111111[color=#504080,
                                      issapicrule, role='user']:
   [ State_11111111112111111( cu.1, pc.1, pw.1, skV.1, code.2 ) ]
  -->
   [ !Semistate_111111111121111111( cu.1, pc.1, pw.1, skV.1, code.2 ) ]

// process: !
rule (modulo E) p_1_11111111112111111[color=#504080,
                                      issapicrule, role='user']:
   [ !Semistate_111111111121111111( cu.1, pc.1, pw.1, skV.1, code.2 ) ]
  -->
   [ State_111111111121111111( cu.1, pc.1, pw.1, skV.1, code.2 ) ]

// process: new fr.1;
rule (modulo E) newfr_0_111111111121111111[color=#504080, issapicrule, role='user']:
   [ State_111111111121111111( cu.1, pc.1, pw.1, skV.1, code.2 ), Fr( fr.1 )
   ]
  -->
   [ State_1111111111211111111( cu.1, fr.1, pc.1, pw.1, skV.1, code.2 ) ]

// process: event AskU( pw.1, fr.1 );
rule (modulo E) eventAskUpwfr_0_1111111111211111111[color=#504080, issapicrule,
                                                    role='user']:
   [ State_1111111111211111111( cu.1, fr.1, pc.1, pw.1, skV.1, code.2 ) ]
  --[ AskU( pw.1, fr.1 ) ]->
   [ State_11111111112111111111( cu.1, fr.1, pc.1, pw.1, skV.1, code.2 ) ]

// process: out(cu.1:channel,<pw.1, fr.1>);
rule (modulo E) outcuchannelpwfr_0_11111111112111111111[color=#504080,
                                                        issapicrule, role='user']:
   [ State_11111111112111111111( cu.1, fr.1, pc.1, pw.1, skV.1, code.2 ) ]
  -->
   [
   Message( cu.1, <pw.1, fr.1> ),
   Semistate_111111111121111111111( cu.1, fr.1, pc.1, pw.1, skV.1, code.2 )
   ]

// process: out(cu.1:channel,<pw.1, fr.1>);
rule (modulo E) outcuchannelpwfr_1_11111111112111111111[color=#504080,
                                                        issapicrule, role='user']:
   [
   Semistate_111111111121111111111( cu.1, fr.1, pc.1, pw.1, skV.1, code.2 ),
   Ack( cu.1, <pw.1, fr.1> )
   ]
  -->
   [ State_111111111121111111111( cu.1, fr.1, pc.1, pw.1, skV.1, code.2 ) ]

// process: 0
rule (modulo E) p_0_111111111121111111111[color=#504080,
                                          issapicrule, role='user']:
   [ State_111111111121111111111( cu.1, fr.1, pc.1, pw.1, skV.1, code.2 ) ]
  -->
   [ ]

// process: !
rule (modulo E) p_0_1111111111212[color=#ffffff,
                                  issapicrule, role='Process']:
   [ State_1111111111212( cu.1, pc.1, pw.1, skV.1 ) ]
  -->
   [ !Semistate_11111111112121( cu.1, pc.1, pw.1, skV.1 ) ]

// process: !
rule (modulo E) p_1_1111111111212[color=#ffffff,
                                  issapicrule, role='Process']:
   [ !Semistate_11111111112121( cu.1, pc.1, pw.1, skV.1 ) ]
  -->
   [ State_11111111112121( cu.1, pc.1, pw.1, skV.1 ) ]

// process: enclave();
rule (modulo E) enclave_0_11111111112121[color=#ffffff, issapicrule, role='Process']:
   [ State_11111111112121( cu.1, pc.1, pw.1, skV.1 ) ]
  -->
   [ State_111111111121211( cu.1, pc.1, pw.1, skV.1 ) ]

// process: new shared_k.2;
rule (modulo E) newsharedk_0_111111111121211[color=#80407b, issapicrule, role='enclave']:
   [ State_111111111121211( cu.1, pc.1, pw.1, skV.1 ), Fr( shared_k.2 ) ]
  -->
   [ State_1111111111212111( cu.1, pc.1, pw.1, skV.1, shared_k.2 ) ]

// process: event SessionP( pk(skV.1), shared_k.2 );
rule (modulo E) eventSessionPpkskVsharedk_0_1111111111212111[color=#80407b,
                                                             issapicrule, role='enclave']:
   [ State_1111111111212111( cu.1, pc.1, pw.1, skV.1, shared_k.2 ) ]
  --[ SessionP( pk(skV.1), shared_k.2 ) ]->
   [ State_11111111112121111( cu.1, pc.1, pw.1, skV.1, shared_k.2 ) ]

// process: out(shared(<aenc(shared_k.2, pk(skV.1)), rep(aenc(shared_k.2, pk(skV.1)), 'loc')>));
rule (modulo E) outsharedaencsharedkpkskVrepaencsharedkpkskVloc_0_11111111112121111[color=#80407b,
                                                                                    issapicrule,
                                                                                    role='enclave']:
   [ State_11111111112121111( cu.1, pc.1, pw.1, skV.1, shared_k.2 ) ]
  -->
   [
   State_111111111121211111( cu.1, pc.1, pw.1, skV.1, shared_k.2 ),
   Out( shared(<aenc(shared_k.2, pk(skV.1)), 
                rep(aenc(shared_k.2, pk(skV.1)), 'loc')>)
   )
   ]

// process: in(cdcode.1);
rule (modulo E) incdcode_0_111111111121211111[color=#80407b, issapicrule, role='enclave']:
   [
   State_111111111121211111( cu.1, pc.1, pw.1, skV.1, shared_k.2 ),
   In( cdcode.1 )
   ]
  -->
   [
   State_1111111111212111111( cdcode.1, cu.1, pc.1, pw.1, skV.1, shared_k.2
   )
   ]

// process: event ProvE( dcde(cdcode.1) );
rule (modulo E) eventProvEdcdecdcode_0_1111111111212111111[color=#80407b,
                                                           issapicrule, role='enclave']:
   [
   State_1111111111212111111( cdcode.1, cu.1, pc.1, pw.1, skV.1, shared_k.2
   )
   ]
  --[ ProvE( dcde(cdcode.1) ) ]->
   [
   State_11111111112121111111( cdcode.1, cu.1, pc.1, pw.1, skV.1, shared_k.2
   )
   ]

// process: out(dscode(senc(dcde(cdcode.1), shared_k.2)));
rule (modulo E) outdscodesencdcdecdcodesharedk_0_11111111112121111111[color=#80407b,
                                                                      issapicrule, role='enclave']:
   [
   State_11111111112121111111( cdcode.1, cu.1, pc.1, pw.1, skV.1, shared_k.2
   )
   ]
  -->
   [
   State_111111111121211111111( cdcode.1, cu.1, pc.1, pw.1, skV.1,
                                shared_k.2
   ),
   Out( dscode(senc(dcde(cdcode.1), shared_k.2)) )
   ]

// process: in(skosenc.1);
rule (modulo E) inskosenc_0_111111111121211111111[color=#80407b, issapicrule, role='enclave']:
   [
   State_111111111121211111111( cdcode.1, cu.1, pc.1, pw.1, skV.1,
                                shared_k.2
   ),
   In( skosenc.1 )
   ]
  -->
   [
   State_1111111111212111111111( cdcode.1, cu.1, pc.1, pw.1, skV.1,
                                 skosenc.1, shared_k.2
   )
   ]

// process: let kOTP.2=sdec(dsko(skosenc.1), shared_k.2)
rule (modulo E) letkOTPsdecdskoskosencsharedk_0_1111111111212111111111[color=#80407b,
                                                                       issapicrule, role='enclave']:
   [
   State_1111111111212111111111( cdcode.1, cu.1, pc.1, pw.1, skV.1,
                                 skosenc.1, shared_k.2
   )
   ]
  -->
   [
   Let_11111111112121111111111( <dsko(skosenc.1), shared_k.2>, cdcode.1,
                                cu.1, pc.1, pw.1, skV.1, skosenc.1, shared_k.2
   )
   ]

// process: let kOTP.2=sdec(dsko(skosenc.1), shared_k.2)
rule (modulo E) letkOTPsdecdskoskosencsharedk_1_1111111111212111111111[color=#80407b,
                                                                       no_derivcheck, issapicrule,
                                                                       role='enclave']:
   [
   Let_11111111112121111111111( <senc(x.4, x.5), x.5>, cdcode.1, cu.1, pc.1,
                                pw.1, skV.1, skosenc.1, shared_k.2
   )
   ]
  -->
   [
   Let_111111111121211111111101( x.4, cdcode.1, cu.1, pc.1, pw.1, skV.1,
                                 skosenc.1, shared_k.2
   )
   ]

// process: let kOTP.2=sdec(dsko(skosenc.1), shared_k.2)
rule (modulo E) letkOTPsdecdskoskosencsharedk_2_1111111111212111111111[color=#80407b,
                                                                       issapicrule, role='enclave']:
   [
   Let_111111111121211111111101( kOTP.2, cdcode.1, cu.1, pc.1, pw.1, skV.1,
                                 skosenc.1, shared_k.2
   )
   ]
  -->
   [
   State_11111111112121111111111( cdcode.1, cu.1, pc.1, pw.1, skV.1,
                                  skosenc.1, kOTP.2, shared_k.2
   )
   ]

// process: !
rule (modulo E) p_0_11111111112121111111111[color=#80407b,
                                            issapicrule, role='enclave']:
   [
   State_11111111112121111111111( cdcode.1, cu.1, pc.1, pw.1, skV.1,
                                  skosenc.1, kOTP.2, shared_k.2
   )
   ]
  -->
   [
   !Semistate_111111111121211111111111( cdcode.1, cu.1, pc.1, pw.1, skV.1,
                                        skosenc.1, kOTP.2, shared_k.2
   )
   ]

// process: !
rule (modulo E) p_1_11111111112121111111111[color=#80407b,
                                            issapicrule, role='enclave']:
   [
   !Semistate_111111111121211111111111( cdcode.1, cu.1, pc.1, pw.1, skV.1,
                                        skosenc.1, kOTP.2, shared_k.2
   )
   ]
  -->
   [
   State_111111111121211111111111( cdcode.1, cu.1, pc.1, pw.1, skV.1,
                                   skosenc.1, kOTP.2, shared_k.2
   )
   ]

// process: in(cu.1:channel,<=pw.1, fr.2>);
rule (modulo E) incuchannelpwfr_0_111111111121211111111111[color=#80407b,
                                                           issapicrule, role='enclave']:
   [
   State_111111111121211111111111( cdcode.1, cu.1, pc.1, pw.1, skV.1,
                                   skosenc.1, kOTP.2, shared_k.2
   ),
   Message( cu.1, x.3 )
   ]
  -->
   [
   Let_1111111111212111111111111( x.3, cdcode.1, cu.1, pc.1, pw.1, skV.1,
                                  skosenc.1, kOTP.2, shared_k.2
   ),
   Ack( cu.1, x.3 )
   ]

// process: in(cu.1:channel,<=pw.1, fr.2>);
rule (modulo E) incuchannelpwfr_1_111111111121211111111111[color=#80407b,
                                                           issapicrule, role='enclave']:
   [
   Let_1111111111212111111111111( <pw.1, fr.2>, cdcode.1, cu.1, pc.1, pw.1,
                                  skV.1, skosenc.1, kOTP.2, shared_k.2
   )
   ]
  -->
   [
   State_1111111111212111111111111( cdcode.1, cu.1, pc.1, pw.1, skV.1,
                                    skosenc.1, fr.2, kOTP.2, shared_k.2
   )
   ]

// process: in(cypher.2);
rule (modulo E) incypher_0_1111111111212111111111111[color=#80407b, issapicrule, role='enclave']:
   [
   State_1111111111212111111111111( cdcode.1, cu.1, pc.1, pw.1, skV.1,
                                    skosenc.1, fr.2, kOTP.2, shared_k.2
   ),
   In( cypher.2 )
   ]
  -->
   [
   State_11111111112121111111111111( cdcode.1, cu.1, pc.1, pw.1, skV.1,
                                     skosenc.1, cypher.2, fr.2, kOTP.2, shared_k.2
   )
   ]

// process: let challenge.2=sdec(cypher.2, shared_k.2)
rule (modulo E) letchallengesdeccyphersharedk_0_11111111112121111111111111[color=#80407b,
                                                                           issapicrule, role='enclave']:
   [
   State_11111111112121111111111111( cdcode.1, cu.1, pc.1, pw.1, skV.1,
                                     skosenc.1, cypher.2, fr.2, kOTP.2, shared_k.2
   )
   ]
  -->
   [
   Let_111111111121211111111111111( <cypher.2, shared_k.2>, cdcode.1, cu.1,
                                    pc.1, pw.1, skV.1, skosenc.1, cypher.2, fr.2, kOTP.2, shared_k.2
   )
   ]

// process: let challenge.2=sdec(cypher.2, shared_k.2)
rule (modulo E) letchallengesdeccyphersharedk_1_11111111112121111111111111[color=#80407b,
                                                                           no_derivcheck, issapicrule,
                                                                           role='enclave']:
   [
   Let_111111111121211111111111111( <senc(x.4, x.5), x.5>, cdcode.1, cu.1,
                                    pc.1, pw.1, skV.1, skosenc.1, cypher.2, fr.2, kOTP.2, shared_k.2
   )
   ]
  -->
   [
   Let_1111111111212111111111111101( x.4, cdcode.1, cu.1, pc.1, pw.1, skV.1,
                                     skosenc.1, cypher.2, fr.2, kOTP.2, shared_k.2
   )
   ]

// process: let challenge.2=sdec(cypher.2, shared_k.2)
rule (modulo E) letchallengesdeccyphersharedk_2_11111111112121111111111111[color=#80407b,
                                                                           issapicrule, role='enclave']:
   [
   Let_1111111111212111111111111101( challenge.2, cdcode.1, cu.1, pc.1,
                                     pw.1, skV.1, skosenc.1, cypher.2, fr.2, kOTP.2, shared_k.2
   )
   ]
  -->
   [
   State_111111111121211111111111111( cdcode.1, cu.1, pc.1, pw.1, skV.1,
                                      skosenc.1, challenge.2, cypher.2, fr.2, kOTP.2, shared_k.2
   )
   ]

// process: event Ask( pw.1, challenge.2, fr.2, shared_k.2 );
rule (modulo E) eventAskpwchallengefrsharedk_0_111111111121211111111111111[color=#80407b,
                                                                           issapicrule, role='enclave']:
   [
   State_111111111121211111111111111( cdcode.1, cu.1, pc.1, pw.1, skV.1,
                                      skosenc.1, challenge.2, cypher.2, fr.2, kOTP.2, shared_k.2
   )
   ]
  --[ Ask( pw.1, challenge.2, fr.2, shared_k.2 ) ]->
   [
   State_1111111111212111111111111111( cdcode.1, cu.1, pc.1, pw.1, skV.1,
                                       skosenc.1, challenge.2, cypher.2, fr.2, kOTP.2, shared_k.2
   )
   ]

// process: out(<h(pw.1), hash(kOTP.2, challenge.2)>);
rule (modulo E) outhpwhashkOTPchallenge_0_1111111111212111111111111111[color=#80407b,
                                                                       issapicrule, role='enclave']:
   [
   State_1111111111212111111111111111( cdcode.1, cu.1, pc.1, pw.1, skV.1,
                                       skosenc.1, challenge.2, cypher.2, fr.2, kOTP.2, shared_k.2
   )
   ]
  -->
   [
   State_11111111112121111111111111111( cdcode.1, cu.1, pc.1, pw.1, skV.1,
                                        skosenc.1, challenge.2, cypher.2, fr.2, kOTP.2, shared_k.2
   ),
   Out( <h(pw.1), hash(kOTP.2, challenge.2)> )
   ]

// process: 0
rule (modulo E) p_0_11111111112121111111111111111[color=#80407b, issapicrule, role='enclave']:
   [
   State_11111111112121111111111111111( cdcode.1, cu.1, pc.1, pw.1, skV.1,
                                        skosenc.1, challenge.2, cypher.2, fr.2, kOTP.2, shared_k.2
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
