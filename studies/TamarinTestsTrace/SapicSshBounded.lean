/- The spthy file from `ssh-with-forwarding-bounded.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import Tamarin.DSL

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory SSH

begin

// Function signature and definition of the equational theory E

builtins: diffie-hellman
builtins: dest-pairing
functions: hash/1, ishash/1 [destructor],
           isnest/1 [destructor], issign/2 [destructor], kdfPtoS/1, kdfStoP/1,
           nest/1, pair/2, pk/1, sdec/2 [destructor], senc/2, sign/2,
           true/0, verify/3 [destructor]
equations:
    fst(<x.1, x.2>) = x.1,
    ishash(hash(x)) = true,
    isnest(nest(x)) = true,
    issign(sign(m, sk), pk(sk)) = true,
    sdec(senc(x.1, x.2), x.2) = x.1,
    snd(<x.1, x.2>) = x.2,
    verify(sign(x.1, x.2), x.1, pk(x.2)) = true

heuristic: p

lemma secretShares [reuse]:
  all-traces "¬(∃ k #i #j. (Share( k ) @ #i) ∧ (!KU( k ) @ #j))"
/*
guarded formula characterizing all counter-examples:
"∃ k #i #j. (Share( k ) @ #i) ∧ (!KU( k ) @ #j)"
*/
by sorry

lemma injPS [reuse]:
  all-traces
  "∀ a b skS skP t #i.
    (AcceptP( a, b, skS, skP, t ) @ #i) ⇒
    (∃ skP2 #j. (#j < #i) ∧ (AcceptS( a, b, skS, skP2 ) @ #j))"
/*
guarded formula characterizing all counter-examples:
"∃ a b skS skP t #i.
  (AcceptP( a, b, skS, skP, t ) @ #i)
 ∧
  ∀ skP2 #j. (AcceptS( a, b, skS, skP2 ) @ #j) ⇒ ¬(#j < #i)"
*/
by sorry

lemma injSP [reuse, use_induction]:
  all-traces
  "∀ a b skS skP t #i.
    (AcceptS2( a, b, skS, skP, t ) @ #i) ⇒
    (∃ #j. (#j < #i) ∧ (AcceptP2( a, b, skS, skP, t ) @ #j))"
/*
guarded formula characterizing all counter-examples:
"∃ a b skS skP t #i.
  (AcceptS2( a, b, skS, skP, t ) @ #i)
 ∧
  ∀ #j. (AcceptP2( a, b, skS, skP, t ) @ #j) ⇒ ¬(#j < #i)"
*/
by sorry

lemma secretS [reuse]:
  all-traces "¬(∃ k #i #j. (KeyS2( k ) @ #i) ∧ (!KU( k ) @ #j))"
/*
guarded formula characterizing all counter-examples:
"∃ k #i #j. (KeyS2( k ) @ #i) ∧ (!KU( k ) @ #j)"
*/
by sorry

// process: new ~remote.1:channel;
rule (modulo E) Init[color=#ffffff,
                     issapicrule, role='Process']:
   [ ] --[ Init( ) ]-> [ State_( ) ]

// process: new ~remote.1:channel;
rule (modulo E) newremotechannel_0_[color=#ffffff, issapicrule, role='Process']:
   [ State_( ), Fr( ~remote.1 ) ] --> [ State_1( ~remote.1 ) ]

// process: !
rule (modulo E) p_0_1[color=#ffffff, issapicrule,
                      role='Process']:
   [ State_1( ~remote.1 ) ] --> [ !Semistate_11( ~remote.1 ) ]

// process: !
rule (modulo E) p_1_1[color=#ffffff, issapicrule,
                      role='Process']:
   [ !Semistate_11( ~remote.1 ) ] --> [ State_11( ~remote.1 ) ]

// process: new ~skS.1;
rule (modulo E) newskS_0_11[color=#ffffff,
                            issapicrule, role='Process']:
   [ State_11( ~remote.1 ), Fr( ~skS.1 ) ]
  -->
   [ State_111( ~remote.1, ~skS.1 ) ]

// process: out(pk(~skS.1));
rule (modulo E) outpkskS_0_111[color=#ffffff,
                               issapicrule, role='Process']:
   [ State_111( ~remote.1, ~skS.1 ) ]
  -->
   [ State_1111( ~remote.1, ~skS.1 ), Out( pk(~skS.1) ) ]

// process: !
rule (modulo E) p_0_1111[color=#ffffff, issapicrule,
                         role='Process']:
   [ State_1111( ~remote.1, ~skS.1 ) ]
  -->
   [ !Semistate_11111( ~remote.1, ~skS.1 ) ]

// process: !
rule (modulo E) p_1_1111[color=#ffffff, issapicrule,
                         role='Process']:
   [ !Semistate_11111( ~remote.1, ~skS.1 ) ]
  -->
   [ State_11111( ~remote.1, ~skS.1 ) ]

// process: new ~skP.1;
rule (modulo E) newskP_0_11111[color=#ffffff,
                               issapicrule, role='Process']:
   [ State_11111( ~remote.1, ~skS.1 ), Fr( ~skP.1 ) ]
  -->
   [ State_111111( ~remote.1, ~skP.1, ~skS.1 ) ]

// process: out(pk(~skP.1));
rule (modulo E) outpkskP_0_111111[color=#ffffff, issapicrule, role='Process']:
   [ State_111111( ~remote.1, ~skP.1, ~skS.1 ) ]
  -->
   [ State_1111111( ~remote.1, ~skP.1, ~skS.1 ), Out( pk(~skP.1) ) ]

// process: !
rule (modulo E) p_0_1111111[color=#ffffff, issapicrule,
                            role='Process']:
   [ State_1111111( ~remote.1, ~skP.1, ~skS.1 ) ]
  -->
   [ !Semistate_11111111( ~remote.1, ~skP.1, ~skS.1 ) ]

// process: !
rule (modulo E) p_1_1111111[color=#ffffff, issapicrule,
                            role='Process']:
   [ !Semistate_11111111( ~remote.1, ~skP.1, ~skS.1 ) ]
  -->
   [ State_11111111( ~remote.1, ~skP.1, ~skS.1 ) ]

// process: |
rule (modulo E) p_0_11111111[color=#ffffff, issapicrule,
                             role='Process']:
   [ State_11111111( ~remote.1, ~skP.1, ~skS.1 ) ]
  -->
   [
   State_111111111( ~remote.1, ~skP.1, ~skS.1 ),
   State_111111112( ~remote.1, ~skP.1, ~skS.1 )
   ]

// process: |
rule (modulo E) p_0_111111111[color=#ffffff, issapicrule,
                              role='Process']:
   [ State_111111111( ~remote.1, ~skP.1, ~skS.1 ) ]
  -->
   [
   State_1111111111( ~remote.1, ~skP.1, ~skS.1 ),
   State_1111111112( ~remote.1, ~skP.1, ~skS.1 )
   ]

// process: P(pk(~skS.1), ~skP.1, pk(~skP.1));
rule (modulo E) PpkskSskPpkskP_0_1111111111[color=#ffffff, issapicrule,
                                            role='Process']:
   [ State_1111111111( ~remote.1, ~skP.1, ~skS.1 ) ]
  -->
   [ State_11111111111( ~remote.1, ~skP.1, ~skS.1 ) ]

// process: new ~a.1;
rule (modulo E) newa_0_11111111111[color=#6c8040,
                                   issapicrule, role='P']:
   [ State_11111111111( ~remote.1, ~skP.1, ~skS.1 ), Fr( ~a.1 ) ]
  -->
   [ State_111111111111( ~a.1, ~remote.1, ~skP.1, ~skS.1 ) ]

// process: event Share( ~a.1 );
rule (modulo E) eventSharea_0_111111111111[color=#6c8040, issapicrule, role='P']:
   [ State_111111111111( ~a.1, ~remote.1, ~skP.1, ~skS.1 ) ]
  --[ Share( ~a.1 ) ]->
   [ State_1111111111111( ~a.1, ~remote.1, ~skP.1, ~skS.1 ) ]

// process: event Honnest( 'g'^~a.1 );
rule (modulo E) eventHonnestga_0_1111111111111[color=#6c8040, issapicrule, role='P']:
   [ State_1111111111111( ~a.1, ~remote.1, ~skP.1, ~skS.1 ) ]
  --[ Honnest( 'g'^~a.1 ) ]->
   [ State_11111111111111( ~a.1, ~remote.1, ~skP.1, ~skS.1 ) ]

// process: out('g'^~a.1);
rule (modulo E) outga_0_11111111111111[color=#6c8040, issapicrule, role='P']:
   [ State_11111111111111( ~a.1, ~remote.1, ~skP.1, ~skS.1 ) ]
  -->
   [
   State_111111111111111( ~a.1, ~remote.1, ~skP.1, ~skS.1 ), Out( 'g'^~a.1 )
   ]

// process: in(<sig.1, opks.1, B.1>);
rule (modulo E) insigopksB_0_111111111111111[color=#6c8040, issapicrule, role='P']:
   [
   State_111111111111111( ~a.1, ~remote.1, ~skP.1, ~skS.1 ),
   In( <sig.1, opks.1, B.1> )
   ]
  -->
   [
   State_1111111111111111( ~a.1, ~remote.1, ~skP.1, ~skS.1, B.1, opks.1,
                           sig.1
   )
   ]

// process: if pk(~skS.1)=opks.1
rule (modulo E) ifpkskSopks_0_1111111111111111[color=#6c8040, issapicrule, role='P']:
   [
   State_1111111111111111( ~a.1, ~remote.1, ~skP.1, ~skS.1, B.1, opks.1,
                           sig.1
   )
   ]
  --[ Pred_Eq( pk(~skS.1), opks.1 ) ]->
   [
   State_11111111111111111( ~a.1, ~remote.1, ~skP.1, ~skS.1, B.1, opks.1,
                            sig.1
   )
   ]

// process: if pk(~skS.1)=opks.1
rule (modulo E) ifpkskSopks_1_1111111111111111[color=#6c8040, issapicrule, role='P']:
   [
   State_1111111111111111( ~a.1, ~remote.1, ~skP.1, ~skS.1, B.1, opks.1,
                           sig.1
   )
   ]
  --[ Pred_Not_Eq( pk(~skS.1), opks.1 ) ]->
   [
   State_11111111111111112( ~a.1, ~remote.1, ~skP.1, ~skS.1, B.1, opks.1,
                            sig.1
   )
   ]

// process: if verify(sig.1, <'server_sign', hash(<pk(~skS.1), 'g'^~a.1, B.1>)>, pk(~skS.1))=true
rule (modulo E) ifverifysigserversignhashpkskSgaBpkskStrue_0_11111111111111111[color=#6c8040,
                                                                               issapicrule, role='P']:
   [
   State_11111111111111111( ~a.1, ~remote.1, ~skP.1, ~skS.1, B.1, opks.1,
                            sig.1
   )
   ]
  --[
  Pred_Eq( verify(sig.1,
                  <'server_sign', hash(<pk(~skS.1), 'g'^~a.1, B.1>)>, pk(~skS.1)),
           true
  )
  ]->
   [
   State_111111111111111111( ~a.1, ~remote.1, ~skP.1, ~skS.1, B.1, opks.1,
                             sig.1
   )
   ]

// process: if verify(sig.1, <'server_sign', hash(<pk(~skS.1), 'g'^~a.1, B.1>)>, pk(~skS.1))=true
rule (modulo E) ifverifysigserversignhashpkskSgaBpkskStrue_1_11111111111111111[color=#6c8040,
                                                                               issapicrule, role='P']:
   [
   State_11111111111111111( ~a.1, ~remote.1, ~skP.1, ~skS.1, B.1, opks.1,
                            sig.1
   )
   ]
  --[
  Pred_Not_Eq( verify(sig.1,
                      <'server_sign', hash(<pk(~skS.1), 'g'^~a.1, B.1>)>, pk(~skS.1)),
               true
  )
  ]->
   [
   State_111111111111111112( ~a.1, ~remote.1, ~skP.1, ~skS.1, B.1, opks.1,
                             sig.1
   )
   ]

// process: event AcceptP( 'g'^~a.1, B.1, pk(~skS.1), pk(~skP.1), 'source' );
rule (modulo E) eventAcceptPgaBpkskSpkskPsource_0_111111111111111111[color=#6c8040,
                                                                     issapicrule, role='P']:
   [
   State_111111111111111111( ~a.1, ~remote.1, ~skP.1, ~skS.1, B.1, opks.1,
                             sig.1
   )
   ]
  --[ AcceptP( 'g'^~a.1, B.1, pk(~skS.1), pk(~skP.1), 'source' ) ]->
   [
   State_1111111111111111111( ~a.1, ~remote.1, ~skP.1, ~skS.1, B.1, opks.1,
                              sig.1
   )
   ]

// process: event KeyP( B.1^~a.1 );
rule (modulo E) eventKeyPBa_0_1111111111111111111[color=#6c8040, issapicrule, role='P']:
   [
   State_1111111111111111111( ~a.1, ~remote.1, ~skP.1, ~skS.1, B.1, opks.1,
                              sig.1
   )
   ]
  --[ KeyP( B.1^~a.1 ) ]->
   [
   State_11111111111111111111( ~a.1, ~remote.1, ~skP.1, ~skS.1, B.1, opks.1,
                               sig.1
   )
   ]

// process: out(senc(<'user_auth', pk(~skP.1)>, kdfPtoS(<B.1^~a.1, hash(<pk(~skS.1), 'g'^~a.1, B.1>)>)));
rule (modulo E) outsencuserauthpkskPkdfPtoSBahashpkskSgaB_0_11111111111111111111[color=#6c8040,
                                                                                 issapicrule, role='P']:
   [
   State_11111111111111111111( ~a.1, ~remote.1, ~skP.1, ~skS.1, B.1, opks.1,
                               sig.1
   )
   ]
  -->
   [
   State_111111111111111111111( ~a.1, ~remote.1, ~skP.1, ~skS.1, B.1,
                                opks.1, sig.1
   ),
   Out( senc(<'user_auth', pk(~skP.1)>,
             kdfPtoS(<B.1^~a.1, hash(<pk(~skS.1), 'g'^~a.1, B.1>)>))
   )
   ]

// process: in(userauth_answer.1);
rule (modulo E) inuserauthanswer_0_111111111111111111111[color=#6c8040, issapicrule,
                                                         role='P']:
   [
   State_111111111111111111111( ~a.1, ~remote.1, ~skP.1, ~skS.1, B.1,
                                opks.1, sig.1
   ),
   In( userauth_answer.1 )
   ]
  -->
   [
   State_1111111111111111111111( ~a.1, ~remote.1, ~skP.1, ~skS.1, B.1,
                                 opks.1, sig.1, userauth_answer.1
   )
   ]

// process: if sdec(userauth_answer.1, kdfStoP(<B.1^~a.1, hash(<pk(~skS.1), 'g'^~a.1, B.1>)>))='userauth_pk_ok'
rule (modulo E) ifsdecuserauthanswerkdfStoPBahashpkskSgaBuserauthpkok_0_1111111111111111111111[color=#6c8040,
                                                                                               issapicrule,
                                                                                               role='P']:
   [
   State_1111111111111111111111( ~a.1, ~remote.1, ~skP.1, ~skS.1, B.1,
                                 opks.1, sig.1, userauth_answer.1
   )
   ]
  --[
  Pred_Eq( sdec(userauth_answer.1,
                kdfStoP(<B.1^~a.1, hash(<pk(~skS.1), 'g'^~a.1, B.1>)>)),
           'userauth_pk_ok'
  )
  ]->
   [
   State_11111111111111111111111( ~a.1, ~remote.1, ~skP.1, ~skS.1, B.1,
                                  opks.1, sig.1, userauth_answer.1
   )
   ]

// process: if sdec(userauth_answer.1, kdfStoP(<B.1^~a.1, hash(<pk(~skS.1), 'g'^~a.1, B.1>)>))='userauth_pk_ok'
rule (modulo E) ifsdecuserauthanswerkdfStoPBahashpkskSgaBuserauthpkok_1_1111111111111111111111[color=#6c8040,
                                                                                               issapicrule,
                                                                                               role='P']:
   [
   State_1111111111111111111111( ~a.1, ~remote.1, ~skP.1, ~skS.1, B.1,
                                 opks.1, sig.1, userauth_answer.1
   )
   ]
  --[
  Pred_Not_Eq( sdec(userauth_answer.1,
                    kdfStoP(<B.1^~a.1, hash(<pk(~skS.1), 'g'^~a.1, B.1>)>)),
               'userauth_pk_ok'
  )
  ]->
   [
   State_11111111111111111111112( ~a.1, ~remote.1, ~skP.1, ~skS.1, B.1,
                                  opks.1, sig.1, userauth_answer.1
   )
   ]

// process: event AcceptP2( 'g'^~a.1, B.1, pk(~skS.1), pk(~skP.1), 'source' );
rule (modulo E) eventAcceptPgaBpkskSpkskPsource_0_11111111111111111111111[color=#6c8040,
                                                                          issapicrule, role='P']:
   [
   State_11111111111111111111111( ~a.1, ~remote.1, ~skP.1, ~skS.1, B.1,
                                  opks.1, sig.1, userauth_answer.1
   )
   ]
  --[ AcceptP2( 'g'^~a.1, B.1, pk(~skS.1), pk(~skP.1), 'source' ) ]->
   [
   State_111111111111111111111111( ~a.1, ~remote.1, ~skP.1, ~skS.1, B.1,
                                   opks.1, sig.1, userauth_answer.1
   )
   ]

// process: out(senc(<'user_answer', 'source', sign(<'source', hash(<pk(~skS.1), 'g'^~a.1, B.1>)>, ~skP.1)>, kdfPtoS(<B.1^~a.1, hash(<pk(~skS.1), 'g'^~a.1, B.1>)>)));
rule (modulo E) outsencuseranswersourcesignsourcehashpkskSgaBskPkdfPtoSBahashpkskSgaB_0_111111111111111111111111[color=#6c8040,
                                                                                                                 issapicrule,
                                                                                                                 role='P']:
   [
   State_111111111111111111111111( ~a.1, ~remote.1, ~skP.1, ~skS.1, B.1,
                                   opks.1, sig.1, userauth_answer.1
   )
   ]
  -->
   [
   State_1111111111111111111111111( ~a.1, ~remote.1, ~skP.1, ~skS.1, B.1,
                                    opks.1, sig.1, userauth_answer.1
   ),
   Out( senc(<'user_answer', 'source', 
              sign(<'source', hash(<pk(~skS.1), 'g'^~a.1, B.1>)>, ~skP.1)>,
             kdfPtoS(<B.1^~a.1, hash(<pk(~skS.1), 'g'^~a.1, B.1>)>))
   )
   ]

// process: !
rule (modulo E) p_0_1111111111111111111111111[color=#6c8040,
                                              issapicrule, role='P']:
   [
   State_1111111111111111111111111( ~a.1, ~remote.1, ~skP.1, ~skS.1, B.1,
                                    opks.1, sig.1, userauth_answer.1
   )
   ]
  -->
   [
   !Semistate_11111111111111111111111111( ~a.1, ~remote.1, ~skP.1, ~skS.1,
                                          B.1, opks.1, sig.1, userauth_answer.1
   )
   ]

// process: !
rule (modulo E) p_1_1111111111111111111111111[color=#6c8040,
                                              issapicrule, role='P']:
   [
   !Semistate_11111111111111111111111111( ~a.1, ~remote.1, ~skP.1, ~skS.1,
                                          B.1, opks.1, sig.1, userauth_answer.1
   )
   ]
  -->
   [
   State_11111111111111111111111111( ~a.1, ~remote.1, ~skP.1, ~skS.1, B.1,
                                     opks.1, sig.1, userauth_answer.1
   )
   ]

// process: in(signreq.1);
rule (modulo E) insignreq_0_11111111111111111111111111[color=#6c8040, issapicrule, role='P']:
   [
   State_11111111111111111111111111( ~a.1, ~remote.1, ~skP.1, ~skS.1, B.1,
                                     opks.1, sig.1, userauth_answer.1
   ),
   In( signreq.1 )
   ]
  -->
   [
   State_111111111111111111111111111( ~a.1, ~remote.1, ~skP.1, ~skS.1, B.1,
                                      opks.1, sig.1, signreq.1, userauth_answer.1
   )
   ]

// process: let <lvl.1, ms.1, 'sign_req'>=sdec(signreq.1, kdfStoP(<B.1^~a.1, hash(<pk(~skS.1), 'g'^~a.1, B.1>)>))
rule (modulo E) letlvlmssignreqsdecsignreqkdfStoPBahashpkskSgaB_0_111111111111111111111111111[color=#6c8040,
                                                                                              issapicrule,
                                                                                              role='P']:
   [
   State_111111111111111111111111111( ~a.1, ~remote.1, ~skP.1, ~skS.1, B.1,
                                      opks.1, sig.1, signreq.1, userauth_answer.1
   )
   ]
  -->
   [
   Let_1111111111111111111111111111( <signreq.1, 
                                      kdfStoP(<B.1^~a.1, hash(<pk(~skS.1), 'g'^~a.1, B.1>)>)>,
                                     ~a.1, ~remote.1, ~skP.1, ~skS.1, B.1, opks.1, sig.1, signreq.1,
                                     userauth_answer.1
   )
   ]

// process: let <lvl.1, ms.1, 'sign_req'>=sdec(signreq.1, kdfStoP(<B.1^~a.1, hash(<pk(~skS.1), 'g'^~a.1, B.1>)>))
rule (modulo E) letlvlmssignreqsdecsignreqkdfStoPBahashpkskSgaB_1_111111111111111111111111111[color=#6c8040,
                                                                                              no_derivcheck,
                                                                                              issapicrule,
                                                                                              role='P']:
   [
   Let_1111111111111111111111111111( <senc(x.4, x.5), x.5>, ~a.1, ~remote.1,
                                     ~skP.1, ~skS.1, B.1, opks.1, sig.1, signreq.1, userauth_answer.1
   )
   ]
  -->
   [
   Let_11111111111111111111111111101( x.4, ~a.1, ~remote.1, ~skP.1, ~skS.1,
                                      B.1, opks.1, sig.1, signreq.1, userauth_answer.1
   )
   ]

// process: let <lvl.1, ms.1, 'sign_req'>=sdec(signreq.1, kdfStoP(<B.1^~a.1, hash(<pk(~skS.1), 'g'^~a.1, B.1>)>))
rule (modulo E) letlvlmssignreqsdecsignreqkdfStoPBahashpkskSgaB_2_111111111111111111111111111[color=#6c8040,
                                                                                              issapicrule,
                                                                                              role='P']:
   [
   Let_11111111111111111111111111101( <lvl.1, ms.1, 'sign_req'>, ~a.1,
                                      ~remote.1, ~skP.1, ~skS.1, B.1, opks.1, sig.1, signreq.1,
                                      userauth_answer.1
   )
   ]
  -->
   [
   State_1111111111111111111111111111( ~a.1, ~remote.1, ~skP.1, ~skS.1, B.1,
                                       lvl.1, ms.1, opks.1, sig.1, signreq.1, userauth_answer.1
   )
   ]

// process: if lvl.1=nest('source')
rule (modulo E) iflvlnestsource_0_1111111111111111111111111111[color=#6c8040, issapicrule,
                                                               role='P']:
   [
   State_1111111111111111111111111111( ~a.1, ~remote.1, ~skP.1, ~skS.1, B.1,
                                       lvl.1, ms.1, opks.1, sig.1, signreq.1, userauth_answer.1
   )
   ]
  --[ Pred_Eq( lvl.1, nest('source') ) ]->
   [
   State_11111111111111111111111111111( ~a.1, ~remote.1, ~skP.1, ~skS.1,
                                        B.1, lvl.1, ms.1, opks.1, sig.1, signreq.1, userauth_answer.1
   )
   ]

// process: if lvl.1=nest('source')
rule (modulo E) iflvlnestsource_1_1111111111111111111111111111[color=#6c8040, issapicrule,
                                                               role='P']:
   [
   State_1111111111111111111111111111( ~a.1, ~remote.1, ~skP.1, ~skS.1, B.1,
                                       lvl.1, ms.1, opks.1, sig.1, signreq.1, userauth_answer.1
   )
   ]
  --[ Pred_Not_Eq( lvl.1, nest('source') ) ]->
   [
   State_11111111111111111111111111112( ~a.1, ~remote.1, ~skP.1, ~skS.1,
                                        B.1, lvl.1, ms.1, opks.1, sig.1, signreq.1, userauth_answer.1
   )
   ]

// process: out(senc(<sign(<lvl.1, ms.1>, ~skP.1), lvl.1, 'sign_ans'>, kdfPtoS(<B.1^~a.1, hash(<pk(~skS.1), 'g'^~a.1, B.1>)>)));
rule (modulo E) outsencsignlvlmsskPlvlsignanskdfPtoSBahashpkskSgaB_0_11111111111111111111111111111[color=#6c8040,
                                                                                                   issapicrule,
                                                                                                   role='P']:
   [
   State_11111111111111111111111111111( ~a.1, ~remote.1, ~skP.1, ~skS.1,
                                        B.1, lvl.1, ms.1, opks.1, sig.1, signreq.1, userauth_answer.1
   )
   ]
  -->
   [
   State_111111111111111111111111111111( ~a.1, ~remote.1, ~skP.1, ~skS.1,
                                         B.1, lvl.1, ms.1, opks.1, sig.1, signreq.1, userauth_answer.1
   ),
   Out( senc(<sign(<lvl.1, ms.1>, ~skP.1), lvl.1, 'sign_ans'>,
             kdfPtoS(<B.1^~a.1, hash(<pk(~skS.1), 'g'^~a.1, B.1>)>))
   )
   ]

// process: 0
rule (modulo E) p_0_111111111111111111111111111111[color=#6c8040, issapicrule, role='P']:
   [
   State_111111111111111111111111111111( ~a.1, ~remote.1, ~skP.1, ~skS.1,
                                         B.1, lvl.1, ms.1, opks.1, sig.1, signreq.1, userauth_answer.1
   )
   ]
  -->
   [ ]

// process: if lvl.1=nest(nest('source'))
rule (modulo E) iflvlnestnestsource_0_11111111111111111111111111112[color=#6c8040,
                                                                    issapicrule, role='P']:
   [
   State_11111111111111111111111111112( ~a.1, ~remote.1, ~skP.1, ~skS.1,
                                        B.1, lvl.1, ms.1, opks.1, sig.1, signreq.1, userauth_answer.1
   )
   ]
  --[ Pred_Eq( lvl.1, nest(nest('source')) ) ]->
   [
   State_111111111111111111111111111121( ~a.1, ~remote.1, ~skP.1, ~skS.1,
                                         B.1, lvl.1, ms.1, opks.1, sig.1, signreq.1, userauth_answer.1
   )
   ]

// process: if lvl.1=nest(nest('source'))
rule (modulo E) iflvlnestnestsource_1_11111111111111111111111111112[color=#6c8040,
                                                                    issapicrule, role='P']:
   [
   State_11111111111111111111111111112( ~a.1, ~remote.1, ~skP.1, ~skS.1,
                                        B.1, lvl.1, ms.1, opks.1, sig.1, signreq.1, userauth_answer.1
   )
   ]
  --[ Pred_Not_Eq( lvl.1, nest(nest('source')) ) ]->
   [
   State_111111111111111111111111111122( ~a.1, ~remote.1, ~skP.1, ~skS.1,
                                         B.1, lvl.1, ms.1, opks.1, sig.1, signreq.1, userauth_answer.1
   )
   ]

// process: out(senc(<sign(<lvl.1, ms.1>, ~skP.1), lvl.1, 'sign_ans'>, kdfPtoS(<B.1^~a.1, hash(<pk(~skS.1), 'g'^~a.1, B.1>)>)));
rule (modulo E) outsencsignlvlmsskPlvlsignanskdfPtoSBahashpkskSgaB_0_111111111111111111111111111121[color=#6c8040,
                                                                                                    issapicrule,
                                                                                                    role='P']:
   [
   State_111111111111111111111111111121( ~a.1, ~remote.1, ~skP.1, ~skS.1,
                                         B.1, lvl.1, ms.1, opks.1, sig.1, signreq.1, userauth_answer.1
   )
   ]
  -->
   [
   State_1111111111111111111111111111211( ~a.1, ~remote.1, ~skP.1, ~skS.1,
                                          B.1, lvl.1, ms.1, opks.1, sig.1, signreq.1, userauth_answer.1
   ),
   Out( senc(<sign(<lvl.1, ms.1>, ~skP.1), lvl.1, 'sign_ans'>,
             kdfPtoS(<B.1^~a.1, hash(<pk(~skS.1), 'g'^~a.1, B.1>)>))
   )
   ]

// process: 0
rule (modulo E) p_0_1111111111111111111111111111211[color=#6c8040, issapicrule, role='P']:
   [
   State_1111111111111111111111111111211( ~a.1, ~remote.1, ~skP.1, ~skS.1,
                                          B.1, lvl.1, ms.1, opks.1, sig.1, signreq.1, userauth_answer.1
   )
   ]
  -->
   [ ]

// process: if lvl.1=nest(nest(nest('source')))
rule (modulo E) iflvlnestnestnestsource_0_111111111111111111111111111122[color=#6c8040,
                                                                         issapicrule, role='P']:
   [
   State_111111111111111111111111111122( ~a.1, ~remote.1, ~skP.1, ~skS.1,
                                         B.1, lvl.1, ms.1, opks.1, sig.1, signreq.1, userauth_answer.1
   )
   ]
  --[ Pred_Eq( lvl.1, nest(nest(nest('source'))) ) ]->
   [
   State_1111111111111111111111111111221( ~a.1, ~remote.1, ~skP.1, ~skS.1,
                                          B.1, lvl.1, ms.1, opks.1, sig.1, signreq.1, userauth_answer.1
   )
   ]

// process: if lvl.1=nest(nest(nest('source')))
rule (modulo E) iflvlnestnestnestsource_1_111111111111111111111111111122[color=#6c8040,
                                                                         issapicrule, role='P']:
   [
   State_111111111111111111111111111122( ~a.1, ~remote.1, ~skP.1, ~skS.1,
                                         B.1, lvl.1, ms.1, opks.1, sig.1, signreq.1, userauth_answer.1
   )
   ]
  --[ Pred_Not_Eq( lvl.1, nest(nest(nest('source'))) ) ]->
   [
   State_1111111111111111111111111111222( ~a.1, ~remote.1, ~skP.1, ~skS.1,
                                          B.1, lvl.1, ms.1, opks.1, sig.1, signreq.1, userauth_answer.1
   )
   ]

// process: out(senc(<sign(<lvl.1, ms.1>, ~skP.1), lvl.1, 'sign_ans'>, kdfPtoS(<B.1^~a.1, hash(<pk(~skS.1), 'g'^~a.1, B.1>)>)));
rule (modulo E) outsencsignlvlmsskPlvlsignanskdfPtoSBahashpkskSgaB_0_1111111111111111111111111111221[color=#6c8040,
                                                                                                     issapicrule,
                                                                                                     role='P']:
   [
   State_1111111111111111111111111111221( ~a.1, ~remote.1, ~skP.1, ~skS.1,
                                          B.1, lvl.1, ms.1, opks.1, sig.1, signreq.1, userauth_answer.1
   )
   ]
  -->
   [
   State_11111111111111111111111111112211( ~a.1, ~remote.1, ~skP.1, ~skS.1,
                                           B.1, lvl.1, ms.1, opks.1, sig.1, signreq.1, userauth_answer.1
   ),
   Out( senc(<sign(<lvl.1, ms.1>, ~skP.1), lvl.1, 'sign_ans'>,
             kdfPtoS(<B.1^~a.1, hash(<pk(~skS.1), 'g'^~a.1, B.1>)>))
   )
   ]

// process: 0
rule (modulo E) p_0_11111111111111111111111111112211[color=#6c8040, issapicrule, role='P']:
   [
   State_11111111111111111111111111112211( ~a.1, ~remote.1, ~skP.1, ~skS.1,
                                           B.1, lvl.1, ms.1, opks.1, sig.1, signreq.1, userauth_answer.1
   )
   ]
  -->
   [ ]

// process: if lvl.1=nest(nest(nest(nest('source'))))
rule (modulo E) iflvlnestnestnestnestsource_0_1111111111111111111111111111222[color=#6c8040,
                                                                              issapicrule, role='P']:
   [
   State_1111111111111111111111111111222( ~a.1, ~remote.1, ~skP.1, ~skS.1,
                                          B.1, lvl.1, ms.1, opks.1, sig.1, signreq.1, userauth_answer.1
   )
   ]
  --[ Pred_Eq( lvl.1, nest(nest(nest(nest('source')))) ) ]->
   [
   State_11111111111111111111111111112221( ~a.1, ~remote.1, ~skP.1, ~skS.1,
                                           B.1, lvl.1, ms.1, opks.1, sig.1, signreq.1, userauth_answer.1
   )
   ]

// process: if lvl.1=nest(nest(nest(nest('source'))))
rule (modulo E) iflvlnestnestnestnestsource_1_1111111111111111111111111111222[color=#6c8040,
                                                                              issapicrule, role='P']:
   [
   State_1111111111111111111111111111222( ~a.1, ~remote.1, ~skP.1, ~skS.1,
                                          B.1, lvl.1, ms.1, opks.1, sig.1, signreq.1, userauth_answer.1
   )
   ]
  --[ Pred_Not_Eq( lvl.1, nest(nest(nest(nest('source')))) ) ]->
   [
   State_11111111111111111111111111112222( ~a.1, ~remote.1, ~skP.1, ~skS.1,
                                           B.1, lvl.1, ms.1, opks.1, sig.1, signreq.1, userauth_answer.1
   )
   ]

// process: out(senc(<sign(<lvl.1, ms.1>, ~skP.1), lvl.1, 'sign_ans'>, kdfPtoS(<B.1^~a.1, hash(<pk(~skS.1), 'g'^~a.1, B.1>)>)));
rule (modulo E) outsencsignlvlmsskPlvlsignanskdfPtoSBahashpkskSgaB_0_11111111111111111111111111112221[color=#6c8040,
                                                                                                      issapicrule,
                                                                                                      role='P']:
   [
   State_11111111111111111111111111112221( ~a.1, ~remote.1, ~skP.1, ~skS.1,
                                           B.1, lvl.1, ms.1, opks.1, sig.1, signreq.1, userauth_answer.1
   )
   ]
  -->
   [
   State_111111111111111111111111111122211( ~a.1, ~remote.1, ~skP.1, ~skS.1,
                                            B.1, lvl.1, ms.1, opks.1, sig.1, signreq.1, userauth_answer.1
   ),
   Out( senc(<sign(<lvl.1, ms.1>, ~skP.1), lvl.1, 'sign_ans'>,
             kdfPtoS(<B.1^~a.1, hash(<pk(~skS.1), 'g'^~a.1, B.1>)>))
   )
   ]

// process: 0
rule (modulo E) p_0_111111111111111111111111111122211[color=#6c8040, issapicrule, role='P']:
   [
   State_111111111111111111111111111122211( ~a.1, ~remote.1, ~skP.1, ~skS.1,
                                            B.1, lvl.1, ms.1, opks.1, sig.1, signreq.1, userauth_answer.1
   )
   ]
  -->
   [ ]

// process: if lvl.1=nest(nest(nest(nest(nest('source')))))
rule (modulo E) iflvlnestnestnestnestnestsource_0_11111111111111111111111111112222[color=#6c8040,
                                                                                   issapicrule, role='P']:
   [
   State_11111111111111111111111111112222( ~a.1, ~remote.1, ~skP.1, ~skS.1,
                                           B.1, lvl.1, ms.1, opks.1, sig.1, signreq.1, userauth_answer.1
   )
   ]
  --[ Pred_Eq( lvl.1, nest(nest(nest(nest(nest('source'))))) ) ]->
   [
   State_111111111111111111111111111122221( ~a.1, ~remote.1, ~skP.1, ~skS.1,
                                            B.1, lvl.1, ms.1, opks.1, sig.1, signreq.1, userauth_answer.1
   )
   ]

// process: if lvl.1=nest(nest(nest(nest(nest('source')))))
rule (modulo E) iflvlnestnestnestnestnestsource_1_11111111111111111111111111112222[color=#6c8040,
                                                                                   issapicrule, role='P']:
   [
   State_11111111111111111111111111112222( ~a.1, ~remote.1, ~skP.1, ~skS.1,
                                           B.1, lvl.1, ms.1, opks.1, sig.1, signreq.1, userauth_answer.1
   )
   ]
  --[ Pred_Not_Eq( lvl.1, nest(nest(nest(nest(nest('source'))))) ) ]->
   [
   State_111111111111111111111111111122222( ~a.1, ~remote.1, ~skP.1, ~skS.1,
                                            B.1, lvl.1, ms.1, opks.1, sig.1, signreq.1, userauth_answer.1
   )
   ]

// process: out(senc(<sign(<lvl.1, ms.1>, ~skP.1), lvl.1, 'sign_ans'>, kdfPtoS(<B.1^~a.1, hash(<pk(~skS.1), 'g'^~a.1, B.1>)>)));
rule (modulo E) outsencsignlvlmsskPlvlsignanskdfPtoSBahashpkskSgaB_0_111111111111111111111111111122221[color=#6c8040,
                                                                                                       issapicrule,
                                                                                                       role='P']:
   [
   State_111111111111111111111111111122221( ~a.1, ~remote.1, ~skP.1, ~skS.1,
                                            B.1, lvl.1, ms.1, opks.1, sig.1, signreq.1, userauth_answer.1
   )
   ]
  -->
   [
   State_1111111111111111111111111111222211( ~a.1, ~remote.1, ~skP.1,
                                             ~skS.1, B.1, lvl.1, ms.1, opks.1, sig.1, signreq.1,
                                             userauth_answer.1
   ),
   Out( senc(<sign(<lvl.1, ms.1>, ~skP.1), lvl.1, 'sign_ans'>,
             kdfPtoS(<B.1^~a.1, hash(<pk(~skS.1), 'g'^~a.1, B.1>)>))
   )
   ]

// process: 0
rule (modulo E) p_0_1111111111111111111111111111222211[color=#6c8040, issapicrule, role='P']:
   [
   State_1111111111111111111111111111222211( ~a.1, ~remote.1, ~skP.1,
                                             ~skS.1, B.1, lvl.1, ms.1, opks.1, sig.1, signreq.1,
                                             userauth_answer.1
   )
   ]
  -->
   [ ]

// process: 0
rule (modulo E) p_0_111111111111111111111111111122222[color=#6c8040, issapicrule, role='P']:
   [
   State_111111111111111111111111111122222( ~a.1, ~remote.1, ~skP.1, ~skS.1,
                                            B.1, lvl.1, ms.1, opks.1, sig.1, signreq.1, userauth_answer.1
   )
   ]
  -->
   [ ]

// process: 0
rule (modulo E) p_0_11111111111111111111112[color=#6c8040,
                                            issapicrule, role='P']:
   [
   State_11111111111111111111112( ~a.1, ~remote.1, ~skP.1, ~skS.1, B.1,
                                  opks.1, sig.1, userauth_answer.1
   )
   ]
  -->
   [ ]

// process: 0
rule (modulo E) p_0_111111111111111112[color=#6c8040,
                                       issapicrule, role='P']:
   [
   State_111111111111111112( ~a.1, ~remote.1, ~skP.1, ~skS.1, B.1, opks.1,
                             sig.1
   )
   ]
  -->
   [ ]

// process: 0
rule (modulo E) p_0_11111111111111112[color=#6c8040,
                                      issapicrule, role='P']:
   [
   State_11111111111111112( ~a.1, ~remote.1, ~skP.1, ~skS.1, B.1, opks.1,
                            sig.1
   )
   ]
  -->
   [ ]

// process: S(~skS.1, pk(~skS.1), pk(~skP.1), ~remote.1:channel);
rule (modulo E) SskSpkskSpkskPremotechannel_0_1111111112[color=#ffffff,
                                                         issapicrule, role='Process']:
   [ State_1111111112( ~remote.1, ~skP.1, ~skS.1 ) ]
  -->
   [ State_11111111121( ~remote.1, ~skP.1, ~skS.1 ) ]

// process: in(A.2);
rule (modulo E) inA_0_11111111121[color=#40805b,
                                  issapicrule, role='S']:
   [ State_11111111121( ~remote.1, ~skP.1, ~skS.1 ), In( A.2 ) ]
  -->
   [ State_111111111211( ~remote.1, ~skP.1, ~skS.1, A.2 ) ]

// process: new ~b.1;
rule (modulo E) newb_0_111111111211[color=#40805b,
                                    issapicrule, role='S']:
   [ State_111111111211( ~remote.1, ~skP.1, ~skS.1, A.2 ), Fr( ~b.1 ) ]
  -->
   [ State_1111111112111( ~b.1, ~remote.1, ~skP.1, ~skS.1, A.2 ) ]

// process: event Share( ~b.1 );
rule (modulo E) eventShareb_0_1111111112111[color=#40805b, issapicrule, role='S']:
   [ State_1111111112111( ~b.1, ~remote.1, ~skP.1, ~skS.1, A.2 ) ]
  --[ Share( ~b.1 ) ]->
   [ State_11111111121111( ~b.1, ~remote.1, ~skP.1, ~skS.1, A.2 ) ]

// process: event AcceptS( A.2, 'g'^~b.1, pk(~skS.1), pk(~skP.1) );
rule (modulo E) eventAcceptSAgbpkskSpkskP_0_11111111121111[color=#40805b,
                                                           issapicrule, role='S']:
   [ State_11111111121111( ~b.1, ~remote.1, ~skP.1, ~skS.1, A.2 ) ]
  --[ AcceptS( A.2, 'g'^~b.1, pk(~skS.1), pk(~skP.1) ) ]->
   [ State_111111111211111( ~b.1, ~remote.1, ~skP.1, ~skS.1, A.2 ) ]

// process: out(<sign(<'server_sign', hash(<pk(~skS.1), A.2, 'g'^~b.1>)>, ~skS.1), pk(~skS.1), 'g'^~b.1>);
rule (modulo E) outsignserversignhashpkskSAgbskSpkskSgb_0_111111111211111[color=#40805b,
                                                                          issapicrule, role='S']:
   [ State_111111111211111( ~b.1, ~remote.1, ~skP.1, ~skS.1, A.2 ) ]
  -->
   [
   State_1111111112111111( ~b.1, ~remote.1, ~skP.1, ~skS.1, A.2 ),
   Out( <sign(<'server_sign', hash(<pk(~skS.1), A.2, 'g'^~b.1>)>, ~skS.1), 
         pk(~skS.1), 'g'^~b.1>
   )
   ]

// process: in(userauth.1);
rule (modulo E) inuserauth_0_1111111112111111[color=#40805b, issapicrule, role='S']:
   [
   State_1111111112111111( ~b.1, ~remote.1, ~skP.1, ~skS.1, A.2 ),
   In( userauth.1 )
   ]
  -->
   [
   State_11111111121111111( ~b.1, ~remote.1, ~skP.1, ~skS.1, userauth.1, A.2
   )
   ]

// process: let <messa.1, messpk.1>=sdec(userauth.1, kdfPtoS(<A.2^~b.1, hash(<pk(~skS.1), A.2, 'g'^~b.1>)>))
rule (modulo E) letmessamesspksdecuserauthkdfPtoSAbhashpkskSAgb_0_11111111121111111[color=#40805b,
                                                                                    issapicrule, role='S']:
   [
   State_11111111121111111( ~b.1, ~remote.1, ~skP.1, ~skS.1, userauth.1, A.2
   )
   ]
  -->
   [
   Let_111111111211111111( <userauth.1, 
                            kdfPtoS(<A.2^~b.1, hash(<pk(~skS.1), A.2, 'g'^~b.1>)>)>,
                           ~b.1, ~remote.1, ~skP.1, ~skS.1, userauth.1, A.2
   )
   ]

// process: let <messa.1, messpk.1>=sdec(userauth.1, kdfPtoS(<A.2^~b.1, hash(<pk(~skS.1), A.2, 'g'^~b.1>)>))
rule (modulo E) letmessamesspksdecuserauthkdfPtoSAbhashpkskSAgb_1_11111111121111111[color=#40805b,
                                                                                    no_derivcheck,
                                                                                    issapicrule, role='S']:
   [
   Let_111111111211111111( <senc(x.4, x.5), x.5>, ~b.1, ~remote.1, ~skP.1,
                           ~skS.1, userauth.1, A.2
   )
   ]
  -->
   [
   Let_1111111112111111101( x.4, ~b.1, ~remote.1, ~skP.1, ~skS.1,
                            userauth.1, A.2
   )
   ]

// process: let <messa.1, messpk.1>=sdec(userauth.1, kdfPtoS(<A.2^~b.1, hash(<pk(~skS.1), A.2, 'g'^~b.1>)>))
rule (modulo E) letmessamesspksdecuserauthkdfPtoSAbhashpkskSAgb_2_11111111121111111[color=#40805b,
                                                                                    issapicrule, role='S']:
   [
   Let_1111111112111111101( <messa.1, messpk.1>, ~b.1, ~remote.1, ~skP.1,
                            ~skS.1, userauth.1, A.2
   )
   ]
  -->
   [
   State_111111111211111111( ~b.1, ~remote.1, ~skP.1, ~skS.1, messa.1,
                             messpk.1, userauth.1, A.2
   )
   ]

// process: if messa.1='user_auth'
rule (modulo E) ifmessauserauth_0_111111111211111111[color=#40805b, issapicrule, role='S']:
   [
   State_111111111211111111( ~b.1, ~remote.1, ~skP.1, ~skS.1, messa.1,
                             messpk.1, userauth.1, A.2
   )
   ]
  --[ Pred_Eq( messa.1, 'user_auth' ) ]->
   [
   State_1111111112111111111( ~b.1, ~remote.1, ~skP.1, ~skS.1, messa.1,
                              messpk.1, userauth.1, A.2
   )
   ]

// process: if messa.1='user_auth'
rule (modulo E) ifmessauserauth_1_111111111211111111[color=#40805b, issapicrule, role='S']:
   [
   State_111111111211111111( ~b.1, ~remote.1, ~skP.1, ~skS.1, messa.1,
                             messpk.1, userauth.1, A.2
   )
   ]
  --[ Pred_Not_Eq( messa.1, 'user_auth' ) ]->
   [
   State_1111111112111111112( ~b.1, ~remote.1, ~skP.1, ~skS.1, messa.1,
                              messpk.1, userauth.1, A.2
   )
   ]

// process: if messpk.1=pk(~skP.1)
rule (modulo E) ifmesspkpkskP_0_1111111112111111111[color=#40805b, issapicrule, role='S']:
   [
   State_1111111112111111111( ~b.1, ~remote.1, ~skP.1, ~skS.1, messa.1,
                              messpk.1, userauth.1, A.2
   )
   ]
  --[ Pred_Eq( messpk.1, pk(~skP.1) ) ]->
   [
   State_11111111121111111111( ~b.1, ~remote.1, ~skP.1, ~skS.1, messa.1,
                               messpk.1, userauth.1, A.2
   )
   ]

// process: if messpk.1=pk(~skP.1)
rule (modulo E) ifmesspkpkskP_1_1111111112111111111[color=#40805b, issapicrule, role='S']:
   [
   State_1111111112111111111( ~b.1, ~remote.1, ~skP.1, ~skS.1, messa.1,
                              messpk.1, userauth.1, A.2
   )
   ]
  --[ Pred_Not_Eq( messpk.1, pk(~skP.1) ) ]->
   [
   State_11111111121111111112( ~b.1, ~remote.1, ~skP.1, ~skS.1, messa.1,
                               messpk.1, userauth.1, A.2
   )
   ]

// process: out(senc('userauth_pk_ok', kdfStoP(<A.2^~b.1, hash(<pk(~skS.1), A.2, 'g'^~b.1>)>)));
rule (modulo E) outsencuserauthpkokkdfStoPAbhashpkskSAgb_0_11111111121111111111[color=#40805b,
                                                                                issapicrule, role='S']:
   [
   State_11111111121111111111( ~b.1, ~remote.1, ~skP.1, ~skS.1, messa.1,
                               messpk.1, userauth.1, A.2
   )
   ]
  -->
   [
   State_111111111211111111111( ~b.1, ~remote.1, ~skP.1, ~skS.1, messa.1,
                                messpk.1, userauth.1, A.2
   ),
   Out( senc('userauth_pk_ok',
             kdfStoP(<A.2^~b.1, hash(<pk(~skS.1), A.2, 'g'^~b.1>)>))
   )
   ]

// process: in(signans.1);
rule (modulo E) insignans_0_111111111211111111111[color=#40805b, issapicrule, role='S']:
   [
   State_111111111211111111111( ~b.1, ~remote.1, ~skP.1, ~skS.1, messa.1,
                                messpk.1, userauth.1, A.2
   ),
   In( signans.1 )
   ]
  -->
   [
   State_1111111112111111111111( ~b.1, ~remote.1, ~skP.1, ~skS.1, messa.1,
                                 messpk.1, signans.1, userauth.1, A.2
   )
   ]

// process: let <'user_answer', nestlvl.1, sig2.2>=sdec(signans.1, kdfPtoS(<A.2^~b.1, hash(<pk(~skS.1), A.2, 'g'^~b.1>)>))
rule (modulo E) letuseranswernestlvlsigsdecsignanskdfPtoSAbhashpkskSAgb_0_1111111112111111111111[color=#40805b,
                                                                                                 issapicrule,
                                                                                                 role='S']:
   [
   State_1111111112111111111111( ~b.1, ~remote.1, ~skP.1, ~skS.1, messa.1,
                                 messpk.1, signans.1, userauth.1, A.2
   )
   ]
  -->
   [
   Let_11111111121111111111111( <signans.1, 
                                 kdfPtoS(<A.2^~b.1, hash(<pk(~skS.1), A.2, 'g'^~b.1>)>)>,
                                ~b.1, ~remote.1, ~skP.1, ~skS.1, messa.1, messpk.1, signans.1,
                                userauth.1, A.2
   )
   ]

// process: let <'user_answer', nestlvl.1, sig2.2>=sdec(signans.1, kdfPtoS(<A.2^~b.1, hash(<pk(~skS.1), A.2, 'g'^~b.1>)>))
rule (modulo E) letuseranswernestlvlsigsdecsignanskdfPtoSAbhashpkskSAgb_1_1111111112111111111111[color=#40805b,
                                                                                                 no_derivcheck,
                                                                                                 issapicrule,
                                                                                                 role='S']:
   [
   Let_11111111121111111111111( <senc(x.4, x.5), x.5>, ~b.1, ~remote.1,
                                ~skP.1, ~skS.1, messa.1, messpk.1, signans.1, userauth.1, A.2
   )
   ]
  -->
   [
   Let_111111111211111111111101( x.4, ~b.1, ~remote.1, ~skP.1, ~skS.1,
                                 messa.1, messpk.1, signans.1, userauth.1, A.2
   )
   ]

// process: let <'user_answer', nestlvl.1, sig2.2>=sdec(signans.1, kdfPtoS(<A.2^~b.1, hash(<pk(~skS.1), A.2, 'g'^~b.1>)>))
rule (modulo E) letuseranswernestlvlsigsdecsignanskdfPtoSAbhashpkskSAgb_2_1111111112111111111111[color=#40805b,
                                                                                                 issapicrule,
                                                                                                 role='S']:
   [
   Let_111111111211111111111101( <'user_answer', nestlvl.1, sig2.2>, ~b.1,
                                 ~remote.1, ~skP.1, ~skS.1, messa.1, messpk.1, signans.1, userauth.1, A.2
   )
   ]
  -->
   [
   State_11111111121111111111111( ~b.1, ~remote.1, ~skP.1, ~skS.1, messa.1,
                                  messpk.1, nestlvl.1, signans.1, userauth.1, A.2, sig2.2
   )
   ]

// process: event AcceptS2TT( A.2, 'g'^~b.1, pk(~skS.1), pk(~skP.1), sig2.2, hash(<pk(~skS.1), A.2, 'g'^~b.1>) );
rule (modulo E) eventAcceptSTTAgbpkskSpkskPsighashpkskSAgb_0_11111111121111111111111[color=#40805b,
                                                                                     issapicrule, role='S']:
   [
   State_11111111121111111111111( ~b.1, ~remote.1, ~skP.1, ~skS.1, messa.1,
                                  messpk.1, nestlvl.1, signans.1, userauth.1, A.2, sig2.2
   )
   ]
  --[
  AcceptS2TT( A.2, 'g'^~b.1, pk(~skS.1), pk(~skP.1), sig2.2,
              hash(<pk(~skS.1), A.2, 'g'^~b.1>)
  )
  ]->
   [
   State_111111111211111111111111( ~b.1, ~remote.1, ~skP.1, ~skS.1, messa.1,
                                   messpk.1, nestlvl.1, signans.1, userauth.1, A.2, sig2.2
   )
   ]

// process: if verify(sig2.2, <nestlvl.1, hash(<pk(~skS.1), A.2, 'g'^~b.1>)>, pk(~skP.1))=true
rule (modulo E) ifverifysignestlvlhashpkskSAgbpkskPtrue_0_111111111211111111111111[color=#40805b,
                                                                                   issapicrule, role='S']:
   [
   State_111111111211111111111111( ~b.1, ~remote.1, ~skP.1, ~skS.1, messa.1,
                                   messpk.1, nestlvl.1, signans.1, userauth.1, A.2, sig2.2
   )
   ]
  --[
  Pred_Eq( verify(sig2.2, <nestlvl.1, hash(<pk(~skS.1), A.2, 'g'^~b.1>)>,
                  pk(~skP.1)),
           true
  )
  ]->
   [
   State_1111111112111111111111111( ~b.1, ~remote.1, ~skP.1, ~skS.1,
                                    messa.1, messpk.1, nestlvl.1, signans.1, userauth.1, A.2, sig2.2
   )
   ]

// process: if verify(sig2.2, <nestlvl.1, hash(<pk(~skS.1), A.2, 'g'^~b.1>)>, pk(~skP.1))=true
rule (modulo E) ifverifysignestlvlhashpkskSAgbpkskPtrue_1_111111111211111111111111[color=#40805b,
                                                                                   issapicrule, role='S']:
   [
   State_111111111211111111111111( ~b.1, ~remote.1, ~skP.1, ~skS.1, messa.1,
                                   messpk.1, nestlvl.1, signans.1, userauth.1, A.2, sig2.2
   )
   ]
  --[
  Pred_Not_Eq( verify(sig2.2,
                      <nestlvl.1, hash(<pk(~skS.1), A.2, 'g'^~b.1>)>, pk(~skP.1)),
               true
  )
  ]->
   [
   State_1111111112111111111111112( ~b.1, ~remote.1, ~skP.1, ~skS.1,
                                    messa.1, messpk.1, nestlvl.1, signans.1, userauth.1, A.2, sig2.2
   )
   ]

// process: event AcceptS2( A.2, 'g'^~b.1, pk(~skS.1), pk(~skP.1), nestlvl.1 );
rule (modulo E) eventAcceptSAgbpkskSpkskPnestlvl_0_1111111112111111111111111[color=#40805b,
                                                                             issapicrule, role='S']:
   [
   State_1111111112111111111111111( ~b.1, ~remote.1, ~skP.1, ~skS.1,
                                    messa.1, messpk.1, nestlvl.1, signans.1, userauth.1, A.2, sig2.2
   )
   ]
  --[ AcceptS2( A.2, 'g'^~b.1, pk(~skS.1), pk(~skP.1), nestlvl.1 ) ]->
   [
   State_11111111121111111111111111( ~b.1, ~remote.1, ~skP.1, ~skS.1,
                                     messa.1, messpk.1, nestlvl.1, signans.1, userauth.1, A.2, sig2.2
   )
   ]

// process: event KeyS2( A.2^~b.1 );
rule (modulo E) eventKeySAb_0_11111111121111111111111111[color=#40805b, issapicrule,
                                                         role='S']:
   [
   State_11111111121111111111111111( ~b.1, ~remote.1, ~skP.1, ~skS.1,
                                     messa.1, messpk.1, nestlvl.1, signans.1, userauth.1, A.2, sig2.2
   )
   ]
  --[ KeyS2( A.2^~b.1 ) ]->
   [
   State_111111111211111111111111111( ~b.1, ~remote.1, ~skP.1, ~skS.1,
                                      messa.1, messpk.1, nestlvl.1, signans.1, userauth.1, A.2, sig2.2
   )
   ]

// process: out(~remote.1:channel,<pk(~skP.1), ~b.1, A.2>);
rule (modulo E) outremotechannelpkskPbA_0_111111111211111111111111111[color=#40805b,
                                                                      issapicrule, role='S']:
   [
   State_111111111211111111111111111( ~b.1, ~remote.1, ~skP.1, ~skS.1,
                                      messa.1, messpk.1, nestlvl.1, signans.1, userauth.1, A.2, sig2.2
   )
   ]
  -->
   [
   Message( ~remote.1, <pk(~skP.1), ~b.1, A.2> ),
   Semistate_1111111112111111111111111111( ~b.1, ~remote.1, ~skP.1, ~skS.1,
                                           messa.1, messpk.1, nestlvl.1, signans.1, userauth.1, A.2, sig2.2
   )
   ]

// process: out(~remote.1:channel,<pk(~skP.1), ~b.1, A.2>);
rule (modulo E) outremotechannelpkskPbA_1_111111111211111111111111111[color=#40805b,
                                                                      issapicrule, role='S']:
   [
   Semistate_1111111112111111111111111111( ~b.1, ~remote.1, ~skP.1, ~skS.1,
                                           messa.1, messpk.1, nestlvl.1, signans.1, userauth.1, A.2, sig2.2
   ),
   Ack( ~remote.1, <pk(~skP.1), ~b.1, A.2> )
   ]
  -->
   [
   State_1111111112111111111111111111( ~b.1, ~remote.1, ~skP.1, ~skS.1,
                                       messa.1, messpk.1, nestlvl.1, signans.1, userauth.1, A.2, sig2.2
   )
   ]

// process: 0
rule (modulo E) p_0_1111111112111111111111111111[color=#40805b, issapicrule, role='S']:
   [
   State_1111111112111111111111111111( ~b.1, ~remote.1, ~skP.1, ~skS.1,
                                       messa.1, messpk.1, nestlvl.1, signans.1, userauth.1, A.2, sig2.2
   )
   ]
  -->
   [ ]

// process: 0
rule (modulo E) p_0_1111111112111111111111112[color=#40805b,
                                              issapicrule, role='S']:
   [
   State_1111111112111111111111112( ~b.1, ~remote.1, ~skP.1, ~skS.1,
                                    messa.1, messpk.1, nestlvl.1, signans.1, userauth.1, A.2, sig2.2
   )
   ]
  -->
   [ ]

// process: 0
rule (modulo E) p_0_11111111121111111112[color=#40805b,
                                         issapicrule, role='S']:
   [
   State_11111111121111111112( ~b.1, ~remote.1, ~skP.1, ~skS.1, messa.1,
                               messpk.1, userauth.1, A.2
   )
   ]
  -->
   [ ]

// process: 0
rule (modulo E) p_0_1111111112111111112[color=#40805b,
                                        issapicrule, role='S']:
   [
   State_1111111112111111112( ~b.1, ~remote.1, ~skP.1, ~skS.1, messa.1,
                              messpk.1, userauth.1, A.2
   )
   ]
  -->
   [ ]

// process: remoteP(pk(~skS.1), ~remote.1:channel);
rule (modulo E) remotePpkskSremotechannel_0_111111112[color=#ffffff,
                                                      issapicrule, role='Process']:
   [ State_111111112( ~remote.1, ~skP.1, ~skS.1 ) ]
  -->
   [ State_1111111121( ~remote.1, ~skP.1, ~skS.1 ) ]

// process: in(~remote.1:channel,<pkP.1, ~b2.1, A2.1>);
rule (modulo E) inremotechannelpkPbA_0_1111111121[color=#598040,
                                                  issapicrule, role='remoteP']:
   [
   State_1111111121( ~remote.1, ~skP.1, ~skS.1 ), Message( ~remote.1, x.2 )
   ]
  -->
   [
   Let_11111111211( x.2, ~remote.1, ~skP.1, ~skS.1 ), Ack( ~remote.1, x.2 )
   ]

// process: in(~remote.1:channel,<pkP.1, ~b2.1, A2.1>);
rule (modulo E) inremotechannelpkPbA_1_1111111121[color=#598040,
                                                  issapicrule, role='remoteP']:
   [ Let_11111111211( <pkP.1, ~b2.1, A2.1>, ~remote.1, ~skP.1, ~skS.1 ) ]
  -->
   [ State_11111111211( ~b2.1, ~remote.1, ~skP.1, ~skS.1, A2.1, pkP.1 ) ]

// process: new ~aR.1;
rule (modulo E) newaR_0_11111111211[color=#598040,
                                    issapicrule, role='remoteP']:
   [
   State_11111111211( ~b2.1, ~remote.1, ~skP.1, ~skS.1, A2.1, pkP.1 ),
   Fr( ~aR.1 )
   ]
  -->
   [
   State_111111112111( ~aR.1, ~b2.1, ~remote.1, ~skP.1, ~skS.1, A2.1, pkP.1
   )
   ]

// process: event Share( ~aR.1 );
rule (modulo E) eventShareaR_0_111111112111[color=#598040, issapicrule, role='remoteP']:
   [
   State_111111112111( ~aR.1, ~b2.1, ~remote.1, ~skP.1, ~skS.1, A2.1, pkP.1
   )
   ]
  --[ Share( ~aR.1 ) ]->
   [
   State_1111111121111( ~aR.1, ~b2.1, ~remote.1, ~skP.1, ~skS.1, A2.1, pkP.1
   )
   ]

// process: event Honnest( 'g'^~aR.1 );
rule (modulo E) eventHonnestgaR_0_1111111121111[color=#598040, issapicrule,
                                                role='remoteP']:
   [
   State_1111111121111( ~aR.1, ~b2.1, ~remote.1, ~skP.1, ~skS.1, A2.1, pkP.1
   )
   ]
  --[ Honnest( 'g'^~aR.1 ) ]->
   [
   State_11111111211111( ~aR.1, ~b2.1, ~remote.1, ~skP.1, ~skS.1, A2.1,
                         pkP.1
   )
   ]

// process: out('g'^~aR.1);
rule (modulo E) outgaR_0_11111111211111[color=#598040, issapicrule, role='remoteP']:
   [
   State_11111111211111( ~aR.1, ~b2.1, ~remote.1, ~skP.1, ~skS.1, A2.1,
                         pkP.1
   )
   ]
  -->
   [
   State_111111112111111( ~aR.1, ~b2.1, ~remote.1, ~skP.1, ~skS.1, A2.1,
                          pkP.1
   ),
   Out( 'g'^~aR.1 )
   ]

// process: in(<sig.3, opks.2, B.3>);
rule (modulo E) insigopksB_0_111111112111111[color=#598040, issapicrule,
                                             role='remoteP']:
   [
   State_111111112111111( ~aR.1, ~b2.1, ~remote.1, ~skP.1, ~skS.1, A2.1,
                          pkP.1
   ),
   In( <sig.3, opks.2, B.3> )
   ]
  -->
   [
   State_1111111121111111( ~aR.1, ~b2.1, ~remote.1, ~skP.1, ~skS.1, A2.1,
                           pkP.1, opks.2, B.3, sig.3
   )
   ]

// process: if pk(~skS.1)=opks.2
rule (modulo E) ifpkskSopks_0_1111111121111111[color=#598040, issapicrule, role='remoteP']:
   [
   State_1111111121111111( ~aR.1, ~b2.1, ~remote.1, ~skP.1, ~skS.1, A2.1,
                           pkP.1, opks.2, B.3, sig.3
   )
   ]
  --[ Pred_Eq( pk(~skS.1), opks.2 ) ]->
   [
   State_11111111211111111( ~aR.1, ~b2.1, ~remote.1, ~skP.1, ~skS.1, A2.1,
                            pkP.1, opks.2, B.3, sig.3
   )
   ]

// process: if pk(~skS.1)=opks.2
rule (modulo E) ifpkskSopks_1_1111111121111111[color=#598040, issapicrule, role='remoteP']:
   [
   State_1111111121111111( ~aR.1, ~b2.1, ~remote.1, ~skP.1, ~skS.1, A2.1,
                           pkP.1, opks.2, B.3, sig.3
   )
   ]
  --[ Pred_Not_Eq( pk(~skS.1), opks.2 ) ]->
   [
   State_11111111211111112( ~aR.1, ~b2.1, ~remote.1, ~skP.1, ~skS.1, A2.1,
                            pkP.1, opks.2, B.3, sig.3
   )
   ]

// process: if verify(sig.3, <'server_sign', hash(<pk(~skS.1), 'g'^~aR.1, B.3>)>, pk(~skS.1))=true
rule (modulo E) ifverifysigserversignhashpkskSgaRBpkskStrue_0_11111111211111111[color=#598040,
                                                                                issapicrule, role='remoteP']:
   [
   State_11111111211111111( ~aR.1, ~b2.1, ~remote.1, ~skP.1, ~skS.1, A2.1,
                            pkP.1, opks.2, B.3, sig.3
   )
   ]
  --[
  Pred_Eq( verify(sig.3,
                  <'server_sign', hash(<pk(~skS.1), 'g'^~aR.1, B.3>)>, pk(~skS.1)),
           true
  )
  ]->
   [
   State_111111112111111111( ~aR.1, ~b2.1, ~remote.1, ~skP.1, ~skS.1, A2.1,
                             pkP.1, opks.2, B.3, sig.3
   )
   ]

// process: if verify(sig.3, <'server_sign', hash(<pk(~skS.1), 'g'^~aR.1, B.3>)>, pk(~skS.1))=true
rule (modulo E) ifverifysigserversignhashpkskSgaRBpkskStrue_1_11111111211111111[color=#598040,
                                                                                issapicrule, role='remoteP']:
   [
   State_11111111211111111( ~aR.1, ~b2.1, ~remote.1, ~skP.1, ~skS.1, A2.1,
                            pkP.1, opks.2, B.3, sig.3
   )
   ]
  --[
  Pred_Not_Eq( verify(sig.3,
                      <'server_sign', hash(<pk(~skS.1), 'g'^~aR.1, B.3>)>, pk(~skS.1)),
               true
  )
  ]->
   [
   State_111111112111111112( ~aR.1, ~b2.1, ~remote.1, ~skP.1, ~skS.1, A2.1,
                             pkP.1, opks.2, B.3, sig.3
   )
   ]

// process: event AcceptP( 'g'^~aR.1, B.3, pk(~skS.1), pkP.1, nest('source') );
rule (modulo E) eventAcceptPgaRBpkskSpkPnestsource_0_111111112111111111[color=#598040,
                                                                        issapicrule, role='remoteP']:
   [
   State_111111112111111111( ~aR.1, ~b2.1, ~remote.1, ~skP.1, ~skS.1, A2.1,
                             pkP.1, opks.2, B.3, sig.3
   )
   ]
  --[ AcceptP( 'g'^~aR.1, B.3, pk(~skS.1), pkP.1, nest('source') ) ]->
   [
   State_1111111121111111111( ~aR.1, ~b2.1, ~remote.1, ~skP.1, ~skS.1, A2.1,
                              pkP.1, opks.2, B.3, sig.3
   )
   ]

// process: event KeyP( B.3^~aR.1 );
rule (modulo E) eventKeyPBaR_0_1111111121111111111[color=#598040, issapicrule,
                                                   role='remoteP']:
   [
   State_1111111121111111111( ~aR.1, ~b2.1, ~remote.1, ~skP.1, ~skS.1, A2.1,
                              pkP.1, opks.2, B.3, sig.3
   )
   ]
  --[ KeyP( B.3^~aR.1 ) ]->
   [
   State_11111111211111111111( ~aR.1, ~b2.1, ~remote.1, ~skP.1, ~skS.1,
                               A2.1, pkP.1, opks.2, B.3, sig.3
   )
   ]

// process: out(senc(<'user_auth', pkP.1>, kdfPtoS(<B.3^~aR.1, hash(<pk(~skS.1), 'g'^~aR.1, B.3>)>)));
rule (modulo E) outsencuserauthpkPkdfPtoSBaRhashpkskSgaRB_0_11111111211111111111[color=#598040,
                                                                                 issapicrule, role='remoteP']:
   [
   State_11111111211111111111( ~aR.1, ~b2.1, ~remote.1, ~skP.1, ~skS.1,
                               A2.1, pkP.1, opks.2, B.3, sig.3
   )
   ]
  -->
   [
   State_111111112111111111111( ~aR.1, ~b2.1, ~remote.1, ~skP.1, ~skS.1,
                                A2.1, pkP.1, opks.2, B.3, sig.3
   ),
   Out( senc(<'user_auth', pkP.1>,
             kdfPtoS(<B.3^~aR.1, hash(<pk(~skS.1), 'g'^~aR.1, B.3>)>))
   )
   ]

// process: in(userauth_answer.2);
rule (modulo E) inuserauthanswer_0_111111112111111111111[color=#598040, issapicrule,
                                                         role='remoteP']:
   [
   State_111111112111111111111( ~aR.1, ~b2.1, ~remote.1, ~skP.1, ~skS.1,
                                A2.1, pkP.1, opks.2, B.3, sig.3
   ),
   In( userauth_answer.2 )
   ]
  -->
   [
   State_1111111121111111111111( ~aR.1, ~b2.1, ~remote.1, ~skP.1, ~skS.1,
                                 A2.1, pkP.1, opks.2, userauth_answer.2, B.3, sig.3
   )
   ]

// process: if sdec(userauth_answer.2, kdfStoP(<B.3^~aR.1, hash(<pk(~skS.1), 'g'^~aR.1, B.3>)>))='userauth_pk_ok'
rule (modulo E) ifsdecuserauthanswerkdfStoPBaRhashpkskSgaRBuserauthpkok_0_1111111121111111111111[color=#598040,
                                                                                                 issapicrule,
                                                                                                 role='remoteP']:
   [
   State_1111111121111111111111( ~aR.1, ~b2.1, ~remote.1, ~skP.1, ~skS.1,
                                 A2.1, pkP.1, opks.2, userauth_answer.2, B.3, sig.3
   )
   ]
  --[
  Pred_Eq( sdec(userauth_answer.2,
                kdfStoP(<B.3^~aR.1, hash(<pk(~skS.1), 'g'^~aR.1, B.3>)>)),
           'userauth_pk_ok'
  )
  ]->
   [
   State_11111111211111111111111( ~aR.1, ~b2.1, ~remote.1, ~skP.1, ~skS.1,
                                  A2.1, pkP.1, opks.2, userauth_answer.2, B.3, sig.3
   )
   ]

// process: if sdec(userauth_answer.2, kdfStoP(<B.3^~aR.1, hash(<pk(~skS.1), 'g'^~aR.1, B.3>)>))='userauth_pk_ok'
rule (modulo E) ifsdecuserauthanswerkdfStoPBaRhashpkskSgaRBuserauthpkok_1_1111111121111111111111[color=#598040,
                                                                                                 issapicrule,
                                                                                                 role='remoteP']:
   [
   State_1111111121111111111111( ~aR.1, ~b2.1, ~remote.1, ~skP.1, ~skS.1,
                                 A2.1, pkP.1, opks.2, userauth_answer.2, B.3, sig.3
   )
   ]
  --[
  Pred_Not_Eq( sdec(userauth_answer.2,
                    kdfStoP(<B.3^~aR.1, hash(<pk(~skS.1), 'g'^~aR.1, B.3>)>)),
               'userauth_pk_ok'
  )
  ]->
   [
   State_11111111211111111111112( ~aR.1, ~b2.1, ~remote.1, ~skP.1, ~skS.1,
                                  A2.1, pkP.1, opks.2, userauth_answer.2, B.3, sig.3
   )
   ]

// process: out(senc(<nest('source'), hash(<pk(~skS.1), 'g'^~aR.1, B.3>), 'sign_req'>, kdfStoP(<A2.1^~b2.1, hash(<pk(~skS.1), A2.1, 'g'^~b2.1>)>)));
rule (modulo E) outsencnestsourcehashpkskSgaRBsignreqkdfStoPAbhashpkskSAgb_0_11111111211111111111111[color=#598040,
                                                                                                     issapicrule,
                                                                                                     role='remoteP']:
   [
   State_11111111211111111111111( ~aR.1, ~b2.1, ~remote.1, ~skP.1, ~skS.1,
                                  A2.1, pkP.1, opks.2, userauth_answer.2, B.3, sig.3
   )
   ]
  -->
   [
   State_111111112111111111111111( ~aR.1, ~b2.1, ~remote.1, ~skP.1, ~skS.1,
                                   A2.1, pkP.1, opks.2, userauth_answer.2, B.3, sig.3
   ),
   Out( senc(<nest('source'), hash(<pk(~skS.1), 'g'^~aR.1, B.3>), 'sign_req'
             >,
             kdfStoP(<A2.1^~b2.1, hash(<pk(~skS.1), A2.1, 'g'^~b2.1>)>))
   )
   ]

// process: in(signans.2);
rule (modulo E) insignans_0_111111112111111111111111[color=#598040, issapicrule, role='remoteP']:
   [
   State_111111112111111111111111( ~aR.1, ~b2.1, ~remote.1, ~skP.1, ~skS.1,
                                   A2.1, pkP.1, opks.2, userauth_answer.2, B.3, sig.3
   ),
   In( signans.2 )
   ]
  -->
   [
   State_1111111121111111111111111( ~aR.1, ~b2.1, ~remote.1, ~skP.1, ~skS.1,
                                    A2.1, pkP.1, opks.2, signans.2, userauth_answer.2, B.3, sig.3
   )
   ]

// process: let <sig2.3, lvlf.1, 'sign_ans'>=sdec(signans.2, kdfPtoS(<A2.1^~b2.1, hash(<pk(~skS.1), A2.1, 'g'^~b2.1>)>))
rule (modulo E) letsiglvlfsignanssdecsignanskdfPtoSAbhashpkskSAgb_0_1111111121111111111111111[color=#598040,
                                                                                              issapicrule,
                                                                                              role='remoteP']:
   [
   State_1111111121111111111111111( ~aR.1, ~b2.1, ~remote.1, ~skP.1, ~skS.1,
                                    A2.1, pkP.1, opks.2, signans.2, userauth_answer.2, B.3, sig.3
   )
   ]
  -->
   [
   Let_11111111211111111111111111( <signans.2, 
                                    kdfPtoS(<A2.1^~b2.1, hash(<pk(~skS.1), A2.1, 'g'^~b2.1>)>)>,
                                   ~aR.1, ~b2.1, ~remote.1, ~skP.1, ~skS.1, A2.1, pkP.1, opks.2, signans.2,
                                   userauth_answer.2, B.3, sig.3
   )
   ]

// process: let <sig2.3, lvlf.1, 'sign_ans'>=sdec(signans.2, kdfPtoS(<A2.1^~b2.1, hash(<pk(~skS.1), A2.1, 'g'^~b2.1>)>))
rule (modulo E) letsiglvlfsignanssdecsignanskdfPtoSAbhashpkskSAgb_1_1111111121111111111111111[color=#598040,
                                                                                              no_derivcheck,
                                                                                              issapicrule,
                                                                                              role='remoteP']:
   [
   Let_11111111211111111111111111( <senc(x.4, x.5), x.5>, ~aR.1, ~b2.1,
                                   ~remote.1, ~skP.1, ~skS.1, A2.1, pkP.1, opks.2, signans.2,
                                   userauth_answer.2, B.3, sig.3
   )
   ]
  -->
   [
   Let_111111112111111111111111101( x.4, ~aR.1, ~b2.1, ~remote.1, ~skP.1,
                                    ~skS.1, A2.1, pkP.1, opks.2, signans.2, userauth_answer.2, B.3, sig.3
   )
   ]

// process: let <sig2.3, lvlf.1, 'sign_ans'>=sdec(signans.2, kdfPtoS(<A2.1^~b2.1, hash(<pk(~skS.1), A2.1, 'g'^~b2.1>)>))
rule (modulo E) letsiglvlfsignanssdecsignanskdfPtoSAbhashpkskSAgb_2_1111111121111111111111111[color=#598040,
                                                                                              issapicrule,
                                                                                              role='remoteP']:
   [
   Let_111111112111111111111111101( <sig2.3, lvlf.1, 'sign_ans'>, ~aR.1,
                                    ~b2.1, ~remote.1, ~skP.1, ~skS.1, A2.1, pkP.1, opks.2, signans.2,
                                    userauth_answer.2, B.3, sig.3
   )
   ]
  -->
   [
   State_11111111211111111111111111( ~aR.1, ~b2.1, ~remote.1, ~skP.1,
                                     ~skS.1, A2.1, lvlf.1, pkP.1, opks.2, signans.2, userauth_answer.2, B.3,
                                     sig.3, sig2.3
   )
   ]

// process: if verify(sig2.3, <lvlf.1, hash(<pk(~skS.1), 'g'^~aR.1, B.3>)>, pkP.1)=true
rule (modulo E) ifverifysiglvlfhashpkskSgaRBpkPtrue_0_11111111211111111111111111[color=#598040,
                                                                                 issapicrule, role='remoteP']:
   [
   State_11111111211111111111111111( ~aR.1, ~b2.1, ~remote.1, ~skP.1,
                                     ~skS.1, A2.1, lvlf.1, pkP.1, opks.2, signans.2, userauth_answer.2, B.3,
                                     sig.3, sig2.3
   )
   ]
  --[
  Pred_Eq( verify(sig2.3, <lvlf.1, hash(<pk(~skS.1), 'g'^~aR.1, B.3>)>,
                  pkP.1),
           true
  )
  ]->
   [
   State_111111112111111111111111111( ~aR.1, ~b2.1, ~remote.1, ~skP.1,
                                      ~skS.1, A2.1, lvlf.1, pkP.1, opks.2, signans.2, userauth_answer.2, B.3,
                                      sig.3, sig2.3
   )
   ]

// process: if verify(sig2.3, <lvlf.1, hash(<pk(~skS.1), 'g'^~aR.1, B.3>)>, pkP.1)=true
rule (modulo E) ifverifysiglvlfhashpkskSgaRBpkPtrue_1_11111111211111111111111111[color=#598040,
                                                                                 issapicrule, role='remoteP']:
   [
   State_11111111211111111111111111( ~aR.1, ~b2.1, ~remote.1, ~skP.1,
                                     ~skS.1, A2.1, lvlf.1, pkP.1, opks.2, signans.2, userauth_answer.2, B.3,
                                     sig.3, sig2.3
   )
   ]
  --[
  Pred_Not_Eq( verify(sig2.3, <lvlf.1, hash(<pk(~skS.1), 'g'^~aR.1, B.3>)>,
                      pkP.1),
               true
  )
  ]->
   [
   State_111111112111111111111111112( ~aR.1, ~b2.1, ~remote.1, ~skP.1,
                                      ~skS.1, A2.1, lvlf.1, pkP.1, opks.2, signans.2, userauth_answer.2, B.3,
                                      sig.3, sig2.3
   )
   ]

// process: event AcceptP2( 'g'^~aR.1, B.3, pk(~skS.1), pkP.1, lvlf.1 );
rule (modulo E) eventAcceptPgaRBpkskSpkPlvlf_0_111111112111111111111111111[color=#598040,
                                                                           issapicrule, role='remoteP']:
   [
   State_111111112111111111111111111( ~aR.1, ~b2.1, ~remote.1, ~skP.1,
                                      ~skS.1, A2.1, lvlf.1, pkP.1, opks.2, signans.2, userauth_answer.2, B.3,
                                      sig.3, sig2.3
   )
   ]
  --[ AcceptP2( 'g'^~aR.1, B.3, pk(~skS.1), pkP.1, lvlf.1 ) ]->
   [
   State_1111111121111111111111111111( ~aR.1, ~b2.1, ~remote.1, ~skP.1,
                                       ~skS.1, A2.1, lvlf.1, pkP.1, opks.2, signans.2, userauth_answer.2, B.3,
                                       sig.3, sig2.3
   )
   ]

// process: out(senc(<'user_answer', lvlf.1, sig2.3>, kdfPtoS(<B.3^~aR.1, hash(<pk(~skS.1), 'g'^~aR.1, B.3>)>)));
rule (modulo E) outsencuseranswerlvlfsigkdfPtoSBaRhashpkskSgaRB_0_1111111121111111111111111111[color=#598040,
                                                                                               issapicrule,
                                                                                               role='remoteP']:
   [
   State_1111111121111111111111111111( ~aR.1, ~b2.1, ~remote.1, ~skP.1,
                                       ~skS.1, A2.1, lvlf.1, pkP.1, opks.2, signans.2, userauth_answer.2, B.3,
                                       sig.3, sig2.3
   )
   ]
  -->
   [
   State_11111111211111111111111111111( ~aR.1, ~b2.1, ~remote.1, ~skP.1,
                                        ~skS.1, A2.1, lvlf.1, pkP.1, opks.2, signans.2, userauth_answer.2,
                                        B.3, sig.3, sig2.3
   ),
   Out( senc(<'user_answer', lvlf.1, sig2.3>,
             kdfPtoS(<B.3^~aR.1, hash(<pk(~skS.1), 'g'^~aR.1, B.3>)>))
   )
   ]

// process: !
rule (modulo E) p_0_11111111211111111111111111111[color=#598040, issapicrule, role='remoteP']:
   [
   State_11111111211111111111111111111( ~aR.1, ~b2.1, ~remote.1, ~skP.1,
                                        ~skS.1, A2.1, lvlf.1, pkP.1, opks.2, signans.2, userauth_answer.2,
                                        B.3, sig.3, sig2.3
   )
   ]
  -->
   [
   !Semistate_111111112111111111111111111111( ~aR.1, ~b2.1, ~remote.1,
                                              ~skP.1, ~skS.1, A2.1, lvlf.1, pkP.1, opks.2, signans.2,
                                              userauth_answer.2, B.3, sig.3, sig2.3
   )
   ]

// process: !
rule (modulo E) p_1_11111111211111111111111111111[color=#598040, issapicrule, role='remoteP']:
   [
   !Semistate_111111112111111111111111111111( ~aR.1, ~b2.1, ~remote.1,
                                              ~skP.1, ~skS.1, A2.1, lvlf.1, pkP.1, opks.2, signans.2,
                                              userauth_answer.2, B.3, sig.3, sig2.3
   )
   ]
  -->
   [
   State_111111112111111111111111111111( ~aR.1, ~b2.1, ~remote.1, ~skP.1,
                                         ~skS.1, A2.1, lvlf.1, pkP.1, opks.2, signans.2, userauth_answer.2,
                                         B.3, sig.3, sig2.3
   )
   ]

// process: in(signreq.2);
rule (modulo E) insignreq_0_111111112111111111111111111111[color=#598040, issapicrule,
                                                           role='remoteP']:
   [
   State_111111112111111111111111111111( ~aR.1, ~b2.1, ~remote.1, ~skP.1,
                                         ~skS.1, A2.1, lvlf.1, pkP.1, opks.2, signans.2, userauth_answer.2,
                                         B.3, sig.3, sig2.3
   ),
   In( signreq.2 )
   ]
  -->
   [
   State_1111111121111111111111111111111( ~aR.1, ~b2.1, ~remote.1, ~skP.1,
                                          ~skS.1, A2.1, lvlf.1, pkP.1, opks.2, signans.2, signreq.2,
                                          userauth_answer.2, B.3, sig.3, sig2.3
   )
   ]

// process: let <lvl.2, ms.2, 'sign_req'>=sdec(signreq.2, kdfStoP(<B.3^~aR.1, hash(<pk(~skS.1), 'g'^~aR.1, B.3>)>))
rule (modulo E) letlvlmssignreqsdecsignreqkdfStoPBaRhashpkskSgaRB_0_1111111121111111111111111111111[color=#598040,
                                                                                                    issapicrule,
                                                                                                    role='remoteP']:
   [
   State_1111111121111111111111111111111( ~aR.1, ~b2.1, ~remote.1, ~skP.1,
                                          ~skS.1, A2.1, lvlf.1, pkP.1, opks.2, signans.2, signreq.2,
                                          userauth_answer.2, B.3, sig.3, sig2.3
   )
   ]
  -->
   [
   Let_11111111211111111111111111111111( <signreq.2, 
                                          kdfStoP(<B.3^~aR.1, hash(<pk(~skS.1), 'g'^~aR.1, B.3>)>)>,
                                         ~aR.1, ~b2.1, ~remote.1, ~skP.1, ~skS.1, A2.1, lvlf.1, pkP.1, opks.2,
                                         signans.2, signreq.2, userauth_answer.2, B.3, sig.3, sig2.3
   )
   ]

// process: let <lvl.2, ms.2, 'sign_req'>=sdec(signreq.2, kdfStoP(<B.3^~aR.1, hash(<pk(~skS.1), 'g'^~aR.1, B.3>)>))
rule (modulo E) letlvlmssignreqsdecsignreqkdfStoPBaRhashpkskSgaRB_1_1111111121111111111111111111111[color=#598040,
                                                                                                    no_derivcheck,
                                                                                                    issapicrule,
                                                                                                    role='remoteP']:
   [
   Let_11111111211111111111111111111111( <senc(x.4, x.5), x.5>, ~aR.1,
                                         ~b2.1, ~remote.1, ~skP.1, ~skS.1, A2.1, lvlf.1, pkP.1, opks.2,
                                         signans.2, signreq.2, userauth_answer.2, B.3, sig.3, sig2.3
   )
   ]
  -->
   [
   Let_111111112111111111111111111111101( x.4, ~aR.1, ~b2.1, ~remote.1,
                                          ~skP.1, ~skS.1, A2.1, lvlf.1, pkP.1, opks.2, signans.2, signreq.2,
                                          userauth_answer.2, B.3, sig.3, sig2.3
   )
   ]

// process: let <lvl.2, ms.2, 'sign_req'>=sdec(signreq.2, kdfStoP(<B.3^~aR.1, hash(<pk(~skS.1), 'g'^~aR.1, B.3>)>))
rule (modulo E) letlvlmssignreqsdecsignreqkdfStoPBaRhashpkskSgaRB_2_1111111121111111111111111111111[color=#598040,
                                                                                                    issapicrule,
                                                                                                    role='remoteP']:
   [
   Let_111111112111111111111111111111101( <lvl.2, ms.2, 'sign_req'>, ~aR.1,
                                          ~b2.1, ~remote.1, ~skP.1, ~skS.1, A2.1, lvlf.1, pkP.1, opks.2,
                                          signans.2, signreq.2, userauth_answer.2, B.3, sig.3, sig2.3
   )
   ]
  -->
   [
   State_11111111211111111111111111111111( ~aR.1, ~b2.1, ~remote.1, ~skP.1,
                                           ~skS.1, A2.1, lvlf.1, pkP.1, lvl.2, ms.2, opks.2, signans.2,
                                           signreq.2, userauth_answer.2, B.3, sig.3, sig2.3
   )
   ]

// process: out(senc(<nest(lvl.2), ms.2, 'sign_req'>, kdfStoP(<A2.1^~b2.1, hash(<pk(~skS.1), A2.1, 'g'^~b2.1>)>)));
rule (modulo E) outsencnestlvlmssignreqkdfStoPAbhashpkskSAgb_0_11111111211111111111111111111111[color=#598040,
                                                                                                issapicrule,
                                                                                                role='remoteP']:
   [
   State_11111111211111111111111111111111( ~aR.1, ~b2.1, ~remote.1, ~skP.1,
                                           ~skS.1, A2.1, lvlf.1, pkP.1, lvl.2, ms.2, opks.2, signans.2,
                                           signreq.2, userauth_answer.2, B.3, sig.3, sig2.3
   )
   ]
  -->
   [
   State_111111112111111111111111111111111( ~aR.1, ~b2.1, ~remote.1, ~skP.1,
                                            ~skS.1, A2.1, lvlf.1, pkP.1, lvl.2, ms.2, opks.2, signans.2,
                                            signreq.2, userauth_answer.2, B.3, sig.3, sig2.3
   ),
   Out( senc(<nest(lvl.2), ms.2, 'sign_req'>,
             kdfStoP(<A2.1^~b2.1, hash(<pk(~skS.1), A2.1, 'g'^~b2.1>)>))
   )
   ]

// process: in(signans2.1);
rule (modulo E) insignans_0_111111112111111111111111111111111[color=#598040, issapicrule,
                                                              role='remoteP']:
   [
   State_111111112111111111111111111111111( ~aR.1, ~b2.1, ~remote.1, ~skP.1,
                                            ~skS.1, A2.1, lvlf.1, pkP.1, lvl.2, ms.2, opks.2, signans.2,
                                            signreq.2, userauth_answer.2, B.3, sig.3, sig2.3
   ),
   In( signans2.1 )
   ]
  -->
   [
   State_1111111121111111111111111111111111( ~aR.1, ~b2.1, ~remote.1,
                                             ~skP.1, ~skS.1, A2.1, lvlf.1, pkP.1, signans2.1, lvl.2, ms.2,
                                             opks.2, signans.2, signreq.2, userauth_answer.2, B.3, sig.3,
                                             sig2.3
   )
   ]

// process: let <sig3.1, lvlr.1, 'sign_ans'>=sdec(signans2.1, kdfPtoS(<A2.1^~b2.1, hash(<pk(~skS.1), A2.1, 'g'^~b2.1>)>))
rule (modulo E) letsiglvlrsignanssdecsignanskdfPtoSAbhashpkskSAgb_0_1111111121111111111111111111111111[color=#598040,
                                                                                                       issapicrule,
                                                                                                       role='remoteP']:
   [
   State_1111111121111111111111111111111111( ~aR.1, ~b2.1, ~remote.1,
                                             ~skP.1, ~skS.1, A2.1, lvlf.1, pkP.1, signans2.1, lvl.2, ms.2,
                                             opks.2, signans.2, signreq.2, userauth_answer.2, B.3, sig.3,
                                             sig2.3
   )
   ]
  -->
   [
   Let_11111111211111111111111111111111111( <signans2.1, 
                                             kdfPtoS(<A2.1^~b2.1, hash(<pk(~skS.1), A2.1, 'g'^~b2.1>)>)>,
                                            ~aR.1, ~b2.1, ~remote.1, ~skP.1, ~skS.1, A2.1, lvlf.1, pkP.1,
                                            signans2.1, lvl.2, ms.2, opks.2, signans.2, signreq.2,
                                            userauth_answer.2, B.3, sig.3, sig2.3
   )
   ]

// process: let <sig3.1, lvlr.1, 'sign_ans'>=sdec(signans2.1, kdfPtoS(<A2.1^~b2.1, hash(<pk(~skS.1), A2.1, 'g'^~b2.1>)>))
rule (modulo E) letsiglvlrsignanssdecsignanskdfPtoSAbhashpkskSAgb_1_1111111121111111111111111111111111[color=#598040,
                                                                                                       no_derivcheck,
                                                                                                       issapicrule,
                                                                                                       role='remoteP']:
   [
   Let_11111111211111111111111111111111111( <senc(x.4, x.5), x.5>, ~aR.1,
                                            ~b2.1, ~remote.1, ~skP.1, ~skS.1, A2.1, lvlf.1, pkP.1, signans2.1,
                                            lvl.2, ms.2, opks.2, signans.2, signreq.2, userauth_answer.2, B.3,
                                            sig.3, sig2.3
   )
   ]
  -->
   [
   Let_111111112111111111111111111111111101( x.4, ~aR.1, ~b2.1, ~remote.1,
                                             ~skP.1, ~skS.1, A2.1, lvlf.1, pkP.1, signans2.1, lvl.2, ms.2,
                                             opks.2, signans.2, signreq.2, userauth_answer.2, B.3, sig.3,
                                             sig2.3
   )
   ]

// process: let <sig3.1, lvlr.1, 'sign_ans'>=sdec(signans2.1, kdfPtoS(<A2.1^~b2.1, hash(<pk(~skS.1), A2.1, 'g'^~b2.1>)>))
rule (modulo E) letsiglvlrsignanssdecsignanskdfPtoSAbhashpkskSAgb_2_1111111121111111111111111111111111[color=#598040,
                                                                                                       issapicrule,
                                                                                                       role='remoteP']:
   [
   Let_111111112111111111111111111111111101( <sig3.1, lvlr.1, 'sign_ans'>,
                                             ~aR.1, ~b2.1, ~remote.1, ~skP.1, ~skS.1, A2.1, lvlf.1, pkP.1,
                                             signans2.1, lvl.2, ms.2, opks.2, signans.2, signreq.2,
                                             userauth_answer.2, B.3, sig.3, sig2.3
   )
   ]
  -->
   [
   State_11111111211111111111111111111111111( ~aR.1, ~b2.1, ~remote.1,
                                              ~skP.1, ~skS.1, A2.1, lvlf.1, lvlr.1, pkP.1, sig3.1, signans2.1,
                                              lvl.2, ms.2, opks.2, signans.2, signreq.2, userauth_answer.2,
                                              B.3, sig.3, sig2.3
   )
   ]

// process: event Test( sig3.1 );
rule (modulo E) eventTestsig_0_11111111211111111111111111111111111[color=#598040,
                                                                   issapicrule, role='remoteP']:
   [
   State_11111111211111111111111111111111111( ~aR.1, ~b2.1, ~remote.1,
                                              ~skP.1, ~skS.1, A2.1, lvlf.1, lvlr.1, pkP.1, sig3.1, signans2.1,
                                              lvl.2, ms.2, opks.2, signans.2, signreq.2, userauth_answer.2,
                                              B.3, sig.3, sig2.3
   )
   ]
  --[ Test( sig3.1 ) ]->
   [
   State_111111112111111111111111111111111111( ~aR.1, ~b2.1, ~remote.1,
                                               ~skP.1, ~skS.1, A2.1, lvlf.1, lvlr.1, pkP.1, sig3.1,
                                               signans2.1, lvl.2, ms.2, opks.2, signans.2, signreq.2,
                                               userauth_answer.2, B.3, sig.3, sig2.3
   )
   ]

// process: out(senc(<sig3.1, lvlr.1, 'sign_ans'>, kdfPtoS(<B.3^~aR.1, hash(<pk(~skS.1), 'g'^~aR.1, B.3>)>)));
rule (modulo E) outsencsiglvlrsignanskdfPtoSBaRhashpkskSgaRB_0_111111112111111111111111111111111111[color=#598040,
                                                                                                    issapicrule,
                                                                                                    role='remoteP']:
   [
   State_111111112111111111111111111111111111( ~aR.1, ~b2.1, ~remote.1,
                                               ~skP.1, ~skS.1, A2.1, lvlf.1, lvlr.1, pkP.1, sig3.1,
                                               signans2.1, lvl.2, ms.2, opks.2, signans.2, signreq.2,
                                               userauth_answer.2, B.3, sig.3, sig2.3
   )
   ]
  -->
   [
   State_1111111121111111111111111111111111111( ~aR.1, ~b2.1, ~remote.1,
                                                ~skP.1, ~skS.1, A2.1, lvlf.1, lvlr.1, pkP.1, sig3.1,
                                                signans2.1, lvl.2, ms.2, opks.2, signans.2, signreq.2,
                                                userauth_answer.2, B.3, sig.3, sig2.3
   ),
   Out( senc(<sig3.1, lvlr.1, 'sign_ans'>,
             kdfPtoS(<B.3^~aR.1, hash(<pk(~skS.1), 'g'^~aR.1, B.3>)>))
   )
   ]

// process: 0
rule (modulo E) p_0_1111111121111111111111111111111111111[color=#598040, issapicrule, role='remoteP']:
   [
   State_1111111121111111111111111111111111111( ~aR.1, ~b2.1, ~remote.1,
                                                ~skP.1, ~skS.1, A2.1, lvlf.1, lvlr.1, pkP.1, sig3.1,
                                                signans2.1, lvl.2, ms.2, opks.2, signans.2, signreq.2,
                                                userauth_answer.2, B.3, sig.3, sig2.3
   )
   ]
  -->
   [ ]

// process: 0
rule (modulo E) p_0_111111112111111111111111112[color=#598040, issapicrule, role='remoteP']:
   [
   State_111111112111111111111111112( ~aR.1, ~b2.1, ~remote.1, ~skP.1,
                                      ~skS.1, A2.1, lvlf.1, pkP.1, opks.2, signans.2, userauth_answer.2, B.3,
                                      sig.3, sig2.3
   )
   ]
  -->
   [ ]

// process: 0
rule (modulo E) p_0_11111111211111111111112[color=#598040,
                                            issapicrule, role='remoteP']:
   [
   State_11111111211111111111112( ~aR.1, ~b2.1, ~remote.1, ~skP.1, ~skS.1,
                                  A2.1, pkP.1, opks.2, userauth_answer.2, B.3, sig.3
   )
   ]
  -->
   [ ]

// process: 0
rule (modulo E) p_0_111111112111111112[color=#598040,
                                       issapicrule, role='remoteP']:
   [
   State_111111112111111112( ~aR.1, ~b2.1, ~remote.1, ~skP.1, ~skS.1, A2.1,
                             pkP.1, opks.2, B.3, sig.3
   )
   ]
  -->
   [ ]

// process: 0
rule (modulo E) p_0_11111111211111112[color=#598040,
                                      issapicrule, role='remoteP']:
   [
   State_11111111211111112( ~aR.1, ~b2.1, ~remote.1, ~skP.1, ~skS.1, A2.1,
                            pkP.1, opks.2, B.3, sig.3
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
