-- The theory of `examples/sapic/export/SSH/ssh-without-forwarding.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `ssh-without-forwarding.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory temp

begin

// Function signature and definition of the equational theory E

builtins: diffie-hellman
builtins: dest-pairing
functions: hash/1, kdfPtoS/1, kdfStoP/1, pair/2,
           pk/1, sdec/2 [destructor], senc/2, sign/2, true/0,
           verify/3 [destructor]
equations:
    fst(<x.1, x.2>) = x.1,
    sdec(senc(x.1, x.2), x.2) = x.1,
    snd(<x.1, x.2>) = x.2,
    verify(sign(x.1, x.2), x.1, pk(x.2)) = true

heuristic: p

lemma secretP [reuse]:
  all-traces "¬(∃ k #i #j. (KeyP( k ) @ #i) ∧ (!KU( k ) @ #j))"
/*
guarded formula characterizing all counter-examples:
"∃ k #i #j. (KeyP( k ) @ #i) ∧ (!KU( k ) @ #j)"
*/
by sorry

lemma injPS [reuse]:
  all-traces
  "∀ a b skS skP #i.
    (AcceptP( a, b, skS, skP ) @ #i) ⇒
    (∃ skP2 #j. (#j < #i) ∧ (AcceptS( a, b, skS, skP2 ) @ #j))"
/*
guarded formula characterizing all counter-examples:
"∃ a b skS skP #i.
  (AcceptP( a, b, skS, skP ) @ #i)
 ∧
  ∀ skP2 #j. (AcceptS( a, b, skS, skP2 ) @ #j) ⇒ ¬(#j < #i)"
*/
by sorry

lemma injSP [reuse, use_induction]:
  all-traces
  "∀ a b skS skP #i.
    (AcceptS2( a, b, skS, skP ) @ #i) ⇒
    (∃ #j. (#j < #i) ∧ (AcceptP2( a, b, skS, skP ) @ #j))"
/*
guarded formula characterizing all counter-examples:
"∃ a b skS skP #i.
  (AcceptS2( a, b, skS, skP ) @ #i)
 ∧
  ∀ #j. (AcceptP2( a, b, skS, skP ) @ #j) ⇒ ¬(#j < #i)"
*/
by sorry

lemma secretS [reuse]:
  all-traces "¬(∃ k #i #j. (KeyS2( k ) @ #i) ∧ (!KU( k ) @ #j))"
/*
guarded formula characterizing all counter-examples:
"∃ k #i #j. (KeyS2( k ) @ #i) ∧ (!KU( k ) @ #j)"
*/
by sorry

lemma executableS2:
  all-traces "¬(∃ skS skP k h #i. AcceptS2( k, h, skS, skP ) @ #i)"
/*
guarded formula characterizing all counter-examples:
"∃ skS skP k h #i. (AcceptS2( k, h, skS, skP ) @ #i)"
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

// process: new ~skS.1;
rule (modulo E) newskS_0_1[color=#ffffff,
                           issapicrule, role='Process']:
   [ State_1( ), Fr( ~skS.1 ) ] --> [ State_11( ~skS.1 ) ]

// process: out(pk(~skS.1));
rule (modulo E) outpkskS_0_11[color=#ffffff,
                              issapicrule, role='Process']:
   [ State_11( ~skS.1 ) ] --> [ State_111( ~skS.1 ), Out( pk(~skS.1) ) ]

// process: !
rule (modulo E) p_0_111[color=#ffffff, issapicrule,
                        role='Process']:
   [ State_111( ~skS.1 ) ] --> [ !Semistate_1111( ~skS.1 ) ]

// process: !
rule (modulo E) p_1_111[color=#ffffff, issapicrule,
                        role='Process']:
   [ !Semistate_1111( ~skS.1 ) ] --> [ State_1111( ~skS.1 ) ]

// process: new ~skP.1;
rule (modulo E) newskP_0_1111[color=#ffffff,
                              issapicrule, role='Process']:
   [ State_1111( ~skS.1 ), Fr( ~skP.1 ) ]
  -->
   [ State_11111( ~skP.1, ~skS.1 ) ]

// process: out(pk(~skP.1));
rule (modulo E) outpkskP_0_11111[color=#ffffff, issapicrule, role='Process']:
   [ State_11111( ~skP.1, ~skS.1 ) ]
  -->
   [ State_111111( ~skP.1, ~skS.1 ), Out( pk(~skP.1) ) ]

// process: !
rule (modulo E) p_0_111111[color=#ffffff, issapicrule,
                           role='Process']:
   [ State_111111( ~skP.1, ~skS.1 ) ]
  -->
   [ !Semistate_1111111( ~skP.1, ~skS.1 ) ]

// process: !
rule (modulo E) p_1_111111[color=#ffffff, issapicrule,
                           role='Process']:
   [ !Semistate_1111111( ~skP.1, ~skS.1 ) ]
  -->
   [ State_1111111( ~skP.1, ~skS.1 ) ]

// process: |
rule (modulo E) p_0_1111111[color=#ffffff, issapicrule,
                            role='Process']:
   [ State_1111111( ~skP.1, ~skS.1 ) ]
  -->
   [ State_11111111( ~skP.1, ~skS.1 ), State_11111112( ~skP.1, ~skS.1 ) ]

// process: P(pk(~skS.1), ~skP.1, pk(~skP.1));
rule (modulo E) PpkskSskPpkskP_0_11111111[color=#ffffff, issapicrule,
                                          role='Process']:
   [ State_11111111( ~skP.1, ~skS.1 ) ]
  -->
   [ State_111111111( ~skP.1, ~skS.1 ) ]

// process: new ~a.1;
rule (modulo E) newa_0_111111111[color=#6c8040,
                                 issapicrule, role='P']:
   [ State_111111111( ~skP.1, ~skS.1 ), Fr( ~a.1 ) ]
  -->
   [ State_1111111111( ~a.1, ~skP.1, ~skS.1 ) ]

// process: out('g'^~a.1);
rule (modulo E) outga_0_1111111111[color=#6c8040, issapicrule, role='P']:
   [ State_1111111111( ~a.1, ~skP.1, ~skS.1 ) ]
  -->
   [ State_11111111111( ~a.1, ~skP.1, ~skS.1 ), Out( 'g'^~a.1 ) ]

// process: in(<sig.1, opks.1, B.1>);
rule (modulo E) insigopksB_0_11111111111[color=#6c8040, issapicrule, role='P']:
   [ State_11111111111( ~a.1, ~skP.1, ~skS.1 ), In( <sig.1, opks.1, B.1> ) ]
  -->
   [ State_111111111111( ~a.1, ~skP.1, ~skS.1, B.1, opks.1, sig.1 ) ]

// process: if pk(~skS.1)=opks.1
rule (modulo E) ifpkskSopks_0_111111111111[color=#6c8040, issapicrule, role='P']:
   [ State_111111111111( ~a.1, ~skP.1, ~skS.1, B.1, opks.1, sig.1 ) ]
  --[ Pred_Eq( pk(~skS.1), opks.1 ) ]->
   [ State_1111111111111( ~a.1, ~skP.1, ~skS.1, B.1, opks.1, sig.1 ) ]

// process: if pk(~skS.1)=opks.1
rule (modulo E) ifpkskSopks_1_111111111111[color=#6c8040, issapicrule, role='P']:
   [ State_111111111111( ~a.1, ~skP.1, ~skS.1, B.1, opks.1, sig.1 ) ]
  --[ Pred_Not_Eq( pk(~skS.1), opks.1 ) ]->
   [ State_1111111111112( ~a.1, ~skP.1, ~skS.1, B.1, opks.1, sig.1 ) ]

// process: if verify(sig.1, <'server_sign', hash(<pk(~skS.1), 'g'^~a.1, B.1>)>, pk(~skS.1))=true
rule (modulo E) ifverifysigserversignhashpkskSgaBpkskStrue_0_1111111111111[color=#6c8040,
                                                                           issapicrule, role='P']:
   [ State_1111111111111( ~a.1, ~skP.1, ~skS.1, B.1, opks.1, sig.1 ) ]
  --[
  Pred_Eq( verify(sig.1,
                  <'server_sign', hash(<pk(~skS.1), 'g'^~a.1, B.1>)>, pk(~skS.1)),
           true
  )
  ]->
   [ State_11111111111111( ~a.1, ~skP.1, ~skS.1, B.1, opks.1, sig.1 ) ]

// process: if verify(sig.1, <'server_sign', hash(<pk(~skS.1), 'g'^~a.1, B.1>)>, pk(~skS.1))=true
rule (modulo E) ifverifysigserversignhashpkskSgaBpkskStrue_1_1111111111111[color=#6c8040,
                                                                           issapicrule, role='P']:
   [ State_1111111111111( ~a.1, ~skP.1, ~skS.1, B.1, opks.1, sig.1 ) ]
  --[
  Pred_Not_Eq( verify(sig.1,
                      <'server_sign', hash(<pk(~skS.1), 'g'^~a.1, B.1>)>, pk(~skS.1)),
               true
  )
  ]->
   [ State_11111111111112( ~a.1, ~skP.1, ~skS.1, B.1, opks.1, sig.1 ) ]

// process: event AcceptP( 'g'^~a.1, B.1, pk(~skS.1), pk(~skP.1) );
rule (modulo E) eventAcceptPgaBpkskSpkskP_0_11111111111111[color=#6c8040,
                                                           issapicrule, role='P']:
   [ State_11111111111111( ~a.1, ~skP.1, ~skS.1, B.1, opks.1, sig.1 ) ]
  --[ AcceptP( 'g'^~a.1, B.1, pk(~skS.1), pk(~skP.1) ) ]->
   [ State_111111111111111( ~a.1, ~skP.1, ~skS.1, B.1, opks.1, sig.1 ) ]

// process: event KeyP( B.1^~a.1 );
rule (modulo E) eventKeyPBa_0_111111111111111[color=#6c8040, issapicrule, role='P']:
   [ State_111111111111111( ~a.1, ~skP.1, ~skS.1, B.1, opks.1, sig.1 ) ]
  --[ KeyP( B.1^~a.1 ) ]->
   [ State_1111111111111111( ~a.1, ~skP.1, ~skS.1, B.1, opks.1, sig.1 ) ]

// process: out(senc(<'user_auth', pk(~skP.1)>, kdfPtoS(<B.1^~a.1, hash(<pk(~skS.1), 'g'^~a.1, B.1>)>)));
rule (modulo E) outsencuserauthpkskPkdfPtoSBahashpkskSgaB_0_1111111111111111[color=#6c8040,
                                                                             issapicrule, role='P']:
   [ State_1111111111111111( ~a.1, ~skP.1, ~skS.1, B.1, opks.1, sig.1 ) ]
  -->
   [
   State_11111111111111111( ~a.1, ~skP.1, ~skS.1, B.1, opks.1, sig.1 ),
   Out( senc(<'user_auth', pk(~skP.1)>,
             kdfPtoS(<B.1^~a.1, hash(<pk(~skS.1), 'g'^~a.1, B.1>)>))
   )
   ]

// process: in(userauth_answer.1);
rule (modulo E) inuserauthanswer_0_11111111111111111[color=#6c8040, issapicrule, role='P']:
   [
   State_11111111111111111( ~a.1, ~skP.1, ~skS.1, B.1, opks.1, sig.1 ),
   In( userauth_answer.1 )
   ]
  -->
   [
   State_111111111111111111( ~a.1, ~skP.1, ~skS.1, B.1, opks.1, sig.1,
                             userauth_answer.1
   )
   ]

// process: if sdec(userauth_answer.1, kdfStoP(<B.1^~a.1, hash(<pk(~skS.1), 'g'^~a.1, B.1>)>))='userauth_pk_ok'
rule (modulo E) ifsdecuserauthanswerkdfStoPBahashpkskSgaBuserauthpkok_0_111111111111111111[color=#6c8040,
                                                                                           issapicrule,
                                                                                           role='P']:
   [
   State_111111111111111111( ~a.1, ~skP.1, ~skS.1, B.1, opks.1, sig.1,
                             userauth_answer.1
   )
   ]
  --[
  Pred_Eq( sdec(userauth_answer.1,
                kdfStoP(<B.1^~a.1, hash(<pk(~skS.1), 'g'^~a.1, B.1>)>)),
           'userauth_pk_ok'
  )
  ]->
   [
   State_1111111111111111111( ~a.1, ~skP.1, ~skS.1, B.1, opks.1, sig.1,
                              userauth_answer.1
   )
   ]

// process: if sdec(userauth_answer.1, kdfStoP(<B.1^~a.1, hash(<pk(~skS.1), 'g'^~a.1, B.1>)>))='userauth_pk_ok'
rule (modulo E) ifsdecuserauthanswerkdfStoPBahashpkskSgaBuserauthpkok_1_111111111111111111[color=#6c8040,
                                                                                           issapicrule,
                                                                                           role='P']:
   [
   State_111111111111111111( ~a.1, ~skP.1, ~skS.1, B.1, opks.1, sig.1,
                             userauth_answer.1
   )
   ]
  --[
  Pred_Not_Eq( sdec(userauth_answer.1,
                    kdfStoP(<B.1^~a.1, hash(<pk(~skS.1), 'g'^~a.1, B.1>)>)),
               'userauth_pk_ok'
  )
  ]->
   [
   State_1111111111111111112( ~a.1, ~skP.1, ~skS.1, B.1, opks.1, sig.1,
                              userauth_answer.1
   )
   ]

// process: event AcceptP2( 'g'^~a.1, B.1, pk(~skS.1), pk(~skP.1) );
rule (modulo E) eventAcceptPgaBpkskSpkskP_0_1111111111111111111[color=#6c8040,
                                                                issapicrule, role='P']:
   [
   State_1111111111111111111( ~a.1, ~skP.1, ~skS.1, B.1, opks.1, sig.1,
                              userauth_answer.1
   )
   ]
  --[ AcceptP2( 'g'^~a.1, B.1, pk(~skS.1), pk(~skP.1) ) ]->
   [
   State_11111111111111111111( ~a.1, ~skP.1, ~skS.1, B.1, opks.1, sig.1,
                               userauth_answer.1
   )
   ]

// process: out(senc(<'user_answer', hash(<pk(~skS.1), 'g'^~a.1, B.1>), sign(hash(<pk(~skS.1), 'g'^~a.1, B.1>), ~skP.1)>, kdfPtoS(<B.1^~a.1, hash(<pk(~skS.1), 'g'^~a.1, B.1>)>)));
rule (modulo E) outsencuseranswerhashpkskSgaBsignhashpkskSgaBskPkdfPtoSBahashpkskSgaB_0_11111111111111111111[color=#6c8040,
                                                                                                             issapicrule,
                                                                                                             role='P']:
   [
   State_11111111111111111111( ~a.1, ~skP.1, ~skS.1, B.1, opks.1, sig.1,
                               userauth_answer.1
   )
   ]
  -->
   [
   State_111111111111111111111( ~a.1, ~skP.1, ~skS.1, B.1, opks.1, sig.1,
                                userauth_answer.1
   ),
   Out( senc(<'user_answer', hash(<pk(~skS.1), 'g'^~a.1, B.1>), 
              sign(hash(<pk(~skS.1), 'g'^~a.1, B.1>), ~skP.1)>,
             kdfPtoS(<B.1^~a.1, hash(<pk(~skS.1), 'g'^~a.1, B.1>)>))
   )
   ]

// process: 0
rule (modulo E) p_0_111111111111111111111[color=#6c8040,
                                          issapicrule, role='P']:
   [
   State_111111111111111111111( ~a.1, ~skP.1, ~skS.1, B.1, opks.1, sig.1,
                                userauth_answer.1
   )
   ]
  -->
   [ ]

// process: 0
rule (modulo E) p_0_1111111111111111112[color=#6c8040,
                                        issapicrule, role='P']:
   [
   State_1111111111111111112( ~a.1, ~skP.1, ~skS.1, B.1, opks.1, sig.1,
                              userauth_answer.1
   )
   ]
  -->
   [ ]

// process: 0
rule (modulo E) p_0_11111111111112[color=#6c8040,
                                   issapicrule, role='P']:
   [ State_11111111111112( ~a.1, ~skP.1, ~skS.1, B.1, opks.1, sig.1 ) ]
  -->
   [ ]

// process: 0
rule (modulo E) p_0_1111111111112[color=#6c8040,
                                  issapicrule, role='P']:
   [ State_1111111111112( ~a.1, ~skP.1, ~skS.1, B.1, opks.1, sig.1 ) ]
  -->
   [ ]

// process: S(~skS.1, pk(~skS.1), pk(~skP.1));
rule (modulo E) SskSpkskSpkskP_0_11111112[color=#ffffff, issapicrule,
                                          role='Process']:
   [ State_11111112( ~skP.1, ~skS.1 ) ]
  -->
   [ State_111111121( ~skP.1, ~skS.1 ) ]

// process: in(gA.2);
rule (modulo E) ingA_0_111111121[color=#40805b,
                                 issapicrule, role='S']:
   [ State_111111121( ~skP.1, ~skS.1 ), In( gA.2 ) ]
  -->
   [ State_1111111211( ~skP.1, ~skS.1, gA.2 ) ]

// process: new ~b.1;
rule (modulo E) newb_0_1111111211[color=#40805b,
                                  issapicrule, role='S']:
   [ State_1111111211( ~skP.1, ~skS.1, gA.2 ), Fr( ~b.1 ) ]
  -->
   [ State_11111112111( ~b.1, ~skP.1, ~skS.1, gA.2 ) ]

// process: event AcceptS( gA.2, 'g'^~b.1, pk(~skS.1), pk(~skP.1) );
rule (modulo E) eventAcceptSgAgbpkskSpkskP_0_11111112111[color=#40805b,
                                                         issapicrule, role='S']:
   [ State_11111112111( ~b.1, ~skP.1, ~skS.1, gA.2 ) ]
  --[ AcceptS( gA.2, 'g'^~b.1, pk(~skS.1), pk(~skP.1) ) ]->
   [ State_111111121111( ~b.1, ~skP.1, ~skS.1, gA.2 ) ]

// process: out(< sign(<'server_sign', hash(<pk(~skS.1), gA.2, 'g'^~b.1>)>, ~skS.1), pk(~skS.1), 'g'^~b.1>);
rule (modulo E) outsignserversignhashpkskSgAgbskSpkskSgb_0_111111121111[color=#40805b,
                                                                        issapicrule, role='S']:
   [ State_111111121111( ~b.1, ~skP.1, ~skS.1, gA.2 ) ]
  -->
   [
   State_1111111211111( ~b.1, ~skP.1, ~skS.1, gA.2 ),
   Out( <sign(<'server_sign', hash(<pk(~skS.1), gA.2, 'g'^~b.1>)>, ~skS.1), 
         pk(~skS.1), 'g'^~b.1>
   )
   ]

// process: in(userauth.1);
rule (modulo E) inuserauth_0_1111111211111[color=#40805b, issapicrule, role='S']:
   [ State_1111111211111( ~b.1, ~skP.1, ~skS.1, gA.2 ), In( userauth.1 ) ]
  -->
   [ State_11111112111111( ~b.1, ~skP.1, ~skS.1, userauth.1, gA.2 ) ]

// process: let mess.1=sdec(userauth.1, kdfPtoS(<gA.2^~b.1, hash(<pk(~skS.1), gA.2, 'g'^~b.1>)>))
rule (modulo E) letmesssdecuserauthkdfPtoSgAbhashpkskSgAgb_0_11111112111111[color=#40805b,
                                                                            issapicrule, role='S']:
   [ State_11111112111111( ~b.1, ~skP.1, ~skS.1, userauth.1, gA.2 ) ]
  -->
   [
   Let_111111121111111( <userauth.1, 
                         kdfPtoS(<gA.2^~b.1, hash(<pk(~skS.1), gA.2, 'g'^~b.1>)>)>,
                        ~b.1, ~skP.1, ~skS.1, userauth.1, gA.2
   )
   ]

// process: let mess.1=sdec(userauth.1, kdfPtoS(<gA.2^~b.1, hash(<pk(~skS.1), gA.2, 'g'^~b.1>)>))
rule (modulo E) letmesssdecuserauthkdfPtoSgAbhashpkskSgAgb_1_11111112111111[color=#40805b,
                                                                            no_derivcheck, issapicrule,
                                                                            role='S']:
   [
   Let_111111121111111( <senc(x.3, x.4), x.4>, ~b.1, ~skP.1, ~skS.1,
                        userauth.1, gA.2
   )
   ]
  -->
   [ Let_1111111211111101( x.3, ~b.1, ~skP.1, ~skS.1, userauth.1, gA.2 ) ]

// process: let mess.1=sdec(userauth.1, kdfPtoS(<gA.2^~b.1, hash(<pk(~skS.1), gA.2, 'g'^~b.1>)>))
rule (modulo E) letmesssdecuserauthkdfPtoSgAbhashpkskSgAgb_2_11111112111111[color=#40805b,
                                                                            issapicrule, role='S']:
   [ Let_1111111211111101( mess.1, ~b.1, ~skP.1, ~skS.1, userauth.1, gA.2 )
   ]
  -->
   [ State_111111121111111( ~b.1, ~skP.1, ~skS.1, mess.1, userauth.1, gA.2 )
   ]

// process: let <'user_auth', pk(=~skP.1)>=mess.1
rule (modulo E) letuserauthpkskPmess_0_111111121111111[color=#40805b,
                                                       issapicrule, role='S']:
   [ State_111111121111111( ~b.1, ~skP.1, ~skS.1, mess.1, userauth.1, gA.2 )
   ]
  -->
   [
   Let_1111111211111111( mess.1, ~b.1, ~skP.1, ~skS.1, mess.1, userauth.1,
                         gA.2
   )
   ]

// process: let <'user_auth', pk(=~skP.1)>=mess.1
rule (modulo E) letuserauthpkskPmess_1_111111121111111[color=#40805b,
                                                       issapicrule, role='S']:
   [
   Let_1111111211111111( <'user_auth', pk(~skP.1)>, ~b.1, ~skP.1, ~skS.1,
                         mess.1, userauth.1, gA.2
   )
   ]
  -->
   [
   State_1111111211111111( ~b.1, ~skP.1, ~skS.1, mess.1, userauth.1, gA.2 )
   ]

// process: out(senc('userauth_pk_ok', kdfStoP(<gA.2^~b.1, hash(<pk(~skS.1), gA.2, 'g'^~b.1>)>)));
rule (modulo E) outsencuserauthpkokkdfStoPgAbhashpkskSgAgb_0_1111111211111111[color=#40805b,
                                                                              issapicrule, role='S']:
   [
   State_1111111211111111( ~b.1, ~skP.1, ~skS.1, mess.1, userauth.1, gA.2 )
   ]
  -->
   [
   State_11111112111111111( ~b.1, ~skP.1, ~skS.1, mess.1, userauth.1, gA.2
   ),
   Out( senc('userauth_pk_ok',
             kdfStoP(<gA.2^~b.1, hash(<pk(~skS.1), gA.2, 'g'^~b.1>)>))
   )
   ]

// process: in(signans.1);
rule (modulo E) insignans_0_11111112111111111[color=#40805b, issapicrule, role='S']:
   [
   State_11111112111111111( ~b.1, ~skP.1, ~skS.1, mess.1, userauth.1, gA.2
   ),
   In( signans.1 )
   ]
  -->
   [
   State_111111121111111111( ~b.1, ~skP.1, ~skS.1, mess.1, signans.1,
                             userauth.1, gA.2
   )
   ]

// process: let mess2.1=sdec(signans.1, kdfPtoS(<gA.2^~b.1, hash(<pk(~skS.1), gA.2, 'g'^~b.1>)>))
rule (modulo E) letmesssdecsignanskdfPtoSgAbhashpkskSgAgb_0_111111121111111111[color=#40805b,
                                                                               issapicrule, role='S']:
   [
   State_111111121111111111( ~b.1, ~skP.1, ~skS.1, mess.1, signans.1,
                             userauth.1, gA.2
   )
   ]
  -->
   [
   Let_1111111211111111111( <signans.1, 
                             kdfPtoS(<gA.2^~b.1, hash(<pk(~skS.1), gA.2, 'g'^~b.1>)>)>,
                            ~b.1, ~skP.1, ~skS.1, mess.1, signans.1, userauth.1, gA.2
   )
   ]

// process: let mess2.1=sdec(signans.1, kdfPtoS(<gA.2^~b.1, hash(<pk(~skS.1), gA.2, 'g'^~b.1>)>))
rule (modulo E) letmesssdecsignanskdfPtoSgAbhashpkskSgAgb_1_111111121111111111[color=#40805b,
                                                                               no_derivcheck, issapicrule,
                                                                               role='S']:
   [
   Let_1111111211111111111( <senc(x.3, x.4), x.4>, ~b.1, ~skP.1, ~skS.1,
                            mess.1, signans.1, userauth.1, gA.2
   )
   ]
  -->
   [
   Let_11111112111111111101( x.3, ~b.1, ~skP.1, ~skS.1, mess.1, signans.1,
                             userauth.1, gA.2
   )
   ]

// process: let mess2.1=sdec(signans.1, kdfPtoS(<gA.2^~b.1, hash(<pk(~skS.1), gA.2, 'g'^~b.1>)>))
rule (modulo E) letmesssdecsignanskdfPtoSgAbhashpkskSgAgb_2_111111121111111111[color=#40805b,
                                                                               issapicrule, role='S']:
   [
   Let_11111112111111111101( mess2.1, ~b.1, ~skP.1, ~skS.1, mess.1,
                             signans.1, userauth.1, gA.2
   )
   ]
  -->
   [
   State_1111111211111111111( ~b.1, ~skP.1, ~skS.1, mess.1, mess2.1,
                              signans.1, userauth.1, gA.2
   )
   ]

// process: let <'user_answer', hash(<pk(=~skS.1), =gA.2, 'g'^=~b.1>), sig2.1>=mess2.1
rule (modulo E) letuseranswerhashpkskSgAgbsigmess_0_1111111211111111111[color=#40805b,
                                                                        issapicrule, role='S']:
   [
   State_1111111211111111111( ~b.1, ~skP.1, ~skS.1, mess.1, mess2.1,
                              signans.1, userauth.1, gA.2
   )
   ]
  -->
   [
   Let_11111112111111111111( mess2.1, ~b.1, ~skP.1, ~skS.1, mess.1, mess2.1,
                             signans.1, userauth.1, gA.2
   )
   ]

// process: let <'user_answer', hash(<pk(=~skS.1), =gA.2, 'g'^=~b.1>), sig2.1>=mess2.1
rule (modulo E) letuseranswerhashpkskSgAgbsigmess_1_1111111211111111111[color=#40805b,
                                                                        issapicrule, role='S']:
   [
   Let_11111112111111111111( <'user_answer', 
                              hash(<pk(~skS.1), gA.2, 'g'^~b.1>), sig2.1>,
                             ~b.1, ~skP.1, ~skS.1, mess.1, mess2.1, signans.1, userauth.1, gA.2
   )
   ]
  -->
   [
   State_11111112111111111111( ~b.1, ~skP.1, ~skS.1, mess.1, mess2.1,
                               sig2.1, signans.1, userauth.1, gA.2
   )
   ]

// process: if verify(sig2.1, hash(<pk(~skS.1), gA.2, 'g'^~b.1>), pk(~skP.1))=true
rule (modulo E) ifverifysighashpkskSgAgbpkskPtrue_0_11111112111111111111[color=#40805b,
                                                                         issapicrule, role='S']:
   [
   State_11111112111111111111( ~b.1, ~skP.1, ~skS.1, mess.1, mess2.1,
                               sig2.1, signans.1, userauth.1, gA.2
   )
   ]
  --[
  Pred_Eq( verify(sig2.1, hash(<pk(~skS.1), gA.2, 'g'^~b.1>), pk(~skP.1)),
           true
  )
  ]->
   [
   State_111111121111111111111( ~b.1, ~skP.1, ~skS.1, mess.1, mess2.1,
                                sig2.1, signans.1, userauth.1, gA.2
   )
   ]

// process: if verify(sig2.1, hash(<pk(~skS.1), gA.2, 'g'^~b.1>), pk(~skP.1))=true
rule (modulo E) ifverifysighashpkskSgAgbpkskPtrue_1_11111112111111111111[color=#40805b,
                                                                         issapicrule, role='S']:
   [
   State_11111112111111111111( ~b.1, ~skP.1, ~skS.1, mess.1, mess2.1,
                               sig2.1, signans.1, userauth.1, gA.2
   )
   ]
  --[
  Pred_Not_Eq( verify(sig2.1, hash(<pk(~skS.1), gA.2, 'g'^~b.1>),
                      pk(~skP.1)),
               true
  )
  ]->
   [
   State_111111121111111111112( ~b.1, ~skP.1, ~skS.1, mess.1, mess2.1,
                                sig2.1, signans.1, userauth.1, gA.2
   )
   ]

// process: event AcceptS2( gA.2, 'g'^~b.1, pk(~skS.1), pk(~skP.1) );
rule (modulo E) eventAcceptSgAgbpkskSpkskP_0_111111121111111111111[color=#40805b,
                                                                   issapicrule, role='S']:
   [
   State_111111121111111111111( ~b.1, ~skP.1, ~skS.1, mess.1, mess2.1,
                                sig2.1, signans.1, userauth.1, gA.2
   )
   ]
  --[ AcceptS2( gA.2, 'g'^~b.1, pk(~skS.1), pk(~skP.1) ) ]->
   [
   State_1111111211111111111111( ~b.1, ~skP.1, ~skS.1, mess.1, mess2.1,
                                 sig2.1, signans.1, userauth.1, gA.2
   )
   ]

// process: event KeyS2( gA.2^~b.1 );
rule (modulo E) eventKeySgAb_0_1111111211111111111111[color=#40805b, issapicrule,
                                                      role='S']:
   [
   State_1111111211111111111111( ~b.1, ~skP.1, ~skS.1, mess.1, mess2.1,
                                 sig2.1, signans.1, userauth.1, gA.2
   )
   ]
  --[ KeyS2( gA.2^~b.1 ) ]->
   [
   State_11111112111111111111111( ~b.1, ~skP.1, ~skS.1, mess.1, mess2.1,
                                  sig2.1, signans.1, userauth.1, gA.2
   )
   ]

// process: 0
rule (modulo E) p_0_11111112111111111111111[color=#40805b,
                                            issapicrule, role='S']:
   [
   State_11111112111111111111111( ~b.1, ~skP.1, ~skS.1, mess.1, mess2.1,
                                  sig2.1, signans.1, userauth.1, gA.2
   )
   ]
  -->
   [ ]

// process: 0
rule (modulo E) p_0_111111121111111111112[color=#40805b,
                                          issapicrule, role='S']:
   [
   State_111111121111111111112( ~b.1, ~skP.1, ~skS.1, mess.1, mess2.1,
                                sig2.1, signans.1, userauth.1, gA.2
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

#tamarin_dylean temp.deep as temp.Replay
