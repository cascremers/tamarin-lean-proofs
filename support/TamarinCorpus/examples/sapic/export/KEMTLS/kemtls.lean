-- The theory of `examples/sapic/export/KEMTLS/kemtls.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `kemtls.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory KEMTLS

begin

// Function signature and definition of the equational theory E

builtins: dest-pairing
functions: cert/1 [private], getcert/1 [destructor], hkdfexp/3, hkdfext/2, hmac/2, htrans/1,
           kemdec/2 [destructor], kemenc/2, kempk/1, pair/2, sdec/2 [destructor],
           senc/2
equations:
    fst(<x.1, x.2>) = x.1,
    getcert(cert(m)) = m,
    kemdec(kemenc(m, kempk(sk)), sk) = m,
    sdec(senc(x.1, x.2), x.2) = x.1,
    snd(<x.1, x.2>) = x.2

heuristic: p

lemma exec:
  exists-trace "∃ #t. AcceptP( ) @ #t"
/*
guarded formula characterizing all satisfying traces:
"∃ #t. (AcceptP( ) @ #t)"
*/
by sorry

lemma execbis:
  exists-trace "∃ #t. AcceptS( ) @ #t"
/*
guarded formula characterizing all satisfying traces:
"∃ #t. (AcceptS( ) @ #t)"
*/
by sorry

lemma false_secserv:
  all-traces "¬(∃ #t1 #t2 sk. (ServerKey( sk ) @ #t1) ∧ (!KU( sk ) @ #t2))"
/*
guarded formula characterizing all counter-examples:
"∃ #t1 #t2 sk. (ServerKey( sk ) @ #t1) ∧ (!KU( sk ) @ #t2)"
*/
by sorry

lemma auth:
  all-traces
  "∀ #t.
    (AcceptP( ) @ #t) ⇒
    ((∃ #s. (AcceptS( ) @ #s) ∧ (#s < #t)) ∨ (∃ #s2. Compromise( ) @ #s2))"
/*
guarded formula characterizing all counter-examples:
"∃ #t.
  (AcceptP( ) @ #t)
 ∧
  (∀ #s. (AcceptS( ) @ #s) ⇒ ¬(#s < #t)) ∧
  (∀ #s2. (Compromise( ) @ #s2) ⇒ ⊥)"
*/
by sorry

lemma PFS_client:
  all-traces
  "∀ #t1 #t2 sk.
    ((ClientKey( sk ) @ #t1) ∧ (!KU( sk ) @ #t2)) ⇒
    (∃ #t3. (Compromise( ) @ #t3) ∧ (#t3 < #t1))"
/*
guarded formula characterizing all counter-examples:
"∃ #t1 #t2 sk.
  (ClientKey( sk ) @ #t1) ∧ (!KU( sk ) @ #t2)
 ∧
  ∀ #t3. (Compromise( ) @ #t3) ⇒ ¬(#t3 < #t1)"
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

// process: P('null');
rule (modulo E) Pnull_0_11[color=#ffffff,
                           issapicrule, role='Process']:
   [ State_11( ) ] --> [ State_111( ) ]

// process: out('TCPSYN');
rule (modulo E) outTCPSYN_0_111[color=#6c8040,
                                issapicrule, role='P']:
   [ State_111( ) ] --> [ State_1111( ), Out( 'TCPSYN' ) ]

// process: in('TCPACK');
rule (modulo E) inTCPACK_0_1111[color=#6c8040,
                                issapicrule, role='P']:
   [ State_1111( ), In( 'TCPACK' ) ] --> [ State_11111( ) ]

// process: new ske.1:skey;
rule (modulo E) newskeskey_0_11111[color=#6c8040, issapicrule, role='P']:
   [ State_11111( ), Fr( ske.1 ) ] --> [ State_111111( ske.1 ) ]

// process: new rc.1;
rule (modulo E) newrc_0_111111[color=#6c8040,
                               issapicrule, role='P']:
   [ State_111111( ske.1 ), Fr( rc.1 ) ]
  -->
   [ State_1111111( rc.1, ske.1 ) ]

// process: out(<'CLIENTHello', kempk(ske.1:skey), rc.1>);
rule (modulo E) outCLIENTHellokempkskeskeyrc_0_1111111[color=#6c8040,
                                                       issapicrule, role='P']:
   [ State_1111111( rc.1, ske.1 ) ]
  -->
   [
   State_11111111( rc.1, ske.1 ), Out( <'CLIENTHello', kempk(ske.1), rc.1> )
   ]

// process: in(<'SERVERHello', cte.1, rs.1>);
rule (modulo E) inSERVERHellocters_0_11111111[color=#6c8040, issapicrule,
                                              role='P']:
   [ State_11111111( rc.1, ske.1 ), In( <'SERVERHello', cte.1, rs.1> ) ]
  -->
   [ State_111111111( cte.1, rc.1, rs.1, ske.1 ) ]

// process: event Test( );
rule (modulo E) eventTest_0_111111111[color=#6c8040, issapicrule, role='P']:
   [ State_111111111( cte.1, rc.1, rs.1, ske.1 ) ]
  --[ Test( ) ]->
   [ State_1111111111( cte.1, rc.1, rs.1, ske.1 ) ]

// process: let sse.1=kemdec(cte.1, ske.1:skey)
rule (modulo E) letssekemdeccteskeskey_0_1111111111[color=#6c8040,
                                                    issapicrule, role='P']:
   [ State_1111111111( cte.1, rc.1, rs.1, ske.1 ) ]
  -->
   [ Let_11111111111( <cte.1, ske.1>, cte.1, rc.1, rs.1, ske.1 ) ]

// process: let sse.1=kemdec(cte.1, ske.1:skey)
rule (modulo E) letssekemdeccteskeskey_1_1111111111[color=#6c8040,
                                                    no_derivcheck, issapicrule, role='P']:
   [
   Let_11111111111( <kemenc(m.3, kempk(sk.3)), sk.3>, cte.1, rc.1, rs.1,
                    ske.1
   )
   ]
  -->
   [ Let_111111111101( m.3, cte.1, rc.1, rs.1, ske.1 ) ]

// process: let sse.1=kemdec(cte.1, ske.1:skey)
rule (modulo E) letssekemdeccteskeskey_2_1111111111[color=#6c8040,
                                                    issapicrule, role='P']:
   [ Let_111111111101( sse.1, cte.1, rc.1, rs.1, ske.1 ) ]
  -->
   [ State_11111111111( cte.1, rc.1, rs.1, ske.1, sse.1 ) ]

// process: in(servercert.1);
rule (modulo E) inservercert_0_11111111111[color=#6c8040, issapicrule, role='P']:
   [
   State_11111111111( cte.1, rc.1, rs.1, ske.1, sse.1 ), In( servercert.1 )
   ]
  -->
   [ State_111111111111( cte.1, rc.1, rs.1, servercert.1, ske.1, sse.1 ) ]

// process: let decservercert.1=sdec(servercert.1, hkdfexp(hkdfext(hkdfexp(hkdfext('empty', 'empty'), 'derived', 'null'), sse.1), 'shsts', htrans(<kempk(ske.1:skey), rc.1, cte.1, rs.1>)))
rule (modulo E) letdecservercertsdecservercerthkdfexphkdfexthkdfexphkdfextemptyemptyderivednullsseshstshtranskempkskeskeyrccters_0_111111111111[color=#6c8040,
                                                                                                                                                issapicrule,
                                                                                                                                                role='P']:
   [ State_111111111111( cte.1, rc.1, rs.1, servercert.1, ske.1, sse.1 ) ]
  -->
   [
   Let_1111111111111( <servercert.1, 
                       hkdfexp(hkdfext(hkdfexp(hkdfext('empty', 'empty'), 'derived', 'null'),
                                       sse.1),
                               'shsts', htrans(<kempk(ske.1), rc.1, cte.1, rs.1>))
                      >,
                      cte.1, rc.1, rs.1, servercert.1, ske.1, sse.1
   )
   ]

// process: let decservercert.1=sdec(servercert.1, hkdfexp(hkdfext(hkdfexp(hkdfext('empty', 'empty'), 'derived', 'null'), sse.1), 'shsts', htrans(<kempk(ske.1:skey), rc.1, cte.1, rs.1>)))
rule (modulo E) letdecservercertsdecservercerthkdfexphkdfexthkdfexphkdfextemptyemptyderivednullsseshstshtranskempkskeskeyrccters_1_111111111111[color=#6c8040,
                                                                                                                                                no_derivcheck,
                                                                                                                                                issapicrule,
                                                                                                                                                role='P']:
   [
   Let_1111111111111( <senc(x.3, x.4), x.4>, cte.1, rc.1, rs.1,
                      servercert.1, ske.1, sse.1
   )
   ]
  -->
   [
   Let_11111111111101( x.3, cte.1, rc.1, rs.1, servercert.1, ske.1, sse.1 )
   ]

// process: let decservercert.1=sdec(servercert.1, hkdfexp(hkdfext(hkdfexp(hkdfext('empty', 'empty'), 'derived', 'null'), sse.1), 'shsts', htrans(<kempk(ske.1:skey), rc.1, cte.1, rs.1>)))
rule (modulo E) letdecservercertsdecservercerthkdfexphkdfexthkdfexphkdfextemptyemptyderivednullsseshstshtranskempkskeskeyrccters_2_111111111111[color=#6c8040,
                                                                                                                                                issapicrule,
                                                                                                                                                role='P']:
   [
   Let_11111111111101( decservercert.1, cte.1, rc.1, rs.1, servercert.1,
                       ske.1, sse.1
   )
   ]
  -->
   [
   State_1111111111111( cte.1, decservercert.1, rc.1, rs.1, servercert.1,
                        ske.1, sse.1
   )
   ]

// process: let <'ServerCert', certpk.1>=decservercert.1
rule (modulo E) letServerCertcertpkdecservercert_0_1111111111111[color=#6c8040,
                                                                 issapicrule, role='P']:
   [
   State_1111111111111( cte.1, decservercert.1, rc.1, rs.1, servercert.1,
                        ske.1, sse.1
   )
   ]
  -->
   [
   Let_11111111111111( decservercert.1, cte.1, decservercert.1, rc.1, rs.1,
                       servercert.1, ske.1, sse.1
   )
   ]

// process: let <'ServerCert', certpk.1>=decservercert.1
rule (modulo E) letServerCertcertpkdecservercert_1_1111111111111[color=#6c8040,
                                                                 issapicrule, role='P']:
   [
   Let_11111111111111( <'ServerCert', certpk.1>, cte.1, decservercert.1,
                       rc.1, rs.1, servercert.1, ske.1, sse.1
   )
   ]
  -->
   [
   State_11111111111111( certpk.1, cte.1, decservercert.1, rc.1, rs.1,
                         servercert.1, ske.1, sse.1
   )
   ]

// process: let pks.1=getcert(certpk.1)
rule (modulo E) letpksgetcertcertpk_0_11111111111111[color=#6c8040, issapicrule,
                                                     role='P']:
   [
   State_11111111111111( certpk.1, cte.1, decservercert.1, rc.1, rs.1,
                         servercert.1, ske.1, sse.1
   )
   ]
  -->
   [
   Let_111111111111111( certpk.1, certpk.1, cte.1, decservercert.1, rc.1,
                        rs.1, servercert.1, ske.1, sse.1
   )
   ]

// process: let pks.1=getcert(certpk.1)
rule (modulo E) letpksgetcertcertpk_1_11111111111111[color=#6c8040, no_derivcheck,
                                                     issapicrule, role='P']:
   [
   Let_111111111111111( cert(m.3), certpk.1, cte.1, decservercert.1, rc.1,
                        rs.1, servercert.1, ske.1, sse.1
   )
   ]
  -->
   [
   Let_1111111111111101( m.3, certpk.1, cte.1, decservercert.1, rc.1, rs.1,
                         servercert.1, ske.1, sse.1
   )
   ]

// process: let pks.1=getcert(certpk.1)
rule (modulo E) letpksgetcertcertpk_2_11111111111111[color=#6c8040, issapicrule,
                                                     role='P']:
   [
   Let_1111111111111101( pks.1, certpk.1, cte.1, decservercert.1, rc.1,
                         rs.1, servercert.1, ske.1, sse.1
   )
   ]
  -->
   [
   State_111111111111111( certpk.1, cte.1, decservercert.1, pks.1, rc.1,
                          rs.1, servercert.1, ske.1, sse.1
   )
   ]

// process: new sss.1;
rule (modulo E) newsss_0_111111111111111[color=#6c8040, issapicrule, role='P']:
   [
   State_111111111111111( certpk.1, cte.1, decservercert.1, pks.1, rc.1,
                          rs.1, servercert.1, ske.1, sse.1
   ),
   Fr( sss.1 )
   ]
  -->
   [
   State_1111111111111111( certpk.1, cte.1, decservercert.1, pks.1, rc.1,
                           rs.1, servercert.1, ske.1, sse.1, sss.1
   )
   ]

// process: out(senc(<'ClientKem', kemenc(sss.1, pks.1)>, hkdfexp(hkdfext(hkdfexp(hkdfext('empty', 'empty'), 'derived', 'null'), sse.1), 'chsts', htrans(<kempk(ske.1:skey), rc.1, cte.1, rs.1>))));
rule (modulo E) outsencClientKemkemencssspkshkdfexphkdfexthkdfexphkdfextemptyemptyderivednullssechstshtranskempkskeskeyrccters_0_1111111111111111[color=#6c8040,
                                                                                                                                                  issapicrule,
                                                                                                                                                  role='P']:
   [
   State_1111111111111111( certpk.1, cte.1, decservercert.1, pks.1, rc.1,
                           rs.1, servercert.1, ske.1, sse.1, sss.1
   )
   ]
  -->
   [
   State_11111111111111111( certpk.1, cte.1, decservercert.1, pks.1, rc.1,
                            rs.1, servercert.1, ske.1, sse.1, sss.1
   ),
   Out( senc(<'ClientKem', kemenc(sss.1, pks.1)>,
             hkdfexp(hkdfext(hkdfexp(hkdfext('empty', 'empty'), 'derived', 'null'),
                             sse.1),
                     'chsts', htrans(<kempk(ske.1), rc.1, cte.1, rs.1>)))
   )
   ]

// process: out(senc(<'ClientFinished', hmac(hkdfexp(hkdfext(hkdfexp(hkdfext(hkdfexp(hkdfext('empty', 'empty'), 'derived', 'null'), sss.1), 'derived', htrans(<kempk(ske.1:skey), rc.1, cte.1, rs.1, pks.1, kemenc(sss.1, pks.1)>)), 'empty'), 'cfinished', 'null'), htrans(<kempk(ske.1:skey), rc.1, cte.1, rs.1, pks.1, kemenc(sss.1, pks.1)>)) >, hkdfexp(hkdfext(hkdfexp(hkdfext('empty', 'empty'), 'derived', 'null'), sss.1), 'cahstr', htrans(<kempk(ske.1:skey), rc.1, cte.1, rs.1, pks.1, kemenc(sss.1, pks.1)>))));
rule (modulo E) outsencClientFinishedhmachkdfexphkdfexthkdfexphkdfexthkdfexphkdfextemptyemptyderivednullsssderivedhtranskempkskeskeyrccterspkskemencssspksemptycfinishednullhtranskempkskeskeyrccterspkskemencssspkshkdfexphkdfexthkdfexphkdfextemptyemptyderivednullssscahstrhtranskempkskeskeyrccterspkskemencssspks_0_11111111111111111[color=#6c8040,
                                                                                                                                                                                                                                                                                                                                           issapicrule,
                                                                                                                                                                                                                                                                                                                                           role='P']:
   [
   State_11111111111111111( certpk.1, cte.1, decservercert.1, pks.1, rc.1,
                            rs.1, servercert.1, ske.1, sse.1, sss.1
   )
   ]
  -->
   [
   State_111111111111111111( certpk.1, cte.1, decservercert.1, pks.1, rc.1,
                             rs.1, servercert.1, ske.1, sse.1, sss.1
   ),
   Out( senc(<'ClientFinished', 
              hmac(hkdfexp(hkdfext(hkdfexp(hkdfext(hkdfexp(hkdfext('empty', 'empty'),
                                                           'derived', 'null'),
                                                   sss.1),
                                           'derived',
                                           htrans(<kempk(ske.1), rc.1, cte.1, rs.1, pks.1, 
                                                   kemenc(sss.1, pks.1)>)),
                                   'empty'),
                           'cfinished', 'null'),
                   htrans(<kempk(ske.1), rc.1, cte.1, rs.1, pks.1, kemenc(sss.1, pks.1)>))
             >,
             hkdfexp(hkdfext(hkdfexp(hkdfext('empty', 'empty'), 'derived', 'null'),
                             sss.1),
                     'cahstr',
                     htrans(<kempk(ske.1), rc.1, cte.1, rs.1, pks.1, kemenc(sss.1, pks.1)>)))
   )
   ]

// process: in(serverfin.1);
rule (modulo E) inserverfin_0_111111111111111111[color=#6c8040, issapicrule, role='P']:
   [
   State_111111111111111111( certpk.1, cte.1, decservercert.1, pks.1, rc.1,
                             rs.1, servercert.1, ske.1, sse.1, sss.1
   ),
   In( serverfin.1 )
   ]
  -->
   [
   State_1111111111111111111( certpk.1, cte.1, decservercert.1, pks.1, rc.1,
                              rs.1, servercert.1, serverfin.1, ske.1, sse.1, sss.1
   )
   ]

// process: let decserverfin.1=sdec(serverfin.1, hkdfexp(hkdfext(hkdfexp(hkdfext('empty', 'empty'), 'derived', 'null'), sss.1), 'sahstr', htrans(<kempk(ske.1:skey), rc.1, cte.1, rs.1, pks.1, kemenc(sss.1, pks.1)>)))
rule (modulo E) letdecserverfinsdecserverfinhkdfexphkdfexthkdfexphkdfextemptyemptyderivednullssssahstrhtranskempkskeskeyrccterspkskemencssspks_0_1111111111111111111[color=#6c8040,
                                                                                                                                                                     issapicrule,
                                                                                                                                                                     role='P']:
   [
   State_1111111111111111111( certpk.1, cte.1, decservercert.1, pks.1, rc.1,
                              rs.1, servercert.1, serverfin.1, ske.1, sse.1, sss.1
   )
   ]
  -->
   [
   Let_11111111111111111111( <serverfin.1, 
                              hkdfexp(hkdfext(hkdfexp(hkdfext('empty', 'empty'), 'derived', 'null'),
                                              sss.1),
                                      'sahstr',
                                      htrans(<kempk(ske.1), rc.1, cte.1, rs.1, pks.1, kemenc(sss.1, pks.1)>))
                             >,
                             certpk.1, cte.1, decservercert.1, pks.1, rc.1, rs.1, servercert.1,
                             serverfin.1, ske.1, sse.1, sss.1
   )
   ]

// process: let decserverfin.1=sdec(serverfin.1, hkdfexp(hkdfext(hkdfexp(hkdfext('empty', 'empty'), 'derived', 'null'), sss.1), 'sahstr', htrans(<kempk(ske.1:skey), rc.1, cte.1, rs.1, pks.1, kemenc(sss.1, pks.1)>)))
rule (modulo E) letdecserverfinsdecserverfinhkdfexphkdfexthkdfexphkdfextemptyemptyderivednullssssahstrhtranskempkskeskeyrccterspkskemencssspks_1_1111111111111111111[color=#6c8040,
                                                                                                                                                                     no_derivcheck,
                                                                                                                                                                     issapicrule,
                                                                                                                                                                     role='P']:
   [
   Let_11111111111111111111( <senc(x.3, x.4), x.4>, certpk.1, cte.1,
                             decservercert.1, pks.1, rc.1, rs.1, servercert.1, serverfin.1, ske.1,
                             sse.1, sss.1
   )
   ]
  -->
   [
   Let_111111111111111111101( x.3, certpk.1, cte.1, decservercert.1, pks.1,
                              rc.1, rs.1, servercert.1, serverfin.1, ske.1, sse.1, sss.1
   )
   ]

// process: let decserverfin.1=sdec(serverfin.1, hkdfexp(hkdfext(hkdfexp(hkdfext('empty', 'empty'), 'derived', 'null'), sss.1), 'sahstr', htrans(<kempk(ske.1:skey), rc.1, cte.1, rs.1, pks.1, kemenc(sss.1, pks.1)>)))
rule (modulo E) letdecserverfinsdecserverfinhkdfexphkdfexthkdfexphkdfextemptyemptyderivednullssssahstrhtranskempkskeskeyrccterspkskemencssspks_2_1111111111111111111[color=#6c8040,
                                                                                                                                                                     issapicrule,
                                                                                                                                                                     role='P']:
   [
   Let_111111111111111111101( decserverfin.1, certpk.1, cte.1,
                              decservercert.1, pks.1, rc.1, rs.1, servercert.1, serverfin.1, ske.1,
                              sse.1, sss.1
   )
   ]
  -->
   [
   State_11111111111111111111( certpk.1, cte.1, decservercert.1,
                               decserverfin.1, pks.1, rc.1, rs.1, servercert.1, serverfin.1, ske.1,
                               sse.1, sss.1
   )
   ]

// process: let <'ServerFinished', SF.1>=decserverfin.1
rule (modulo E) letServerFinishedSFdecserverfin_0_11111111111111111111[color=#6c8040,
                                                                       issapicrule, role='P']:
   [
   State_11111111111111111111( certpk.1, cte.1, decservercert.1,
                               decserverfin.1, pks.1, rc.1, rs.1, servercert.1, serverfin.1, ske.1,
                               sse.1, sss.1
   )
   ]
  -->
   [
   Let_111111111111111111111( decserverfin.1, certpk.1, cte.1,
                              decservercert.1, decserverfin.1, pks.1, rc.1, rs.1, servercert.1,
                              serverfin.1, ske.1, sse.1, sss.1
   )
   ]

// process: let <'ServerFinished', SF.1>=decserverfin.1
rule (modulo E) letServerFinishedSFdecserverfin_1_11111111111111111111[color=#6c8040,
                                                                       issapicrule, role='P']:
   [
   Let_111111111111111111111( <'ServerFinished', SF.1>, certpk.1, cte.1,
                              decservercert.1, decserverfin.1, pks.1, rc.1, rs.1, servercert.1,
                              serverfin.1, ske.1, sse.1, sss.1
   )
   ]
  -->
   [
   State_111111111111111111111( SF.1, certpk.1, cte.1, decservercert.1,
                                decserverfin.1, pks.1, rc.1, rs.1, servercert.1, serverfin.1, ske.1,
                                sse.1, sss.1
   )
   ]

// process: if SF.1=hmac(hkdfexp(hkdfext(hkdfexp(hkdfext(hkdfexp(hkdfext('empty', 'empty'), 'derived', 'null'), sss.1), 'derived', htrans(<kempk(ske.1:skey), rc.1, cte.1, rs.1, pks.1, kemenc(sss.1, pks.1)>)), 'empty'), 'sfinished', 'null'), htrans(<kempk(ske.1:skey), rc.1, cte.1, rs.1, pks.1, kemenc(sss.1, pks.1)>))
rule (modulo E) ifSFhmachkdfexphkdfexthkdfexphkdfexthkdfexphkdfextemptyemptyderivednullsssderivedhtranskempkskeskeyrccterspkskemencssspksemptysfinishednullhtranskempkskeskeyrccterspkskemencssspks_0_111111111111111111111[color=#6c8040,
                                                                                                                                                                                                                            issapicrule,
                                                                                                                                                                                                                            role='P']:
   [
   State_111111111111111111111( SF.1, certpk.1, cte.1, decservercert.1,
                                decserverfin.1, pks.1, rc.1, rs.1, servercert.1, serverfin.1, ske.1,
                                sse.1, sss.1
   )
   ]
  --[
  Pred_Eq( SF.1,
           hmac(hkdfexp(hkdfext(hkdfexp(hkdfext(hkdfexp(hkdfext('empty', 'empty'),
                                                        'derived', 'null'),
                                                sss.1),
                                        'derived',
                                        htrans(<kempk(ske.1), rc.1, cte.1, rs.1, pks.1, kemenc(sss.1, pks.1)
                                               >)),
                                'empty'),
                        'sfinished', 'null'),
                htrans(<kempk(ske.1), rc.1, cte.1, rs.1, pks.1, kemenc(sss.1, pks.1)>))
  )
  ]->
   [
   State_1111111111111111111111( SF.1, certpk.1, cte.1, decservercert.1,
                                 decserverfin.1, pks.1, rc.1, rs.1, servercert.1, serverfin.1, ske.1,
                                 sse.1, sss.1
   )
   ]

// process: if SF.1=hmac(hkdfexp(hkdfext(hkdfexp(hkdfext(hkdfexp(hkdfext('empty', 'empty'), 'derived', 'null'), sss.1), 'derived', htrans(<kempk(ske.1:skey), rc.1, cte.1, rs.1, pks.1, kemenc(sss.1, pks.1)>)), 'empty'), 'sfinished', 'null'), htrans(<kempk(ske.1:skey), rc.1, cte.1, rs.1, pks.1, kemenc(sss.1, pks.1)>))
rule (modulo E) ifSFhmachkdfexphkdfexthkdfexphkdfexthkdfexphkdfextemptyemptyderivednullsssderivedhtranskempkskeskeyrccterspkskemencssspksemptysfinishednullhtranskempkskeskeyrccterspkskemencssspks_1_111111111111111111111[color=#6c8040,
                                                                                                                                                                                                                            issapicrule,
                                                                                                                                                                                                                            role='P']:
   [
   State_111111111111111111111( SF.1, certpk.1, cte.1, decservercert.1,
                                decserverfin.1, pks.1, rc.1, rs.1, servercert.1, serverfin.1, ske.1,
                                sse.1, sss.1
   )
   ]
  --[
  Pred_Not_Eq( SF.1,
               hmac(hkdfexp(hkdfext(hkdfexp(hkdfext(hkdfexp(hkdfext('empty', 'empty'),
                                                            'derived', 'null'),
                                                    sss.1),
                                            'derived',
                                            htrans(<kempk(ske.1), rc.1, cte.1, rs.1, pks.1, 
                                                    kemenc(sss.1, pks.1)>)),
                                    'empty'),
                            'sfinished', 'null'),
                    htrans(<kempk(ske.1), rc.1, cte.1, rs.1, pks.1, kemenc(sss.1, pks.1)>))
  )
  ]->
   [
   State_1111111111111111111112( SF.1, certpk.1, cte.1, decservercert.1,
                                 decserverfin.1, pks.1, rc.1, rs.1, servercert.1, serverfin.1, ske.1,
                                 sse.1, sss.1
   )
   ]

// process: event ClientKey( hkdfexp(hkdfext(hkdfexp(hkdfext('empty', 'empty'), 'derived', 'null'), sss.1), 'captr', htrans(<kempk(ske.1:skey), rc.1, cte.1, rs.1, pks.1, kemenc(sss.1, pks.1), hmac(hkdfexp(hkdfext(hkdfexp(hkdfext(hkdfexp(hkdfext('empty', 'empty'), 'derived', 'null'), sss.1), 'derived', htrans(<kempk(ske.1:skey), rc.1, cte.1, rs.1, pks.1, kemenc(sss.1, pks.1) >)), 'empty'), 'cfinished', 'null'), htrans(<kempk(ske.1:skey), rc.1, cte.1, rs.1, pks.1, kemenc(sss.1, pks.1)>)) >)) );
rule (modulo E) eventClientKeyhkdfexphkdfexthkdfexphkdfextemptyemptyderivednullssscaptrhtranskempkskeskeyrccterspkskemencssspkshmachkdfexphkdfexthkdfexphkdfexthkdfexphkdfextemptyemptyderivednullsssderivedhtranskempkskeskeyrccterspkskemencssspksemptycfinishednullhtranskempkskeskeyrccterspkskemencssspks_0_1111111111111111111111[color=#6c8040,
                                                                                                                                                                                                                                                                                                                                        issapicrule,
                                                                                                                                                                                                                                                                                                                                        role='P']:
   [
   State_1111111111111111111111( SF.1, certpk.1, cte.1, decservercert.1,
                                 decserverfin.1, pks.1, rc.1, rs.1, servercert.1, serverfin.1, ske.1,
                                 sse.1, sss.1
   )
   ]
  --[
  ClientKey( hkdfexp(hkdfext(hkdfexp(hkdfext('empty', 'empty'), 'derived',
                                     'null'),
                             sss.1),
                     'captr',
                     htrans(<kempk(ske.1), rc.1, cte.1, rs.1, pks.1, kemenc(sss.1, pks.1), 
                             hmac(hkdfexp(hkdfext(hkdfexp(hkdfext(hkdfexp(hkdfext('empty', 'empty'),
                                                                          'derived', 'null'),
                                                                  sss.1),
                                                          'derived',
                                                          htrans(<kempk(ske.1), rc.1, cte.1, rs.1, pks.1, 
                                                                  kemenc(sss.1, pks.1)>)),
                                                  'empty'),
                                          'cfinished', 'null'),
                                  htrans(<kempk(ske.1), rc.1, cte.1, rs.1, pks.1, kemenc(sss.1, pks.1)>))
                            >))
  )
  ]->
   [
   State_11111111111111111111111( SF.1, certpk.1, cte.1, decservercert.1,
                                  decserverfin.1, pks.1, rc.1, rs.1, servercert.1, serverfin.1, ske.1,
                                  sse.1, sss.1
   )
   ]

// process: event AcceptP( );
rule (modulo E) eventAcceptP_0_11111111111111111111111[color=#6c8040, issapicrule, role='P']:
   [
   State_11111111111111111111111( SF.1, certpk.1, cte.1, decservercert.1,
                                  decserverfin.1, pks.1, rc.1, rs.1, servercert.1, serverfin.1, ske.1,
                                  sse.1, sss.1
   )
   ]
  --[ AcceptP( ) ]->
   [
   State_111111111111111111111111( SF.1, certpk.1, cte.1, decservercert.1,
                                   decserverfin.1, pks.1, rc.1, rs.1, servercert.1, serverfin.1, ske.1,
                                   sse.1, sss.1
   )
   ]

// process: 0
rule (modulo E) p_0_111111111111111111111111[color=#6c8040,
                                             issapicrule, role='P']:
   [
   State_111111111111111111111111( SF.1, certpk.1, cte.1, decservercert.1,
                                   decserverfin.1, pks.1, rc.1, rs.1, servercert.1, serverfin.1, ske.1,
                                   sse.1, sss.1
   )
   ]
  -->
   [ ]

// process: 0
rule (modulo E) p_0_1111111111111111111112[color=#6c8040,
                                           issapicrule, role='P']:
   [
   State_1111111111111111111112( SF.1, certpk.1, cte.1, decservercert.1,
                                 decserverfin.1, pks.1, rc.1, rs.1, servercert.1, serverfin.1, ske.1,
                                 sse.1, sss.1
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

// process: new ~skS.1:skey;
rule (modulo E) newskSskey_0_121[color=#ffffff, issapicrule, role='Process']:
   [ State_121( ), Fr( ~skS.1 ) ] --> [ State_1211( ~skS.1 ) ]

// process: !
rule (modulo E) p_0_1211[color=#ffffff, issapicrule,
                         role='Process']:
   [ State_1211( ~skS.1 ) ] --> [ !Semistate_12111( ~skS.1 ) ]

// process: !
rule (modulo E) p_1_1211[color=#ffffff, issapicrule,
                         role='Process']:
   [ !Semistate_12111( ~skS.1 ) ] --> [ State_12111( ~skS.1 ) ]

// process: |
rule (modulo E) p_0_12111[color=#ffffff, issapicrule,
                          role='Process']:
   [ State_12111( ~skS.1 ) ]
  -->
   [ State_121111( ~skS.1 ), State_121112( ~skS.1 ) ]

// process: S(~skS.1:skey);
rule (modulo E) SskSskey_0_121111[color=#ffffff, issapicrule, role='Process']:
   [ State_121111( ~skS.1 ) ] --> [ State_1211111( ~skS.1 ) ]

// process: !
rule (modulo E) p_0_1211111[color=#40805b, issapicrule,
                            role='S']:
   [ State_1211111( ~skS.1 ) ] --> [ !Semistate_12111111( ~skS.1 ) ]

// process: !
rule (modulo E) p_1_1211111[color=#40805b, issapicrule,
                            role='S']:
   [ !Semistate_12111111( ~skS.1 ) ] --> [ State_12111111( ~skS.1 ) ]

// process: in('TCPSYN');
rule (modulo E) inTCPSYN_0_12111111[color=#40805b, issapicrule, role='S']:
   [ State_12111111( ~skS.1 ), In( 'TCPSYN' ) ]
  -->
   [ State_121111111( ~skS.1 ) ]

// process: out('TCPACK');
rule (modulo E) outTCPACK_0_121111111[color=#40805b, issapicrule, role='S']:
   [ State_121111111( ~skS.1 ) ]
  -->
   [ State_1211111111( ~skS.1 ), Out( 'TCPACK' ) ]

// process: in(<'CLIENTHello', pke.2, rc.2>);
rule (modulo E) inCLIENTHellopkerc_0_1211111111[color=#40805b, issapicrule,
                                                role='S']:
   [ State_1211111111( ~skS.1 ), In( <'CLIENTHello', pke.2, rc.2> ) ]
  -->
   [ State_12111111111( ~skS.1, pke.2, rc.2 ) ]

// process: new sse.2;
rule (modulo E) newsse_0_12111111111[color=#40805b,
                                     issapicrule, role='S']:
   [ State_12111111111( ~skS.1, pke.2, rc.2 ), Fr( sse.2 ) ]
  -->
   [ State_121111111111( ~skS.1, pke.2, rc.2, sse.2 ) ]

// process: new rs.2;
rule (modulo E) newrs_0_121111111111[color=#40805b,
                                     issapicrule, role='S']:
   [ State_121111111111( ~skS.1, pke.2, rc.2, sse.2 ), Fr( rs.2 ) ]
  -->
   [ State_1211111111111( ~skS.1, pke.2, rc.2, rs.2, sse.2 ) ]

// process: out(<'SERVERHello', kemenc(sse.2, pke.2), rs.2>);
rule (modulo E) outSERVERHellokemencssepkers_0_1211111111111[color=#40805b,
                                                             issapicrule, role='S']:
   [ State_1211111111111( ~skS.1, pke.2, rc.2, rs.2, sse.2 ) ]
  -->
   [
   State_12111111111111( ~skS.1, pke.2, rc.2, rs.2, sse.2 ),
   Out( <'SERVERHello', kemenc(sse.2, pke.2), rs.2> )
   ]

// process: out(senc(<'ServerCert', cert(kempk(~skS.1:skey))>, hkdfexp(hkdfext(hkdfexp(hkdfext('empty', 'empty'), 'derived', 'null'), sse.2), 'shsts', htrans(<pke.2, rc.2, kemenc(sse.2, pke.2), rs.2>))));
rule (modulo E) outsencServerCertcertkempkskSskeyhkdfexphkdfexthkdfexphkdfextemptyemptyderivednullsseshstshtranspkerckemencssepkers_0_12111111111111[color=#40805b,
                                                                                                                                                     issapicrule,
                                                                                                                                                     role='S']:
   [ State_12111111111111( ~skS.1, pke.2, rc.2, rs.2, sse.2 ) ]
  -->
   [
   State_121111111111111( ~skS.1, pke.2, rc.2, rs.2, sse.2 ),
   Out( senc(<'ServerCert', cert(kempk(~skS.1))>,
             hkdfexp(hkdfext(hkdfexp(hkdfext('empty', 'empty'), 'derived', 'null'),
                             sse.2),
                     'shsts', htrans(<pke.2, rc.2, kemenc(sse.2, pke.2), rs.2>)))
   )
   ]

// process: in(clientkem.1);
rule (modulo E) inclientkem_0_121111111111111[color=#40805b, issapicrule, role='S']:
   [
   State_121111111111111( ~skS.1, pke.2, rc.2, rs.2, sse.2 ),
   In( clientkem.1 )
   ]
  -->
   [ State_1211111111111111( ~skS.1, clientkem.1, pke.2, rc.2, rs.2, sse.2 )
   ]

// process: let decclientkem.1=sdec(clientkem.1, hkdfexp(hkdfext(hkdfexp(hkdfext('empty', 'empty'), 'derived', 'null'), sse.2), 'chsts', htrans(<pke.2, rc.2, kemenc(sse.2, pke.2), rs.2>)))
rule (modulo E) letdecclientkemsdecclientkemhkdfexphkdfexthkdfexphkdfextemptyemptyderivednullssechstshtranspkerckemencssepkers_0_1211111111111111[color=#40805b,
                                                                                                                                                  issapicrule,
                                                                                                                                                  role='S']:
   [ State_1211111111111111( ~skS.1, clientkem.1, pke.2, rc.2, rs.2, sse.2 )
   ]
  -->
   [
   Let_12111111111111111( <clientkem.1, 
                           hkdfexp(hkdfext(hkdfexp(hkdfext('empty', 'empty'), 'derived', 'null'),
                                           sse.2),
                                   'chsts', htrans(<pke.2, rc.2, kemenc(sse.2, pke.2), rs.2>))
                          >,
                          ~skS.1, clientkem.1, pke.2, rc.2, rs.2, sse.2
   )
   ]

// process: let decclientkem.1=sdec(clientkem.1, hkdfexp(hkdfext(hkdfexp(hkdfext('empty', 'empty'), 'derived', 'null'), sse.2), 'chsts', htrans(<pke.2, rc.2, kemenc(sse.2, pke.2), rs.2>)))
rule (modulo E) letdecclientkemsdecclientkemhkdfexphkdfexthkdfexphkdfextemptyemptyderivednullssechstshtranspkerckemencssepkers_1_1211111111111111[color=#40805b,
                                                                                                                                                  no_derivcheck,
                                                                                                                                                  issapicrule,
                                                                                                                                                  role='S']:
   [
   Let_12111111111111111( <senc(x.3, x.4), x.4>, ~skS.1, clientkem.1, pke.2,
                          rc.2, rs.2, sse.2
   )
   ]
  -->
   [
   Let_121111111111111101( x.3, ~skS.1, clientkem.1, pke.2, rc.2, rs.2,
                           sse.2
   )
   ]

// process: let decclientkem.1=sdec(clientkem.1, hkdfexp(hkdfext(hkdfexp(hkdfext('empty', 'empty'), 'derived', 'null'), sse.2), 'chsts', htrans(<pke.2, rc.2, kemenc(sse.2, pke.2), rs.2>)))
rule (modulo E) letdecclientkemsdecclientkemhkdfexphkdfexthkdfexphkdfextemptyemptyderivednullssechstshtranspkerckemencssepkers_2_1211111111111111[color=#40805b,
                                                                                                                                                  issapicrule,
                                                                                                                                                  role='S']:
   [
   Let_121111111111111101( decclientkem.1, ~skS.1, clientkem.1, pke.2, rc.2,
                           rs.2, sse.2
   )
   ]
  -->
   [
   State_12111111111111111( ~skS.1, clientkem.1, decclientkem.1, pke.2,
                            rc.2, rs.2, sse.2
   )
   ]

// process: let <'ClientKem', cts.2>=decclientkem.1
rule (modulo E) letClientKemctsdecclientkem_0_12111111111111111[color=#40805b,
                                                                issapicrule, role='S']:
   [
   State_12111111111111111( ~skS.1, clientkem.1, decclientkem.1, pke.2,
                            rc.2, rs.2, sse.2
   )
   ]
  -->
   [
   Let_121111111111111111( decclientkem.1, ~skS.1, clientkem.1,
                           decclientkem.1, pke.2, rc.2, rs.2, sse.2
   )
   ]

// process: let <'ClientKem', cts.2>=decclientkem.1
rule (modulo E) letClientKemctsdecclientkem_1_12111111111111111[color=#40805b,
                                                                issapicrule, role='S']:
   [
   Let_121111111111111111( <'ClientKem', cts.2>, ~skS.1, clientkem.1,
                           decclientkem.1, pke.2, rc.2, rs.2, sse.2
   )
   ]
  -->
   [
   State_121111111111111111( ~skS.1, clientkem.1, decclientkem.1, cts.2,
                             pke.2, rc.2, rs.2, sse.2
   )
   ]

// process: let sss.2=kemdec(cts.2, ~skS.1:skey)
rule (modulo E) letssskemdecctsskSskey_0_121111111111111111[color=#40805b,
                                                            issapicrule, role='S']:
   [
   State_121111111111111111( ~skS.1, clientkem.1, decclientkem.1, cts.2,
                             pke.2, rc.2, rs.2, sse.2
   )
   ]
  -->
   [
   Let_1211111111111111111( <cts.2, ~skS.1>, ~skS.1, clientkem.1,
                            decclientkem.1, cts.2, pke.2, rc.2, rs.2, sse.2
   )
   ]

// process: let sss.2=kemdec(cts.2, ~skS.1:skey)
rule (modulo E) letssskemdecctsskSskey_1_121111111111111111[color=#40805b,
                                                            no_derivcheck, issapicrule, role='S']:
   [
   Let_1211111111111111111( <kemenc(m.3, kempk(sk.3)), sk.3>, ~skS.1,
                            clientkem.1, decclientkem.1, cts.2, pke.2, rc.2, rs.2, sse.2
   )
   ]
  -->
   [
   Let_12111111111111111101( m.3, ~skS.1, clientkem.1, decclientkem.1,
                             cts.2, pke.2, rc.2, rs.2, sse.2
   )
   ]

// process: let sss.2=kemdec(cts.2, ~skS.1:skey)
rule (modulo E) letssskemdecctsskSskey_2_121111111111111111[color=#40805b,
                                                            issapicrule, role='S']:
   [
   Let_12111111111111111101( sss.2, ~skS.1, clientkem.1, decclientkem.1,
                             cts.2, pke.2, rc.2, rs.2, sse.2
   )
   ]
  -->
   [
   State_1211111111111111111( ~skS.1, clientkem.1, decclientkem.1, cts.2,
                              pke.2, rc.2, rs.2, sse.2, sss.2
   )
   ]

// process: event ServerKey( hkdfexp(hkdfext(hkdfexp(hkdfext('empty', 'empty'), 'derived', 'null'), sss.2), 'sahstr', htrans(<pke.2, rc.2, kemenc(sse.2, pke.2), rs.2, kempk(~skS.1:skey), cts.2>)) );
rule (modulo E) eventServerKeyhkdfexphkdfexthkdfexphkdfextemptyemptyderivednullssssahstrhtranspkerckemencssepkerskempkskSskeycts_0_1211111111111111111[color=#40805b,
                                                                                                                                                       issapicrule,
                                                                                                                                                       role='S']:
   [
   State_1211111111111111111( ~skS.1, clientkem.1, decclientkem.1, cts.2,
                              pke.2, rc.2, rs.2, sse.2, sss.2
   )
   ]
  --[
  ServerKey( hkdfexp(hkdfext(hkdfexp(hkdfext('empty', 'empty'), 'derived',
                                     'null'),
                             sss.2),
                     'sahstr',
                     htrans(<pke.2, rc.2, kemenc(sse.2, pke.2), rs.2, kempk(~skS.1), cts.2>))
  )
  ]->
   [
   State_12111111111111111111( ~skS.1, clientkem.1, decclientkem.1, cts.2,
                               pke.2, rc.2, rs.2, sse.2, sss.2
   )
   ]

// process: in(clientfin.1);
rule (modulo E) inclientfin_0_12111111111111111111[color=#40805b, issapicrule, role='S']:
   [
   State_12111111111111111111( ~skS.1, clientkem.1, decclientkem.1, cts.2,
                               pke.2, rc.2, rs.2, sse.2, sss.2
   ),
   In( clientfin.1 )
   ]
  -->
   [
   State_121111111111111111111( ~skS.1, clientfin.1, clientkem.1,
                                decclientkem.1, cts.2, pke.2, rc.2, rs.2, sse.2, sss.2
   )
   ]

// process: let decclientfin.1=sdec(clientfin.1, hkdfexp(hkdfext(hkdfexp(hkdfext('empty', 'empty'), 'derived', 'null'), sss.2), 'cahstr', htrans(<pke.2, rc.2, kemenc(sse.2, pke.2), rs.2, kempk(~skS.1:skey), cts.2>)))
rule (modulo E) letdecclientfinsdecclientfinhkdfexphkdfexthkdfexphkdfextemptyemptyderivednullssscahstrhtranspkerckemencssepkerskempkskSskeycts_0_121111111111111111111[color=#40805b,
                                                                                                                                                                       issapicrule,
                                                                                                                                                                       role='S']:
   [
   State_121111111111111111111( ~skS.1, clientfin.1, clientkem.1,
                                decclientkem.1, cts.2, pke.2, rc.2, rs.2, sse.2, sss.2
   )
   ]
  -->
   [
   Let_1211111111111111111111( <clientfin.1, 
                                hkdfexp(hkdfext(hkdfexp(hkdfext('empty', 'empty'), 'derived', 'null'),
                                                sss.2),
                                        'cahstr',
                                        htrans(<pke.2, rc.2, kemenc(sse.2, pke.2), rs.2, kempk(~skS.1), cts.2
                                               >))
                               >,
                               ~skS.1, clientfin.1, clientkem.1, decclientkem.1, cts.2, pke.2, rc.2,
                               rs.2, sse.2, sss.2
   )
   ]

// process: let decclientfin.1=sdec(clientfin.1, hkdfexp(hkdfext(hkdfexp(hkdfext('empty', 'empty'), 'derived', 'null'), sss.2), 'cahstr', htrans(<pke.2, rc.2, kemenc(sse.2, pke.2), rs.2, kempk(~skS.1:skey), cts.2>)))
rule (modulo E) letdecclientfinsdecclientfinhkdfexphkdfexthkdfexphkdfextemptyemptyderivednullssscahstrhtranspkerckemencssepkerskempkskSskeycts_1_121111111111111111111[color=#40805b,
                                                                                                                                                                       no_derivcheck,
                                                                                                                                                                       issapicrule,
                                                                                                                                                                       role='S']:
   [
   Let_1211111111111111111111( <senc(x.3, x.4), x.4>, ~skS.1, clientfin.1,
                               clientkem.1, decclientkem.1, cts.2, pke.2, rc.2, rs.2, sse.2, sss.2
   )
   ]
  -->
   [
   Let_12111111111111111111101( x.3, ~skS.1, clientfin.1, clientkem.1,
                                decclientkem.1, cts.2, pke.2, rc.2, rs.2, sse.2, sss.2
   )
   ]

// process: let decclientfin.1=sdec(clientfin.1, hkdfexp(hkdfext(hkdfexp(hkdfext('empty', 'empty'), 'derived', 'null'), sss.2), 'cahstr', htrans(<pke.2, rc.2, kemenc(sse.2, pke.2), rs.2, kempk(~skS.1:skey), cts.2>)))
rule (modulo E) letdecclientfinsdecclientfinhkdfexphkdfexthkdfexphkdfextemptyemptyderivednullssscahstrhtranspkerckemencssepkerskempkskSskeycts_2_121111111111111111111[color=#40805b,
                                                                                                                                                                       issapicrule,
                                                                                                                                                                       role='S']:
   [
   Let_12111111111111111111101( decclientfin.1, ~skS.1, clientfin.1,
                                clientkem.1, decclientkem.1, cts.2, pke.2, rc.2, rs.2, sse.2, sss.2
   )
   ]
  -->
   [
   State_1211111111111111111111( ~skS.1, clientfin.1, clientkem.1,
                                 decclientfin.1, decclientkem.1, cts.2, pke.2, rc.2, rs.2, sse.2, sss.2
   )
   ]

// process: let <'ClientFinished', CF.2>=decclientfin.1
rule (modulo E) letClientFinishedCFdecclientfin_0_1211111111111111111111[color=#40805b,
                                                                         issapicrule, role='S']:
   [
   State_1211111111111111111111( ~skS.1, clientfin.1, clientkem.1,
                                 decclientfin.1, decclientkem.1, cts.2, pke.2, rc.2, rs.2, sse.2, sss.2
   )
   ]
  -->
   [
   Let_12111111111111111111111( decclientfin.1, ~skS.1, clientfin.1,
                                clientkem.1, decclientfin.1, decclientkem.1, cts.2, pke.2, rc.2, rs.2,
                                sse.2, sss.2
   )
   ]

// process: let <'ClientFinished', CF.2>=decclientfin.1
rule (modulo E) letClientFinishedCFdecclientfin_1_1211111111111111111111[color=#40805b,
                                                                         issapicrule, role='S']:
   [
   Let_12111111111111111111111( <'ClientFinished', CF.2>, ~skS.1,
                                clientfin.1, clientkem.1, decclientfin.1, decclientkem.1, cts.2, pke.2,
                                rc.2, rs.2, sse.2, sss.2
   )
   ]
  -->
   [
   State_12111111111111111111111( ~skS.1, clientfin.1, clientkem.1,
                                  decclientfin.1, decclientkem.1, CF.2, cts.2, pke.2, rc.2, rs.2, sse.2,
                                  sss.2
   )
   ]

// process: if CF.2=hmac(hkdfexp(hkdfext(hkdfexp(hkdfext(hkdfexp(hkdfext('empty', 'empty'), 'derived', 'null'), sss.2), 'derived', htrans(<pke.2, rc.2, kemenc(sse.2, pke.2), rs.2, kempk(~skS.1:skey), cts.2>)), 'empty'), 'cfinished', 'null'), htrans(<pke.2, rc.2, kemenc(sse.2, pke.2), rs.2, kempk(~skS.1:skey), cts.2>))
rule (modulo E) ifCFhmachkdfexphkdfexthkdfexphkdfexthkdfexphkdfextemptyemptyderivednullsssderivedhtranspkerckemencssepkerskempkskSskeyctsemptycfinishednullhtranspkerckemencssepkerskempkskSskeycts_0_12111111111111111111111[color=#40805b,
                                                                                                                                                                                                                              issapicrule,
                                                                                                                                                                                                                              role='S']:
   [
   State_12111111111111111111111( ~skS.1, clientfin.1, clientkem.1,
                                  decclientfin.1, decclientkem.1, CF.2, cts.2, pke.2, rc.2, rs.2, sse.2,
                                  sss.2
   )
   ]
  --[
  Pred_Eq( CF.2,
           hmac(hkdfexp(hkdfext(hkdfexp(hkdfext(hkdfexp(hkdfext('empty', 'empty'),
                                                        'derived', 'null'),
                                                sss.2),
                                        'derived',
                                        htrans(<pke.2, rc.2, kemenc(sse.2, pke.2), rs.2, kempk(~skS.1), cts.2
                                               >)),
                                'empty'),
                        'cfinished', 'null'),
                htrans(<pke.2, rc.2, kemenc(sse.2, pke.2), rs.2, kempk(~skS.1), cts.2>))
  )
  ]->
   [
   State_121111111111111111111111( ~skS.1, clientfin.1, clientkem.1,
                                   decclientfin.1, decclientkem.1, CF.2, cts.2, pke.2, rc.2, rs.2, sse.2,
                                   sss.2
   )
   ]

// process: if CF.2=hmac(hkdfexp(hkdfext(hkdfexp(hkdfext(hkdfexp(hkdfext('empty', 'empty'), 'derived', 'null'), sss.2), 'derived', htrans(<pke.2, rc.2, kemenc(sse.2, pke.2), rs.2, kempk(~skS.1:skey), cts.2>)), 'empty'), 'cfinished', 'null'), htrans(<pke.2, rc.2, kemenc(sse.2, pke.2), rs.2, kempk(~skS.1:skey), cts.2>))
rule (modulo E) ifCFhmachkdfexphkdfexthkdfexphkdfexthkdfexphkdfextemptyemptyderivednullsssderivedhtranspkerckemencssepkerskempkskSskeyctsemptycfinishednullhtranspkerckemencssepkerskempkskSskeycts_1_12111111111111111111111[color=#40805b,
                                                                                                                                                                                                                              issapicrule,
                                                                                                                                                                                                                              role='S']:
   [
   State_12111111111111111111111( ~skS.1, clientfin.1, clientkem.1,
                                  decclientfin.1, decclientkem.1, CF.2, cts.2, pke.2, rc.2, rs.2, sse.2,
                                  sss.2
   )
   ]
  --[
  Pred_Not_Eq( CF.2,
               hmac(hkdfexp(hkdfext(hkdfexp(hkdfext(hkdfexp(hkdfext('empty', 'empty'),
                                                            'derived', 'null'),
                                                    sss.2),
                                            'derived',
                                            htrans(<pke.2, rc.2, kemenc(sse.2, pke.2), rs.2, kempk(~skS.1), 
                                                    cts.2>)),
                                    'empty'),
                            'cfinished', 'null'),
                    htrans(<pke.2, rc.2, kemenc(sse.2, pke.2), rs.2, kempk(~skS.1), cts.2>))
  )
  ]->
   [
   State_121111111111111111111112( ~skS.1, clientfin.1, clientkem.1,
                                   decclientfin.1, decclientkem.1, CF.2, cts.2, pke.2, rc.2, rs.2, sse.2,
                                   sss.2
   )
   ]

// process: event AcceptS( );
rule (modulo E) eventAcceptS_0_121111111111111111111111[color=#40805b, issapicrule, role='S']:
   [
   State_121111111111111111111111( ~skS.1, clientfin.1, clientkem.1,
                                   decclientfin.1, decclientkem.1, CF.2, cts.2, pke.2, rc.2, rs.2, sse.2,
                                   sss.2
   )
   ]
  --[ AcceptS( ) ]->
   [
   State_1211111111111111111111111( ~skS.1, clientfin.1, clientkem.1,
                                    decclientfin.1, decclientkem.1, CF.2, cts.2, pke.2, rc.2, rs.2, sse.2,
                                    sss.2
   )
   ]

// process: out(senc(<'ServerFinished', hmac(hkdfexp(hkdfext(hkdfexp(hkdfext(hkdfexp(hkdfext('empty', 'empty'), 'derived', 'null'), sss.2), 'derived', htrans(<pke.2, rc.2, kemenc(sse.2, pke.2), rs.2, kempk(~skS.1:skey), cts.2>)), 'empty'), 'sfinished', 'null'), htrans(<pke.2, rc.2, kemenc(sse.2, pke.2), rs.2, kempk(~skS.1:skey), cts.2>)) >, hkdfexp(hkdfext(hkdfexp(hkdfext('empty', 'empty'), 'derived', 'null'), sss.2), 'sahstr', htrans(<pke.2, rc.2, kemenc(sse.2, pke.2), rs.2, kempk(~skS.1:skey), cts.2>))));
rule (modulo E) outsencServerFinishedhmachkdfexphkdfexthkdfexphkdfexthkdfexphkdfextemptyemptyderivednullsssderivedhtranspkerckemencssepkerskempkskSskeyctsemptysfinishednullhtranspkerckemencssepkerskempkskSskeyctshkdfexphkdfexthkdfexphkdfextemptyemptyderivednullssssahstrhtranspkerckemencssepkerskempkskSskeycts_0_1211111111111111111111111[color=#40805b,
                                                                                                                                                                                                                                                                                                                                                   issapicrule,
                                                                                                                                                                                                                                                                                                                                                   role='S']:
   [
   State_1211111111111111111111111( ~skS.1, clientfin.1, clientkem.1,
                                    decclientfin.1, decclientkem.1, CF.2, cts.2, pke.2, rc.2, rs.2, sse.2,
                                    sss.2
   )
   ]
  -->
   [
   State_12111111111111111111111111( ~skS.1, clientfin.1, clientkem.1,
                                     decclientfin.1, decclientkem.1, CF.2, cts.2, pke.2, rc.2, rs.2, sse.2,
                                     sss.2
   ),
   Out( senc(<'ServerFinished', 
              hmac(hkdfexp(hkdfext(hkdfexp(hkdfext(hkdfexp(hkdfext('empty', 'empty'),
                                                           'derived', 'null'),
                                                   sss.2),
                                           'derived',
                                           htrans(<pke.2, rc.2, kemenc(sse.2, pke.2), rs.2, kempk(~skS.1), 
                                                   cts.2>)),
                                   'empty'),
                           'sfinished', 'null'),
                   htrans(<pke.2, rc.2, kemenc(sse.2, pke.2), rs.2, kempk(~skS.1), cts.2>))
             >,
             hkdfexp(hkdfext(hkdfexp(hkdfext('empty', 'empty'), 'derived', 'null'),
                             sss.2),
                     'sahstr',
                     htrans(<pke.2, rc.2, kemenc(sse.2, pke.2), rs.2, kempk(~skS.1), cts.2>)))
   )
   ]

// process: 0
rule (modulo E) p_0_12111111111111111111111111[color=#40805b, issapicrule, role='S']:
   [
   State_12111111111111111111111111( ~skS.1, clientfin.1, clientkem.1,
                                     decclientfin.1, decclientkem.1, CF.2, cts.2, pke.2, rc.2, rs.2, sse.2,
                                     sss.2
   )
   ]
  -->
   [ ]

// process: 0
rule (modulo E) p_0_121111111111111111111112[color=#40805b,
                                             issapicrule, role='S']:
   [
   State_121111111111111111111112( ~skS.1, clientfin.1, clientkem.1,
                                   decclientfin.1, decclientkem.1, CF.2, cts.2, pke.2, rc.2, rs.2, sse.2,
                                   sss.2
   )
   ]
  -->
   [ ]

// process: in('compromise');
rule (modulo E) incompromise_0_121112[color=#ffffff, issapicrule, role='Process']:
   [ State_121112( ~skS.1 ), In( 'compromise' ) ]
  -->
   [ State_1211121( ~skS.1 ) ]

// process: event Compromise( );
rule (modulo E) eventCompromise_0_1211121[color=#ffffff, issapicrule, role='Process']:
   [ State_1211121( ~skS.1 ) ]
  --[ Compromise( ) ]->
   [ State_12111211( ~skS.1 ) ]

// process: out(~skS.1:skey);
rule (modulo E) outskSskey_0_12111211[color=#ffffff, issapicrule, role='Process']:
   [ State_12111211( ~skS.1 ) ]
  -->
   [ State_121112111( ~skS.1 ), Out( ~skS.1 ) ]

// process: 0
rule (modulo E) p_0_121112111[color=#ffffff, issapicrule,
                              role='Process']:
   [ State_121112111( ~skS.1 ) ] --> [ ]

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

#tamarin_dylean KEMTLS.deep as KEMTLS.Replay
