/- The spthy file from `U2F.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.DyLeanProof

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory U2F

begin

// Function signature and definition of the equational theory E

functions: checksign/2, fst/1, getmess/1, pair/2, pk/1, sign/2, snd/1,
           succ/1
equations:
    checksign(sign(m, k), pk(k)) = m,
    fst(<x.1, x.2>) = x.1,
    getmess(sign(m, k)) = m,
    snd(<x.1, x.2>) = x.2

heuristic: p

lemma auth [reuse, use_induction]:
  all-traces
  "∀ #i cnt.
    (ServerAccept( cnt ) @ #i) ⇒ (∃ #j cntb. UserInit( cntb ) @ #j)"
/*
guarded formula characterizing all counter-examples:
"∃ #i cnt.
  (ServerAccept( cnt ) @ #i) ∧ ∀ #j cntb. (UserInit( cntb ) @ #j) ⇒ ⊥"
*/
by sorry

// process: new ~tls.1:channel;
rule (modulo E) Init[color=#ffffff,
                     issapicrule, role='Process']:
   [ ] --[ Init( ) ]-> [ State_( ) ]

// process: new ~tls.1:channel;
rule (modulo E) newtlschannel_0_[color=#ffffff, issapicrule, role='Process']:
   [ State_( ), Fr( ~tls.1 ) ] --> [ State_1( ~tls.1 ) ]

// process: new ~u2f.1:channel;
rule (modulo E) newufchannel_0_1[color=#ffffff, issapicrule, role='Process']:
   [ State_1( ~tls.1 ), Fr( ~u2f.1 ) ] --> [ State_11( ~tls.1, ~u2f.1 ) ]

// process: new ~kb.1:channel;
rule (modulo E) newkbchannel_0_11[color=#ffffff, issapicrule, role='Process']:
   [ State_11( ~tls.1, ~u2f.1 ), Fr( ~kb.1 ) ]
  -->
   [ State_111( ~kb.1, ~tls.1, ~u2f.1 ) ]

// process: new ~btn.1:channel;
rule (modulo E) newbtnchannel_0_111[color=#ffffff, issapicrule, role='Process']:
   [ State_111( ~kb.1, ~tls.1, ~u2f.1 ), Fr( ~btn.1 ) ]
  -->
   [ State_1111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1 ) ]

// process: new log.1;
rule (modulo E) newlog_0_1111[color=#ffffff,
                              issapicrule, role='Process']:
   [ State_1111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1 ), Fr( log.1 ) ]
  -->
   [ State_11111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, log.1 ) ]

// process: new pass.1;
rule (modulo E) newpass_0_11111[color=#ffffff,
                                issapicrule, role='Process']:
   [ State_11111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, log.1 ), Fr( pass.1 ) ]
  -->
   [ State_111111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, log.1, pass.1 ) ]

// process: new u2fkey.1;
rule (modulo E) newufkey_0_111111[color=#ffffff,
                                  issapicrule, role='Process']:
   [
   State_111111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, log.1, pass.1 ),
   Fr( u2fkey.1 )
   ]
  -->
   [ State_1111111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, log.1, pass.1, u2fkey.1 )
   ]

// process: insert 'EvToken','zero';
rule (modulo E) insertEvTokenzero_0_1111111[color=#ffffff, issapicrule, role='Process']:
   [ State_1111111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, log.1, pass.1, u2fkey.1 )
   ]
  --[ Insert( 'EvToken', 'zero' ) ]->
   [
   State_11111111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, log.1, pass.1, u2fkey.1 )
   ]

// process: insert 'EvServer','zero';
rule (modulo E) insertEvServerzero_0_11111111[color=#ffffff, issapicrule,
                                              role='Process']:
   [
   State_11111111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, log.1, pass.1, u2fkey.1 )
   ]
  --[ Insert( 'EvServer', 'zero' ) ]->
   [
   State_111111111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, log.1, pass.1, u2fkey.1 )
   ]

// process: !
rule (modulo E) p_0_111111111[color=#ffffff, issapicrule,
                              role='Process']:
   [
   State_111111111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, log.1, pass.1, u2fkey.1 )
   ]
  -->
   [
   !Semistate_1111111111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, log.1, pass.1,
                          u2fkey.1
   )
   ]

// process: !
rule (modulo E) p_1_111111111[color=#ffffff, issapicrule,
                              role='Process']:
   [
   !Semistate_1111111111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, log.1, pass.1,
                          u2fkey.1
   )
   ]
  -->
   [
   State_1111111111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, log.1, pass.1, u2fkey.1
   )
   ]

// process: |
rule (modulo E) p_0_1111111111[color=#ffffff, issapicrule,
                               role='Process']:
   [
   State_1111111111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, log.1, pass.1, u2fkey.1
   )
   ]
  -->
   [
   State_11111111111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, log.1, pass.1, u2fkey.1
   ),
   State_11111111112( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, log.1, pass.1, u2fkey.1
   )
   ]

// process: |
rule (modulo E) p_0_11111111111[color=#ffffff, issapicrule,
                                role='Process']:
   [
   State_11111111111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, log.1, pass.1, u2fkey.1
   )
   ]
  -->
   [
   State_111111111111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, log.1, pass.1,
                       u2fkey.1
   ),
   State_111111111112( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, log.1, pass.1,
                       u2fkey.1
   )
   ]

// process: |
rule (modulo E) p_0_111111111111[color=#ffffff, issapicrule,
                                 role='Process']:
   [
   State_111111111111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, log.1, pass.1,
                       u2fkey.1
   )
   ]
  -->
   [
   State_1111111111111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, log.1, pass.1,
                        u2fkey.1
   ),
   State_1111111111112( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, log.1, pass.1,
                        u2fkey.1
   )
   ]

// process: S(~tls.1:channel, log.1, pass.1, pk(u2fkey.1));
rule (modulo E) Stlschannellogpasspkufkey_0_1111111111111[color=#ffffff,
                                                          issapicrule, role='Process']:
   [
   State_1111111111111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, log.1, pass.1,
                        u2fkey.1
   )
   ]
  -->
   [
   State_11111111111111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, log.1, pass.1,
                         u2fkey.1
   )
   ]

// process: in(~tls.1:channel,<=log.1, =pass.1>);
rule (modulo E) intlschannellogpass_0_11111111111111[color=#40805b,
                                                     issapicrule, role='S']:
   [
   State_11111111111111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, log.1, pass.1,
                         u2fkey.1
   ),
   Message( ~tls.1, x.2 )
   ]
  -->
   [
   Let_111111111111111( x.2, ~btn.1, ~kb.1, ~tls.1, ~u2f.1, log.1, pass.1,
                        u2fkey.1
   ),
   Ack( ~tls.1, x.2 )
   ]

// process: in(~tls.1:channel,<=log.1, =pass.1>);
rule (modulo E) intlschannellogpass_1_11111111111111[color=#40805b,
                                                     issapicrule, role='S']:
   [
   Let_111111111111111( <log.1, pass.1>, ~btn.1, ~kb.1, ~tls.1, ~u2f.1,
                        log.1, pass.1, u2fkey.1
   )
   ]
  -->
   [
   State_111111111111111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, log.1, pass.1,
                          u2fkey.1
   )
   ]

// process: new chall.1:bitstring;
rule (modulo E) newchallbitstring_0_111111111111111[color=#40805b, issapicrule, role='S']:
   [
   State_111111111111111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, log.1, pass.1,
                          u2fkey.1
   ),
   Fr( chall.1 )
   ]
  -->
   [
   State_1111111111111111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, chall.1, log.1,
                           pass.1, u2fkey.1
   )
   ]

// process: out(~tls.1:channel,chall.1:bitstring);
rule (modulo E) outtlschannelchallbitstring_0_1111111111111111[color=#40805b,
                                                               issapicrule, role='S']:
   [
   State_1111111111111111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, chall.1, log.1,
                           pass.1, u2fkey.1
   )
   ]
  -->
   [
   Message( ~tls.1, chall.1 ),
   Semistate_11111111111111111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, chall.1,
                                log.1, pass.1, u2fkey.1
   )
   ]

// process: out(~tls.1:channel,chall.1:bitstring);
rule (modulo E) outtlschannelchallbitstring_1_1111111111111111[color=#40805b,
                                                               issapicrule, role='S']:
   [
   Semistate_11111111111111111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, chall.1,
                                log.1, pass.1, u2fkey.1
   ),
   Ack( ~tls.1, chall.1 )
   ]
  -->
   [
   State_11111111111111111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, chall.1, log.1,
                            pass.1, u2fkey.1
   )
   ]

// process: in(~tls.1:channel,signed.1:bitstring);
rule (modulo E) intlschannelsignedbitstring_0_11111111111111111[color=#40805b,
                                                                issapicrule, role='S']:
   [
   State_11111111111111111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, chall.1, log.1,
                            pass.1, u2fkey.1
   ),
   Message( ~tls.1, x.2 )
   ]
  -->
   [
   Let_111111111111111111( x.2, ~btn.1, ~kb.1, ~tls.1, ~u2f.1, chall.1,
                           log.1, pass.1, u2fkey.1
   ),
   Ack( ~tls.1, x.2 )
   ]

// process: in(~tls.1:channel,signed.1:bitstring);
rule (modulo E) intlschannelsignedbitstring_1_11111111111111111[color=#40805b,
                                                                issapicrule, role='S']:
   [
   Let_111111111111111111( signed.1, ~btn.1, ~kb.1, ~tls.1, ~u2f.1, chall.1,
                           log.1, pass.1, u2fkey.1
   )
   ]
  -->
   [
   State_111111111111111111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, chall.1, log.1,
                             pass.1, signed.1, u2fkey.1
   )
   ]

// process: if checksign(signed.1:bitstring, pk(u2fkey.1))=<log.1, pass.1, chall.1:bitstring>
rule (modulo E) ifchecksignsignedbitstringpkufkeylogpasschallbitstring_0_111111111111111111[color=#40805b,
                                                                                            issapicrule,
                                                                                            role='S']:
   [
   State_111111111111111111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, chall.1, log.1,
                             pass.1, signed.1, u2fkey.1
   )
   ]
  --[
  Pred_Eq( checksign(signed.1, pk(u2fkey.1)), <log.1, pass.1, chall.1> )
  ]->
   [
   State_1111111111111111111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, chall.1, log.1,
                              pass.1, signed.1, u2fkey.1
   )
   ]

// process: if checksign(signed.1:bitstring, pk(u2fkey.1))=<log.1, pass.1, chall.1:bitstring>
rule (modulo E) ifchecksignsignedbitstringpkufkeylogpasschallbitstring_1_111111111111111111[color=#40805b,
                                                                                            issapicrule,
                                                                                            role='S']:
   [
   State_111111111111111111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, chall.1, log.1,
                             pass.1, signed.1, u2fkey.1
   )
   ]
  --[
  Pred_Not_Eq( checksign(signed.1, pk(u2fkey.1)), <log.1, pass.1, chall.1>
  )
  ]->
   [
   State_1111111111111111112( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, chall.1, log.1,
                              pass.1, signed.1, u2fkey.1
   )
   ]

// process: lock 'EvServer';
rule (modulo E) lockEvServer_0_1111111111111111111[color=#40805b, issapicrule, role='S']:
   [
   State_1111111111111111111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, chall.1, log.1,
                              pass.1, signed.1, u2fkey.1
   ),
   Fr( lock )
   ]
  --[ Lock_0( '0', lock, 'EvServer' ), Lock( '0', lock, 'EvServer' ) ]->
   [
   State_11111111111111111111( lock, ~btn.1, ~kb.1, ~tls.1, ~u2f.1, chall.1,
                               log.1, pass.1, signed.1, u2fkey.1
   )
   ]

// process: lookup 'EvServer' as cnt.1
rule (modulo E) lookupEvServerascnt_0_11111111111111111111[color=#40805b,
                                                           no_derivcheck, issapicrule, role='S']:
   [
   State_11111111111111111111( lock, ~btn.1, ~kb.1, ~tls.1, ~u2f.1, chall.1,
                               log.1, pass.1, signed.1, u2fkey.1
   )
   ]
  --[ IsIn( 'EvServer', cnt.1 ) ]->
   [
   State_111111111111111111111( lock, ~btn.1, ~kb.1, ~tls.1, ~u2f.1,
                                chall.1, cnt.1, log.1, pass.1, signed.1, u2fkey.1
   )
   ]

// process: lookup 'EvServer' as cnt.1
rule (modulo E) lookupEvServerascnt_1_11111111111111111111[color=#40805b,
                                                           no_derivcheck, issapicrule, role='S']:
   [
   State_11111111111111111111( lock, ~btn.1, ~kb.1, ~tls.1, ~u2f.1, chall.1,
                               log.1, pass.1, signed.1, u2fkey.1
   )
   ]
  --[ IsNotSet( 'EvServer' ) ]->
   [
   State_111111111111111111112( lock, ~btn.1, ~kb.1, ~tls.1, ~u2f.1,
                                chall.1, log.1, pass.1, signed.1, u2fkey.1
   )
   ]

// process: event ServerAccept( cnt.1 );
rule (modulo E) eventServerAcceptcnt_0_111111111111111111111[color=#40805b,
                                                             issapicrule, role='S']:
   [
   State_111111111111111111111( lock, ~btn.1, ~kb.1, ~tls.1, ~u2f.1,
                                chall.1, cnt.1, log.1, pass.1, signed.1, u2fkey.1
   )
   ]
  --[ ServerAccept( cnt.1 ) ]->
   [
   State_1111111111111111111111( lock, ~btn.1, ~kb.1, ~tls.1, ~u2f.1,
                                 chall.1, cnt.1, log.1, pass.1, signed.1, u2fkey.1
   )
   ]

// process: insert 'EvServer',succ(cnt.1);
rule (modulo E) insertEvServersucccnt_0_1111111111111111111111[color=#40805b,
                                                               issapicrule, role='S']:
   [
   State_1111111111111111111111( lock, ~btn.1, ~kb.1, ~tls.1, ~u2f.1,
                                 chall.1, cnt.1, log.1, pass.1, signed.1, u2fkey.1
   )
   ]
  --[ Insert( 'EvServer', succ(cnt.1) ) ]->
   [
   State_11111111111111111111111( lock, ~btn.1, ~kb.1, ~tls.1, ~u2f.1,
                                  chall.1, cnt.1, log.1, pass.1, signed.1, u2fkey.1
   )
   ]

// process: unlock 'EvServer';
rule (modulo E) unlockEvServer_0_11111111111111111111111[color=#40805b, issapicrule, role='S']:
   [
   State_11111111111111111111111( lock, ~btn.1, ~kb.1, ~tls.1, ~u2f.1,
                                  chall.1, cnt.1, log.1, pass.1, signed.1, u2fkey.1
   )
   ]
  --[ Unlock_0( '0', lock, 'EvServer' ), Unlock( '0', lock, 'EvServer' )
  ]->
   [
   State_111111111111111111111111( lock, ~btn.1, ~kb.1, ~tls.1, ~u2f.1,
                                   chall.1, cnt.1, log.1, pass.1, signed.1, u2fkey.1
   )
   ]

// process: 0
rule (modulo E) p_0_111111111111111111111111[color=#40805b,
                                             issapicrule, role='S']:
   [
   State_111111111111111111111111( lock, ~btn.1, ~kb.1, ~tls.1, ~u2f.1,
                                   chall.1, cnt.1, log.1, pass.1, signed.1, u2fkey.1
   )
   ]
  -->
   [ ]

// process: 0
rule (modulo E) p_0_111111111111111111112[color=#40805b,
                                          issapicrule, role='S']:
   [
   State_111111111111111111112( lock, ~btn.1, ~kb.1, ~tls.1, ~u2f.1,
                                chall.1, log.1, pass.1, signed.1, u2fkey.1
   )
   ]
  -->
   [ ]

// process: 0
rule (modulo E) p_0_1111111111111111112[color=#40805b,
                                        issapicrule, role='S']:
   [
   State_1111111111111111112( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, chall.1, log.1,
                              pass.1, signed.1, u2fkey.1
   )
   ]
  -->
   [ ]

// process: P(~tls.1:channel, ~u2f.1:channel, ~kb.1:channel);
rule (modulo E) Ptlschannelufchannelkbchannel_0_1111111111112[color=#ffffff,
                                                              issapicrule, role='Process']:
   [
   State_1111111111112( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, log.1, pass.1,
                        u2fkey.1
   )
   ]
  -->
   [
   State_11111111111121( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, log.1, pass.1,
                         u2fkey.1
   )
   ]

// process: in(~kb.1:channel,<lg.1:bitstring, pss.1:bitstring>);
rule (modulo E) inkbchannellgbitstringpssbitstring_0_11111111111121[color=#6c8040,
                                                                    issapicrule, role='P']:
   [
   State_11111111111121( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, log.1, pass.1,
                         u2fkey.1
   ),
   Message( ~kb.1, x.2 )
   ]
  -->
   [
   Let_111111111111211( x.2, ~btn.1, ~kb.1, ~tls.1, ~u2f.1, log.1, pass.1,
                        u2fkey.1
   ),
   Ack( ~kb.1, x.2 )
   ]

// process: in(~kb.1:channel,<lg.1:bitstring, pss.1:bitstring>);
rule (modulo E) inkbchannellgbitstringpssbitstring_1_11111111111121[color=#6c8040,
                                                                    issapicrule, role='P']:
   [
   Let_111111111111211( <lg.1, pss.1>, ~btn.1, ~kb.1, ~tls.1, ~u2f.1, log.1,
                        pass.1, u2fkey.1
   )
   ]
  -->
   [
   State_111111111111211( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, lg.1, log.1,
                          pass.1, pss.1, u2fkey.1
   )
   ]

// process: out(~tls.1:channel,<lg.1:bitstring, pss.1:bitstring>);
rule (modulo E) outtlschannellgbitstringpssbitstring_0_111111111111211[color=#6c8040,
                                                                       issapicrule, role='P']:
   [
   State_111111111111211( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, lg.1, log.1,
                          pass.1, pss.1, u2fkey.1
   )
   ]
  -->
   [
   Message( ~tls.1, <lg.1, pss.1> ),
   Semistate_1111111111112111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, lg.1, log.1,
                               pass.1, pss.1, u2fkey.1
   )
   ]

// process: out(~tls.1:channel,<lg.1:bitstring, pss.1:bitstring>);
rule (modulo E) outtlschannellgbitstringpssbitstring_1_111111111111211[color=#6c8040,
                                                                       issapicrule, role='P']:
   [
   Semistate_1111111111112111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, lg.1, log.1,
                               pass.1, pss.1, u2fkey.1
   ),
   Ack( ~tls.1, <lg.1, pss.1> )
   ]
  -->
   [
   State_1111111111112111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, lg.1, log.1,
                           pass.1, pss.1, u2fkey.1
   )
   ]

// process: in(~tls.1:channel,chall.2:bitstring);
rule (modulo E) intlschannelchallbitstring_0_1111111111112111[color=#6c8040,
                                                              issapicrule, role='P']:
   [
   State_1111111111112111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, lg.1, log.1,
                           pass.1, pss.1, u2fkey.1
   ),
   Message( ~tls.1, x.2 )
   ]
  -->
   [
   Let_11111111111121111( x.2, ~btn.1, ~kb.1, ~tls.1, ~u2f.1, lg.1, log.1,
                          pass.1, pss.1, u2fkey.1
   ),
   Ack( ~tls.1, x.2 )
   ]

// process: in(~tls.1:channel,chall.2:bitstring);
rule (modulo E) intlschannelchallbitstring_1_1111111111112111[color=#6c8040,
                                                              issapicrule, role='P']:
   [
   Let_11111111111121111( chall.2, ~btn.1, ~kb.1, ~tls.1, ~u2f.1, lg.1,
                          log.1, pass.1, pss.1, u2fkey.1
   )
   ]
  -->
   [
   State_11111111111121111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, lg.1, log.1,
                            pass.1, pss.1, u2fkey.1, chall.2
   )
   ]

// process: out(~u2f.1:channel,<lg.1:bitstring, pss.1:bitstring, chall.2:bitstring>);
rule (modulo E) outufchannellgbitstringpssbitstringchallbitstring_0_11111111111121111[color=#6c8040,
                                                                                      issapicrule, role='P']:
   [
   State_11111111111121111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, lg.1, log.1,
                            pass.1, pss.1, u2fkey.1, chall.2
   )
   ]
  -->
   [
   Message( ~u2f.1, <lg.1, pss.1, chall.2> ),
   Semistate_111111111111211111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, lg.1, log.1,
                                 pass.1, pss.1, u2fkey.1, chall.2
   )
   ]

// process: out(~u2f.1:channel,<lg.1:bitstring, pss.1:bitstring, chall.2:bitstring>);
rule (modulo E) outufchannellgbitstringpssbitstringchallbitstring_1_11111111111121111[color=#6c8040,
                                                                                      issapicrule, role='P']:
   [
   Semistate_111111111111211111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, lg.1, log.1,
                                 pass.1, pss.1, u2fkey.1, chall.2
   ),
   Ack( ~u2f.1, <lg.1, pss.1, chall.2> )
   ]
  -->
   [
   State_111111111111211111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, lg.1, log.1,
                             pass.1, pss.1, u2fkey.1, chall.2
   )
   ]

// process: in(~u2f.1:channel,signed.2:bitstring);
rule (modulo E) inufchannelsignedbitstring_0_111111111111211111[color=#6c8040,
                                                                issapicrule, role='P']:
   [
   State_111111111111211111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, lg.1, log.1,
                             pass.1, pss.1, u2fkey.1, chall.2
   ),
   Message( ~u2f.1, x.3 )
   ]
  -->
   [
   Let_1111111111112111111( x.3, ~btn.1, ~kb.1, ~tls.1, ~u2f.1, lg.1, log.1,
                            pass.1, pss.1, u2fkey.1, chall.2
   ),
   Ack( ~u2f.1, x.3 )
   ]

// process: in(~u2f.1:channel,signed.2:bitstring);
rule (modulo E) inufchannelsignedbitstring_1_111111111111211111[color=#6c8040,
                                                                issapicrule, role='P']:
   [
   Let_1111111111112111111( signed.2, ~btn.1, ~kb.1, ~tls.1, ~u2f.1, lg.1,
                            log.1, pass.1, pss.1, u2fkey.1, chall.2
   )
   ]
  -->
   [
   State_1111111111112111111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, lg.1, log.1,
                              pass.1, pss.1, u2fkey.1, chall.2, signed.2
   )
   ]

// process: out(~tls.1:channel,signed.2:bitstring);
rule (modulo E) outtlschannelsignedbitstring_0_1111111111112111111[color=#6c8040,
                                                                   issapicrule, role='P']:
   [
   State_1111111111112111111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, lg.1, log.1,
                              pass.1, pss.1, u2fkey.1, chall.2, signed.2
   )
   ]
  -->
   [
   Message( ~tls.1, signed.2 ),
   Semistate_11111111111121111111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, lg.1,
                                   log.1, pass.1, pss.1, u2fkey.1, chall.2, signed.2
   )
   ]

// process: out(~tls.1:channel,signed.2:bitstring);
rule (modulo E) outtlschannelsignedbitstring_1_1111111111112111111[color=#6c8040,
                                                                   issapicrule, role='P']:
   [
   Semistate_11111111111121111111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, lg.1,
                                   log.1, pass.1, pss.1, u2fkey.1, chall.2, signed.2
   ),
   Ack( ~tls.1, signed.2 )
   ]
  -->
   [
   State_11111111111121111111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, lg.1, log.1,
                               pass.1, pss.1, u2fkey.1, chall.2, signed.2
   )
   ]

// process: 0
rule (modulo E) p_0_11111111111121111111[color=#6c8040,
                                         issapicrule, role='P']:
   [
   State_11111111111121111111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, lg.1, log.1,
                               pass.1, pss.1, u2fkey.1, chall.2, signed.2
   )
   ]
  -->
   [ ]

// process: T(~u2f.1:channel, ~btn.1:channel, u2fkey.1);
rule (modulo E) Tufchannelbtnchannelufkey_0_111111111112[color=#ffffff,
                                                         issapicrule, role='Process']:
   [
   State_111111111112( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, log.1, pass.1,
                       u2fkey.1
   )
   ]
  -->
   [
   State_1111111111121( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, log.1, pass.1,
                        u2fkey.1
   )
   ]

// process: in(~u2f.1:channel,payload.1:bitstring);
rule (modulo E) inufchannelpayloadbitstring_0_1111111111121[color=#405080,
                                                            issapicrule, role='T']:
   [
   State_1111111111121( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, log.1, pass.1,
                        u2fkey.1
   ),
   Message( ~u2f.1, x.2 )
   ]
  -->
   [
   Let_11111111111211( x.2, ~btn.1, ~kb.1, ~tls.1, ~u2f.1, log.1, pass.1,
                       u2fkey.1
   ),
   Ack( ~u2f.1, x.2 )
   ]

// process: in(~u2f.1:channel,payload.1:bitstring);
rule (modulo E) inufchannelpayloadbitstring_1_1111111111121[color=#405080,
                                                            issapicrule, role='T']:
   [
   Let_11111111111211( payload.1, ~btn.1, ~kb.1, ~tls.1, ~u2f.1, log.1,
                       pass.1, u2fkey.1
   )
   ]
  -->
   [
   State_11111111111211( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, log.1, pass.1,
                         payload.1, u2fkey.1
   )
   ]

// process: out(~btn.1:channel,'askpress');
rule (modulo E) outbtnchannelaskpress_0_11111111111211[color=#405080, issapicrule,
                                                       role='T']:
   [
   State_11111111111211( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, log.1, pass.1,
                         payload.1, u2fkey.1
   )
   ]
  -->
   [
   Message( ~btn.1, 'askpress' ),
   Semistate_111111111112111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, log.1, pass.1,
                              payload.1, u2fkey.1
   )
   ]

// process: out(~btn.1:channel,'askpress');
rule (modulo E) outbtnchannelaskpress_1_11111111111211[color=#405080, issapicrule,
                                                       role='T']:
   [
   Semistate_111111111112111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, log.1, pass.1,
                              payload.1, u2fkey.1
   ),
   Ack( ~btn.1, 'askpress' )
   ]
  -->
   [
   State_111111111112111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, log.1, pass.1,
                          payload.1, u2fkey.1
   )
   ]

// process: in(~btn.1:channel,'pressed');
rule (modulo E) inbtnchannelpressed_0_111111111112111[color=#405080, issapicrule,
                                                      role='T']:
   [
   State_111111111112111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, log.1, pass.1,
                          payload.1, u2fkey.1
   ),
   Message( ~btn.1, x.2 )
   ]
  -->
   [
   Let_1111111111121111( x.2, ~btn.1, ~kb.1, ~tls.1, ~u2f.1, log.1, pass.1,
                         payload.1, u2fkey.1
   ),
   Ack( ~btn.1, x.2 )
   ]

// process: in(~btn.1:channel,'pressed');
rule (modulo E) inbtnchannelpressed_1_111111111112111[color=#405080, issapicrule,
                                                      role='T']:
   [
   Let_1111111111121111( 'pressed', ~btn.1, ~kb.1, ~tls.1, ~u2f.1, log.1,
                         pass.1, payload.1, u2fkey.1
   )
   ]
  -->
   [
   State_1111111111121111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, log.1, pass.1,
                           payload.1, u2fkey.1
   )
   ]

// process: out(~u2f.1:channel,sign(payload.1:bitstring, u2fkey.1));
rule (modulo E) outufchannelsignpayloadbitstringufkey_0_1111111111121111[color=#405080,
                                                                         issapicrule, role='T']:
   [
   State_1111111111121111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, log.1, pass.1,
                           payload.1, u2fkey.1
   )
   ]
  -->
   [
   Message( ~u2f.1, sign(payload.1, u2fkey.1) ),
   Semistate_11111111111211111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, log.1,
                                pass.1, payload.1, u2fkey.1
   )
   ]

// process: out(~u2f.1:channel,sign(payload.1:bitstring, u2fkey.1));
rule (modulo E) outufchannelsignpayloadbitstringufkey_1_1111111111121111[color=#405080,
                                                                         issapicrule, role='T']:
   [
   Semistate_11111111111211111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, log.1,
                                pass.1, payload.1, u2fkey.1
   ),
   Ack( ~u2f.1, sign(payload.1, u2fkey.1) )
   ]
  -->
   [
   State_11111111111211111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, log.1, pass.1,
                            payload.1, u2fkey.1
   )
   ]

// process: 0
rule (modulo E) p_0_11111111111211111[color=#405080,
                                      issapicrule, role='T']:
   [
   State_11111111111211111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, log.1, pass.1,
                            payload.1, u2fkey.1
   )
   ]
  -->
   [ ]

// process: U(~kb.1:channel, ~btn.1:channel, log.1, pass.1);
rule (modulo E) Ukbchannelbtnchannellogpass_0_11111111112[color=#ffffff,
                                                          issapicrule, role='Process']:
   [
   State_11111111112( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, log.1, pass.1, u2fkey.1
   )
   ]
  -->
   [
   State_111111111121( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, log.1, pass.1,
                       u2fkey.1
   )
   ]

// process: lock 'EvToken';
rule (modulo E) lockEvToken_0_111111111121[color=#804067, issapicrule, role='U']:
   [
   State_111111111121( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, log.1, pass.1,
                       u2fkey.1
   ),
   Fr( lock.1 )
   ]
  --[ Lock_1( '1', lock.1, 'EvToken' ), Lock( '1', lock.1, 'EvToken' ) ]->
   [
   State_1111111111211( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, lock.1, log.1,
                        pass.1, u2fkey.1
   )
   ]

// process: lookup 'EvToken' as cnt.2
rule (modulo E) lookupEvTokenascnt_0_1111111111211[color=#804067, no_derivcheck,
                                                   issapicrule, role='U']:
   [
   State_1111111111211( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, lock.1, log.1,
                        pass.1, u2fkey.1
   )
   ]
  --[ IsIn( 'EvToken', cnt.2 ) ]->
   [
   State_11111111112111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, lock.1, log.1,
                         pass.1, u2fkey.1, cnt.2
   )
   ]

// process: lookup 'EvToken' as cnt.2
rule (modulo E) lookupEvTokenascnt_1_1111111111211[color=#804067, no_derivcheck,
                                                   issapicrule, role='U']:
   [
   State_1111111111211( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, lock.1, log.1,
                        pass.1, u2fkey.1
   )
   ]
  --[ IsNotSet( 'EvToken' ) ]->
   [
   State_11111111112112( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, lock.1, log.1,
                         pass.1, u2fkey.1
   )
   ]

// process: event UserInit( cnt.2 );
rule (modulo E) eventUserInitcnt_0_11111111112111[color=#804067, issapicrule, role='U']:
   [
   State_11111111112111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, lock.1, log.1,
                         pass.1, u2fkey.1, cnt.2
   )
   ]
  --[ UserInit( cnt.2 ) ]->
   [
   State_111111111121111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, lock.1, log.1,
                          pass.1, u2fkey.1, cnt.2
   )
   ]

// process: insert 'EvToken',succ(cnt.2);
rule (modulo E) insertEvTokensucccnt_0_111111111121111[color=#804067, issapicrule,
                                                       role='U']:
   [
   State_111111111121111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, lock.1, log.1,
                          pass.1, u2fkey.1, cnt.2
   )
   ]
  --[ Insert( 'EvToken', succ(cnt.2) ) ]->
   [
   State_1111111111211111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, lock.1, log.1,
                           pass.1, u2fkey.1, cnt.2
   )
   ]

// process: unlock 'EvToken';
rule (modulo E) unlockEvToken_0_1111111111211111[color=#804067, issapicrule, role='U']:
   [
   State_1111111111211111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, lock.1, log.1,
                           pass.1, u2fkey.1, cnt.2
   )
   ]
  --[ Unlock_1( '1', lock.1, 'EvToken' ), Unlock( '1', lock.1, 'EvToken' )
  ]->
   [
   State_11111111112111111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, lock.1, log.1,
                            pass.1, u2fkey.1, cnt.2
   )
   ]

// process: out(~kb.1:channel,<log.1, pass.1>);
rule (modulo E) outkbchannellogpass_0_11111111112111111[color=#804067,
                                                        issapicrule, role='U']:
   [
   State_11111111112111111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, lock.1, log.1,
                            pass.1, u2fkey.1, cnt.2
   )
   ]
  -->
   [
   Message( ~kb.1, <log.1, pass.1> ),
   Semistate_111111111121111111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, lock.1,
                                 log.1, pass.1, u2fkey.1, cnt.2
   )
   ]

// process: out(~kb.1:channel,<log.1, pass.1>);
rule (modulo E) outkbchannellogpass_1_11111111112111111[color=#804067,
                                                        issapicrule, role='U']:
   [
   Semistate_111111111121111111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, lock.1,
                                 log.1, pass.1, u2fkey.1, cnt.2
   ),
   Ack( ~kb.1, <log.1, pass.1> )
   ]
  -->
   [
   State_111111111121111111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, lock.1, log.1,
                             pass.1, u2fkey.1, cnt.2
   )
   ]

// process: in(~btn.1:channel,'askpress');
rule (modulo E) inbtnchannelaskpress_0_111111111121111111[color=#804067,
                                                          issapicrule, role='U']:
   [
   State_111111111121111111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, lock.1, log.1,
                             pass.1, u2fkey.1, cnt.2
   ),
   Message( ~btn.1, x.3 )
   ]
  -->
   [
   Let_1111111111211111111( x.3, ~btn.1, ~kb.1, ~tls.1, ~u2f.1, lock.1,
                            log.1, pass.1, u2fkey.1, cnt.2
   ),
   Ack( ~btn.1, x.3 )
   ]

// process: in(~btn.1:channel,'askpress');
rule (modulo E) inbtnchannelaskpress_1_111111111121111111[color=#804067,
                                                          issapicrule, role='U']:
   [
   Let_1111111111211111111( 'askpress', ~btn.1, ~kb.1, ~tls.1, ~u2f.1,
                            lock.1, log.1, pass.1, u2fkey.1, cnt.2
   )
   ]
  -->
   [
   State_1111111111211111111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, lock.1, log.1,
                              pass.1, u2fkey.1, cnt.2
   )
   ]

// process: out(~btn.1:channel,'pressed');
rule (modulo E) outbtnchannelpressed_0_1111111111211111111[color=#804067,
                                                           issapicrule, role='U']:
   [
   State_1111111111211111111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, lock.1, log.1,
                              pass.1, u2fkey.1, cnt.2
   )
   ]
  -->
   [
   Message( ~btn.1, 'pressed' ),
   Semistate_11111111112111111111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, lock.1,
                                   log.1, pass.1, u2fkey.1, cnt.2
   )
   ]

// process: out(~btn.1:channel,'pressed');
rule (modulo E) outbtnchannelpressed_1_1111111111211111111[color=#804067,
                                                           issapicrule, role='U']:
   [
   Semistate_11111111112111111111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, lock.1,
                                   log.1, pass.1, u2fkey.1, cnt.2
   ),
   Ack( ~btn.1, 'pressed' )
   ]
  -->
   [
   State_11111111112111111111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, lock.1, log.1,
                               pass.1, u2fkey.1, cnt.2
   )
   ]

// process: 0
rule (modulo E) p_0_11111111112111111111[color=#804067,
                                         issapicrule, role='U']:
   [
   State_11111111112111111111( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, lock.1, log.1,
                               pass.1, u2fkey.1, cnt.2
   )
   ]
  -->
   [ ]

// process: 0
rule (modulo E) p_0_11111111112112[color=#804067,
                                   issapicrule, role='U']:
   [
   State_11111111112112( ~btn.1, ~kb.1, ~tls.1, ~u2f.1, lock.1, log.1,
                         pass.1, u2fkey.1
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

/* All wellformedness checks were successful. */


end
#end_spthy

#tamarin_dylean U2F.deep as U2F.Model
namespace U2F.Model
#tamarin_model_correspondence
#tamarin_model_lemmas U2F.deep
end U2F.Model
