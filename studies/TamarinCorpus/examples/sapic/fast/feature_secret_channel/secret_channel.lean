-- The theory of `examples/sapic/fast/feature-secret-channel/secret-channel.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `secret-channel.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory ChannelsTestOne

begin

// Function signature and definition of the equational theory E

functions: fst/1, pair/2, pk/1, sign/2, snd/1, true/0, verify/3
equations:
    fst(<x.1, x.2>) = x.1,
    snd(<x.1, x.2>) = x.2,
    verify(sign(x.1, x.2), x.1, pk(x.2)) = true

heuristic: p

lemma secret:
  all-traces "∀ x #i. (Secret( x ) @ #i) ⇒ (¬(∃ #j. K( x ) @ #j))"
/*
guarded formula characterizing all counter-examples:
"∃ x #i. (Secret( x ) @ #i) ∧ ∃ #j. (K( x ) @ #j)"
*/
by sorry

lemma auth:
  all-traces
  "∀ x #i. (Accept( x ) @ #i) ⇒ (∃ #j. (#j < #i) ∧ (Received( x ) @ #j))"
/*
guarded formula characterizing all counter-examples:
"∃ x #i. (Accept( x ) @ #i) ∧ ∀ #j. (Received( x ) @ #j) ⇒ ¬(#j < #i)"
*/
by sorry

lemma auth2:
  all-traces
  "∀ x #i. (Accept2( x ) @ #i) ⇒ (∃ #j. (#j < #i) ∧ (Received2( x ) @ #j))"
/*
guarded formula characterizing all counter-examples:
"∃ x #i. (Accept2( x ) @ #i) ∧ ∀ #j. (Received2( x ) @ #j) ⇒ ¬(#j < #i)"
*/
by sorry

lemma accept:
  exists-trace "∃ x #i. Accept( x ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ x #i. (Accept( x ) @ #i)"
*/
by sorry

lemma accept2:
  exists-trace "∃ x #i. Accept2( x ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ x #i. (Accept2( x ) @ #i)"
*/
by sorry

// process: new skP1.1;
rule (modulo E) Init[color=#ffffff, issapicrule,
                     role='Process']:
   [ ] --[ Init( ) ]-> [ State_( ) ]

// process: new skP1.1;
rule (modulo E) newskP_0_[color=#ffffff,
                          issapicrule, role='Process']:
   [ State_( ), Fr( skP1.1 ) ] --> [ State_1( skP1.1 ) ]

// process: new skP2.1;
rule (modulo E) newskP_0_1[color=#ffffff,
                           issapicrule, role='Process']:
   [ State_1( skP1.1 ), Fr( skP2.1 ) ] --> [ State_11( skP1.1, skP2.1 ) ]

// process: new c1.1;
rule (modulo E) newc_0_11[color=#ffffff,
                          issapicrule, role='Process']:
   [ State_11( skP1.1, skP2.1 ), Fr( c1.1 ) ]
  -->
   [ State_111( c1.1, skP1.1, skP2.1 ) ]

// process: new c2.1;
rule (modulo E) newc_0_111[color=#ffffff,
                           issapicrule, role='Process']:
   [ State_111( c1.1, skP1.1, skP2.1 ), Fr( c2.1 ) ]
  -->
   [ State_1111( c1.1, c2.1, skP1.1, skP2.1 ) ]

// process: |
rule (modulo E) p_0_1111[color=#ffffff, issapicrule,
                         role='Process']:
   [ State_1111( c1.1, c2.1, skP1.1, skP2.1 ) ]
  -->
   [
   State_11111( c1.1, c2.1, skP1.1, skP2.1 ),
   State_11112( c1.1, c2.1, skP1.1, skP2.1 )
   ]

// process: |
rule (modulo E) p_0_11111[color=#ffffff, issapicrule,
                          role='Process']:
   [ State_11111( c1.1, c2.1, skP1.1, skP2.1 ) ]
  -->
   [
   State_111111( c1.1, c2.1, skP1.1, skP2.1 ),
   State_111112( c1.1, c2.1, skP1.1, skP2.1 )
   ]

// process: |
rule (modulo E) p_0_111111[color=#ffffff, issapicrule,
                           role='Process']:
   [ State_111111( c1.1, c2.1, skP1.1, skP2.1 ) ]
  -->
   [
   State_1111111( c1.1, c2.1, skP1.1, skP2.1 ),
   State_1111112( c1.1, c2.1, skP1.1, skP2.1 )
   ]

// process: |
rule (modulo E) p_0_1111111[color=#ffffff, issapicrule,
                            role='Process']:
   [ State_1111111( c1.1, c2.1, skP1.1, skP2.1 ) ]
  -->
   [
   State_11111111( c1.1, c2.1, skP1.1, skP2.1 ),
   State_11111112( c1.1, c2.1, skP1.1, skP2.1 )
   ]

// process: event Secret( skP1.1 );
rule (modulo E) eventSecretskP_0_11111111[color=#ffffff, issapicrule, role='Process']:
   [ State_11111111( c1.1, c2.1, skP1.1, skP2.1 ) ]
  --[ Secret( skP1.1 ) ]->
   [ State_111111111( c1.1, c2.1, skP1.1, skP2.1 ) ]

// process: out(c1.1,skP1.1);
rule (modulo E) outcskP_0_111111111[color=#ffffff, issapicrule, role='Process']:
   [ State_111111111( c1.1, c2.1, skP1.1, skP2.1 ) ]
  -->
   [
   Message( c1.1, skP1.1 ),
   Semistate_1111111111( c1.1, c2.1, skP1.1, skP2.1 )
   ]

// process: out(c1.1,skP1.1);
rule (modulo E) outcskP_1_111111111[color=#ffffff, issapicrule, role='Process']:
   [ Semistate_1111111111( c1.1, c2.1, skP1.1, skP2.1 ), Ack( c1.1, skP1.1 )
   ]
  -->
   [ State_1111111111( c1.1, c2.1, skP1.1, skP2.1 ) ]

// process: out(c2.1,skP2.1);
rule (modulo E) outcskP_0_1111111111[color=#ffffff, issapicrule, role='Process']:
   [ State_1111111111( c1.1, c2.1, skP1.1, skP2.1 ) ]
  -->
   [
   Message( c2.1, skP2.1 ),
   Semistate_11111111111( c1.1, c2.1, skP1.1, skP2.1 )
   ]

// process: out(c2.1,skP2.1);
rule (modulo E) outcskP_1_1111111111[color=#ffffff, issapicrule, role='Process']:
   [
   Semistate_11111111111( c1.1, c2.1, skP1.1, skP2.1 ), Ack( c2.1, skP2.1 )
   ]
  -->
   [ State_11111111111( c1.1, c2.1, skP1.1, skP2.1 ) ]

// process: 0
rule (modulo E) p_0_11111111111[color=#ffffff, issapicrule,
                                role='Process']:
   [ State_11111111111( c1.1, c2.1, skP1.1, skP2.1 ) ] --> [ ]

// process: in(sign('test', =skP1.1));
rule (modulo E) insigntestskP_0_11111112[color=#ffffff, issapicrule, role='Process']:
   [
   State_11111112( c1.1, c2.1, skP1.1, skP2.1 ), In( sign('test', skP1.1) )
   ]
  -->
   [ State_111111121( c1.1, c2.1, skP1.1, skP2.1 ) ]

// process: event Accept( skP1.1 );
rule (modulo E) eventAcceptskP_0_111111121[color=#ffffff, issapicrule, role='Process']:
   [ State_111111121( c1.1, c2.1, skP1.1, skP2.1 ) ]
  --[ Accept( skP1.1 ) ]->
   [ State_1111111211( c1.1, c2.1, skP1.1, skP2.1 ) ]

// process: 0
rule (modulo E) p_0_1111111211[color=#ffffff, issapicrule,
                               role='Process']:
   [ State_1111111211( c1.1, c2.1, skP1.1, skP2.1 ) ] --> [ ]

// process: in(sign('test', =skP2.1));
rule (modulo E) insigntestskP_0_1111112[color=#ffffff, issapicrule, role='Process']:
   [ State_1111112( c1.1, c2.1, skP1.1, skP2.1 ), In( sign('test', skP2.1) )
   ]
  -->
   [ State_11111121( c1.1, c2.1, skP1.1, skP2.1 ) ]

// process: event Accept2( skP2.1 );
rule (modulo E) eventAcceptskP_0_11111121[color=#ffffff, issapicrule, role='Process']:
   [ State_11111121( c1.1, c2.1, skP1.1, skP2.1 ) ]
  --[ Accept2( skP2.1 ) ]->
   [ State_111111211( c1.1, c2.1, skP1.1, skP2.1 ) ]

// process: 0
rule (modulo E) p_0_111111211[color=#ffffff, issapicrule,
                              role='Process']:
   [ State_111111211( c1.1, c2.1, skP1.1, skP2.1 ) ] --> [ ]

// process: in(c1.1,x.1);
rule (modulo E) incx_0_111112[color=#ffffff,
                              issapicrule, role='Process']:
   [ State_111112( c1.1, c2.1, skP1.1, skP2.1 ), Message( c1.1, x.2 ) ]
  -->
   [ Let_1111121( x.2, c1.1, c2.1, skP1.1, skP2.1 ), Ack( c1.1, x.2 ) ]

// process: in(c1.1,x.1);
rule (modulo E) incx_1_111112[color=#ffffff,
                              issapicrule, role='Process']:
   [ Let_1111121( x.1, c1.1, c2.1, skP1.1, skP2.1 ) ]
  -->
   [ State_1111121( c1.1, c2.1, skP1.1, skP2.1, x.1 ) ]

// process: event Received( x.1 );
rule (modulo E) eventReceivedx_0_1111121[color=#ffffff, issapicrule, role='Process']:
   [ State_1111121( c1.1, c2.1, skP1.1, skP2.1, x.1 ) ]
  --[ Received( x.1 ) ]->
   [ State_11111211( c1.1, c2.1, skP1.1, skP2.1, x.1 ) ]

// process: out(sign('test', x.1));
rule (modulo E) outsigntestx_0_11111211[color=#ffffff, issapicrule, role='Process']:
   [ State_11111211( c1.1, c2.1, skP1.1, skP2.1, x.1 ) ]
  -->
   [
   State_111112111( c1.1, c2.1, skP1.1, skP2.1, x.1 ),
   Out( sign('test', x.1) )
   ]

// process: 0
rule (modulo E) p_0_111112111[color=#ffffff, issapicrule,
                              role='Process']:
   [ State_111112111( c1.1, c2.1, skP1.1, skP2.1, x.1 ) ] --> [ ]

// process: in(c2.1,x.2);
rule (modulo E) incx_0_11112[color=#ffffff,
                             issapicrule, role='Process']:
   [ State_11112( c1.1, c2.1, skP1.1, skP2.1 ), Message( c2.1, x.2 ) ]
  -->
   [ Let_111121( x.2, c1.1, c2.1, skP1.1, skP2.1 ), Ack( c2.1, x.2 ) ]

// process: in(c2.1,x.2);
rule (modulo E) incx_1_11112[color=#ffffff,
                             issapicrule, role='Process']:
   [ Let_111121( x.2, c1.1, c2.1, skP1.1, skP2.1 ) ]
  -->
   [ State_111121( c1.1, c2.1, skP1.1, skP2.1, x.2 ) ]

// process: event Received2( x.2 );
rule (modulo E) eventReceivedx_0_111121[color=#ffffff, issapicrule, role='Process']:
   [ State_111121( c1.1, c2.1, skP1.1, skP2.1, x.2 ) ]
  --[ Received2( x.2 ) ]->
   [ State_1111211( c1.1, c2.1, skP1.1, skP2.1, x.2 ) ]

// process: out(sign('test', x.2));
rule (modulo E) outsigntestx_0_1111211[color=#ffffff, issapicrule, role='Process']:
   [ State_1111211( c1.1, c2.1, skP1.1, skP2.1, x.2 ) ]
  -->
   [
   State_11112111( c1.1, c2.1, skP1.1, skP2.1, x.2 ),
   Out( sign('test', x.2) )
   ]

// process: 0
rule (modulo E) p_0_11112111[color=#ffffff, issapicrule,
                             role='Process']:
   [ State_11112111( c1.1, c2.1, skP1.1, skP2.1, x.2 ) ] --> [ ]

restriction single_session:
  "∀ #i #j. ((Init( ) @ #i) ∧ (Init( ) @ #j)) ⇒ (#i = #j)"
  // safety formula

/* All wellformedness checks were successful. */


end
#end_spthy

#tamarin_dylean ChannelsTestOne.deep as ChannelsTestOne.Replay
