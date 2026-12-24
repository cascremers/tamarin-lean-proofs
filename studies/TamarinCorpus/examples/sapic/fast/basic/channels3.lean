-- The theory of `examples/sapic/fast/basic/channels3.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `channels3.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory ChannelsTestThree

begin

// Function signature and definition of the equational theory E

functions: fst/1, pair/2, snd/1
equations: fst(<x.1, x.2>) = x.1, snd(<x.1, x.2>) = x.2

heuristic: p

lemma not_secret:
  exists-trace "∃ #i #j x. (Received( x ) @ #i) ∧ (!KU( x ) @ #j)"
/*
guarded formula characterizing all satisfying traces:
"∃ #i #j x. (Received( x ) @ #i) ∧ (!KU( x ) @ #j)"
*/
by sorry

lemma internal_comm:
  exists-trace
  "∃ x #i. (Received( x ) @ #i) ∧ (∀ y #j. (K( y ) @ #j) ⇒ (¬(x = y)))"
/*
guarded formula characterizing all satisfying traces:
"∃ x #i. (Received( x ) @ #i) ∧ ∀ y #j. (K( y ) @ #j) ⇒ ¬(x = y)"
*/
by sorry

// process: |
rule (modulo E) Init[color=#ffffff, issapicrule,
                     role='Process']:
   [ ] --[ Init( ) ]-> [ State_( ) ]

// process: |
rule (modulo E) p_0_[color=#ffffff, issapicrule,
                     role='Process']:
   [ State_( ) ] --> [ State_1( ), State_2( ) ]

// process: P();
rule (modulo E) P_0_1[color=#ffffff, issapicrule,
                      role='Process']:
   [ State_1( ) ] --> [ State_11( ) ]

// process: new a.1;
rule (modulo E) newa_0_11[color=#6c8040, issapicrule,
                          role='P']:
   [ State_11( ), Fr( a.1 ) ] --> [ State_111( a.1 ) ]

// process: out('c',a.1);
rule (modulo E) outca_0_111[color=#6c8040,
                            issapicrule, role='P']:
   [ State_111( a.1 ), In( 'c' ) ]
  --[ ChannelIn( 'c' ) ]->
   [ Out( a.1 ), State_1111( a.1 ) ]

// process: out('c',a.1);
rule (modulo E) outca_1_111[color=#6c8040,
                            issapicrule, role='P']:
   [ State_111( a.1 ) ] --> [ Message( 'c', a.1 ), Semistate_1111( a.1 ) ]

// process: out('c',a.1);
rule (modulo E) outca_2_111[color=#6c8040,
                            issapicrule, role='P']:
   [ Semistate_1111( a.1 ), Ack( 'c', a.1 ) ] --> [ State_1111( a.1 ) ]

// process: 0
rule (modulo E) p_0_1111[color=#6c8040, issapicrule,
                         role='P']:
   [ State_1111( a.1 ) ] --> [ ]

// process: Q();
rule (modulo E) Q_0_2[color=#ffffff, issapicrule,
                      role='Process']:
   [ State_2( ) ] --> [ State_21( ) ]

// process: in('c',x.1);
rule (modulo E) incx_0_21[color=#807140,
                          issapicrule, role='Q']:
   [ State_21( ), Message( 'c', x ) ] --> [ Let_211( x ), Ack( 'c', x ) ]

// process: in('c',x.1);
rule (modulo E) incx_1_21[color=#807140,
                          issapicrule, role='Q']:
   [ Let_211( x.1 ) ] --> [ State_211( x.1 ) ]

// process: in('c',x.1);
rule (modulo E) incx_2_21[color=#807140,
                          issapicrule, role='Q']:
   [ State_21( ), In( <'c', x> ) ]
  --[ ChannelIn( <'c', x> ) ]->
   [ Let_211( x ) ]

// process: in('c',x.1);
rule (modulo E) incx_3_21[color=#807140,
                          issapicrule, role='Q']:
   [ Let_211( x.1 ) ] --> [ State_211( x.1 ) ]

// process: event Received( x.1 );
rule (modulo E) eventReceivedx_0_211[color=#807140, issapicrule, role='Q']:
   [ State_211( x.1 ) ]
  --[ Received( x.1 ), Event( ) ]->
   [ State_2111( x.1 ) ]

// process: 0
rule (modulo E) p_0_2111[color=#807140, issapicrule,
                         role='Q']:
   [ State_2111( x.1 ) ] --> [ ]

restriction single_session:
  "∀ #i #j. ((Init( ) @ #i) ∧ (Init( ) @ #j)) ⇒ (#i = #j)"
  // safety formula

restriction in_event:
  "∀ x #t3.
    (ChannelIn( x ) @ #t3) ⇒
    (∃ #t2.
      (((K( x ) @ #t2) ∧ (#t2 < #t3)) ∧
       (∀ #t1. (Event( ) @ #t1) ⇒ ((#t1 < #t2) ∨ (#t3 < #t1)))) ∧
      (∀ #t1 xp.
        (K( xp ) @ #t1) ⇒ (((#t1 < #t2) ∨ (#t1 = #t2)) ∨ (#t3 < #t1))))"

/* All wellformedness checks were successful. */


end
#end_spthy

#tamarin_dylean ChannelsTestThree.deep as ChannelsTestThree.Replay
