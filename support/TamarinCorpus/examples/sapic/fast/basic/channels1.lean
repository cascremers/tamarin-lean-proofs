-- The theory of `examples/sapic/fast/basic/channels1.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `channels1.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory ChannelsTestOne

begin

// Function signature and definition of the equational theory E

functions: fst/1, pair/2, snd/1
equations: fst(<x.1, x.2>) = x.1, snd(<x.1, x.2>) = x.2

heuristic: p

lemma secret:
  all-traces "∀ x #i. (Secret( x ) @ #i) ⇒ (¬(∃ #j. K( x ) @ #j))"
/*
guarded formula characterizing all counter-examples:
"∃ x #i. (Secret( x ) @ #i) ∧ ∃ #j. (K( x ) @ #j)"
*/
by sorry

lemma received:
  exists-trace "∃ x #i. Received( x ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ x #i. (Received( x ) @ #i)"
*/
by sorry

// process: new c.1;
rule (modulo E) Init[color=#ffffff, issapicrule,
                     role='Process']:
   [ ] --[ Init( ) ]-> [ State_( ) ]

// process: new c.1;
rule (modulo E) newc_0_[color=#ffffff, issapicrule,
                        role='Process']:
   [ State_( ), Fr( c.1 ) ] --> [ State_1( c.1 ) ]

// process: |
rule (modulo E) p_0_1[color=#ffffff, issapicrule,
                      role='Process']:
   [ State_1( c.1 ) ] --> [ State_11( c.1 ), State_12( c.1 ) ]

// process: P();
rule (modulo E) P_0_11[color=#ffffff, issapicrule,
                       role='Process']:
   [ State_11( c.1 ) ] --> [ State_111( c.1 ) ]

// process: new a.1;
rule (modulo E) newa_0_111[color=#6c8040,
                           issapicrule, role='P']:
   [ State_111( c.1 ), Fr( a.1 ) ] --> [ State_1111( a.1, c.1 ) ]

// process: event Secret( a.1 );
rule (modulo E) eventSecreta_0_1111[color=#6c8040, issapicrule, role='P']:
   [ State_1111( a.1, c.1 ) ]
  --[ Secret( a.1 ) ]->
   [ State_11111( a.1, c.1 ) ]

// process: out(c.1,a.1);
rule (modulo E) outca_0_11111[color=#6c8040,
                              issapicrule, role='P']:
   [ State_11111( a.1, c.1 ), In( c.1 ) ]
  -->
   [ Out( a.1 ), State_111111( a.1, c.1 ) ]

// process: out(c.1,a.1);
rule (modulo E) outca_1_11111[color=#6c8040,
                              issapicrule, role='P']:
   [ State_11111( a.1, c.1 ) ]
  -->
   [ Message( c.1, a.1 ), Semistate_111111( a.1, c.1 ) ]

// process: out(c.1,a.1);
rule (modulo E) outca_2_11111[color=#6c8040,
                              issapicrule, role='P']:
   [ Semistate_111111( a.1, c.1 ), Ack( c.1, a.1 ) ]
  -->
   [ State_111111( a.1, c.1 ) ]

// process: out(c.1);
rule (modulo E) outc_0_111111[color=#6c8040,
                              issapicrule, role='P']:
   [ State_111111( a.1, c.1 ) ]
  -->
   [ State_1111111( a.1, c.1 ), Out( c.1 ) ]

// process: 0
rule (modulo E) p_0_1111111[color=#6c8040, issapicrule,
                            role='P']:
   [ State_1111111( a.1, c.1 ) ] --> [ ]

// process: Q();
rule (modulo E) Q_0_12[color=#ffffff, issapicrule,
                       role='Process']:
   [ State_12( c.1 ) ] --> [ State_121( c.1 ) ]

// process: in(c.1,x.1);
rule (modulo E) incx_0_121[color=#807140,
                           issapicrule, role='Q']:
   [ State_121( c.1 ), Message( c.1, x.2 ) ]
  -->
   [ Let_1211( x.2, c.1 ), Ack( c.1, x.2 ) ]

// process: in(c.1,x.1);
rule (modulo E) incx_1_121[color=#807140,
                           issapicrule, role='Q']:
   [ Let_1211( x.1, c.1 ) ] --> [ State_1211( c.1, x.1 ) ]

// process: in(c.1,x.1);
rule (modulo E) incx_2_121[color=#807140,
                           issapicrule, role='Q']:
   [ State_121( c.1 ), In( <c.1, x.2> ) ] --> [ Let_1211( x.2, c.1 ) ]

// process: in(c.1,x.1);
rule (modulo E) incx_3_121[color=#807140,
                           issapicrule, role='Q']:
   [ Let_1211( x.1, c.1 ) ] --> [ State_1211( c.1, x.1 ) ]

// process: event Received( x.1 );
rule (modulo E) eventReceivedx_0_1211[color=#807140, issapicrule, role='Q']:
   [ State_1211( c.1, x.1 ) ]
  --[ Received( x.1 ) ]->
   [ State_12111( c.1, x.1 ) ]

// process: 0
rule (modulo E) p_0_12111[color=#807140, issapicrule,
                          role='Q']:
   [ State_12111( c.1, x.1 ) ] --> [ ]

restriction single_session:
  "∀ #i #j. ((Init( ) @ #i) ∧ (Init( ) @ #j)) ⇒ (#i = #j)"
  // safety formula

/* All wellformedness checks were successful. */


end
#end_spthy

#tamarin_dylean ChannelsTestOne.deep as ChannelsTestOne.Replay
