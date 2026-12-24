-- The theory of `examples/sapic/fast/basic/match_new.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `match_new.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory Test

begin

// Function signature and definition of the equational theory E

functions: fst/1, pair/2, snd/1
equations: fst(<x.1, x.2>) = x.1, snd(<x.1, x.2>) = x.2

heuristic: p

lemma no_acceptP:
  all-traces "¬(∃ #i. AcceptP( ) @ #i)"
/*
guarded formula characterizing all counter-examples:
"∃ #i. (AcceptP( ) @ #i)"
*/
by sorry

lemma acceptQ:
  exists-trace "∃ #i. AcceptQ( ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ #i. (AcceptQ( ) @ #i)"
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

// process: in(c.1);
rule (modulo E) inc_0_11[color=#6c8040, issapicrule,
                         role='P']:
   [ State_11( ), In( c.1 ) ] --> [ State_111( c.1 ) ]

// process: new a.1;
rule (modulo E) newa_0_111[color=#6c8040,
                           issapicrule, role='P']:
   [ State_111( c.1 ), Fr( a.1 ) ] --> [ State_1111( a.1, c.1 ) ]

// process: in(<<=a.1, 'test'>, 'toto'>);
rule (modulo E) inatesttoto_0_1111[color=#6c8040, issapicrule, role='P']:
   [ State_1111( a.1, c.1 ), In( <<a.1, 'test'>, 'toto'> ) ]
  -->
   [ State_11111( a.1, c.1 ) ]

// process: event AcceptP( );
rule (modulo E) eventAcceptP_0_11111[color=#6c8040, issapicrule, role='P']:
   [ State_11111( a.1, c.1 ) ]
  --[ AcceptP( ) ]->
   [ State_111111( a.1, c.1 ) ]

// process: 0
rule (modulo E) p_0_111111[color=#6c8040, issapicrule,
                           role='P']:
   [ State_111111( a.1, c.1 ) ] --> [ ]

// process: Q();
rule (modulo E) Q_0_2[color=#ffffff, issapicrule,
                      role='Process']:
   [ State_2( ) ] --> [ State_21( ) ]

// process: in(c.2);
rule (modulo E) inc_0_21[color=#807140, issapicrule,
                         role='Q']:
   [ State_21( ), In( c.2 ) ] --> [ State_211( c.2 ) ]

// process: in(<<=c.2, 'test'>, 'toto'>);
rule (modulo E) inctesttoto_0_211[color=#807140, issapicrule, role='Q']:
   [ State_211( c.2 ), In( <<c.2, 'test'>, 'toto'> ) ]
  -->
   [ State_2111( c.2 ) ]

// process: event AcceptQ( );
rule (modulo E) eventAcceptQ_0_2111[color=#807140, issapicrule, role='Q']:
   [ State_2111( c.2 ) ] --[ AcceptQ( ) ]-> [ State_21111( c.2 ) ]

// process: 0
rule (modulo E) p_0_21111[color=#807140, issapicrule,
                          role='Q']:
   [ State_21111( c.2 ) ] --> [ ]

restriction single_session:
  "∀ #i #j. ((Init( ) @ #i) ∧ (Init( ) @ #j)) ⇒ (#i = #j)"
  // safety formula

/* All wellformedness checks were successful. */


end
#end_spthy

#tamarin_dylean Test.deep as Test.Replay
