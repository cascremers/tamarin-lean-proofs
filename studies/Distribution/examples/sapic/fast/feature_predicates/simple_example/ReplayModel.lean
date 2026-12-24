-- The theory of `examples/sapic/fast/feature-predicates/simple_example.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `simple_example.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory SimpleIf

begin

// Function signature and definition of the equational theory E

functions: fst/1, pair/2, snd/1
equations: fst(<x.1, x.2>) = x.1, snd(<x.1, x.2>) = x.2

heuristic: p

predicate: Equal( h1, h2 )<=>h1 = h2

lemma bogus_exists:
  exists-trace "∃ #i. Bogus( ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ #i. (Bogus( ) @ #i)"
*/
by sorry

// process: new h.1;
rule (modulo E) Init[color=#ffffff, issapicrule,
                     role='Process']:
   [ ] --[ Init( ) ]-> [ State_( ) ]

// process: new h.1;
rule (modulo E) newh_0_[color=#ffffff, issapicrule,
                        role='Process']:
   [ State_( ), Fr( h.1 ) ] --> [ State_1( h.1 ) ]

restriction Restr_ifEqualhh_0_1_1:
  "∀ x #NOW x.1. (Restr_ifEqualhh_0_1_1( x, x.1 ) @ #NOW) ⇒ (x = x.1)"
  // safety formula

// process: if Equal( h.1, h.1 )
rule (modulo E) ifEqualhh_0_1[color=#ffffff, issapicrule, role='Process']:
   [ State_1( h.1 ) ]
  --[ Restr_ifEqualhh_0_1_1( h.1, h.1 ) ]->
   [ State_11( h.1 ) ]

restriction Restr_ifEqualhh_1_1_1:
  "∀ x #NOW x.1. (Restr_ifEqualhh_1_1_1( x, x.1 ) @ #NOW) ⇒ (¬(x = x.1))"
  // safety formula

// process: if Equal( h.1, h.1 )
rule (modulo E) ifEqualhh_1_1[color=#ffffff, issapicrule, role='Process']:
   [ State_1( h.1 ) ]
  --[ Restr_ifEqualhh_1_1_1( h.1, h.1 ) ]->
   [ State_12( h.1 ) ]

// process: event Bogus( );
rule (modulo E) eventBogus_0_11[color=#ffffff,
                                issapicrule, role='Process']:
   [ State_11( h.1 ) ] --[ Bogus( ) ]-> [ State_111( h.1 ) ]

// process: 0
rule (modulo E) p_0_111[color=#ffffff, issapicrule,
                        role='Process']:
   [ State_111( h.1 ) ] --> [ ]

// process: 0
rule (modulo E) p_0_12[color=#ffffff, issapicrule,
                       role='Process']:
   [ State_12( h.1 ) ] --> [ ]

restriction single_session:
  "∀ #i #j. ((Init( ) @ #i) ∧ (Init( ) @ #j)) ⇒ (#i = #j)"
  // safety formula

/* All wellformedness checks were successful. */


end
#end_spthy

#tamarin_dylean SimpleIf.deep as SimpleIf.Replay
