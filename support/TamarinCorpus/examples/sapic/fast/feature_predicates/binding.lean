-- The theory of `examples/sapic/fast/feature-predicates/binding.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `binding.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory PredicatesBinding

begin

// Function signature and definition of the equational theory E

functions: fst/1, pair/2, snd/1
equations: fst(<x.1, x.2>) = x.1, snd(<x.1, x.2>) = x.2

heuristic: p

predicate: Added( x )<=>∃ #a. (A( x ) @ #a) ∧ (#a < #NOW)

lemma C_exists:
  exists-trace "∃ #i. C( ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ #i. (C( ) @ #i)"
*/
by sorry

lemma A_before_C:
  all-traces "∀ #c. (C( ) @ #c) ⇒ (∃ #a a.1. A( a.1 ) @ #a)"
/*
guarded formula characterizing all counter-examples:
"∃ #c. (C( ) @ #c) ∧ ∀ #a a.1. (A( a.1 ) @ #a) ⇒ ⊥"
*/
by sorry

// process: new a.1;
rule (modulo E) Init[color=#ffffff, issapicrule,
                     role='Process']:
   [ ] --[ Init( ) ]-> [ State_( ) ]

// process: new a.1;
rule (modulo E) newa_0_[color=#ffffff, issapicrule,
                        role='Process']:
   [ State_( ), Fr( a.1 ) ] --> [ State_1( a.1 ) ]

// process: |
rule (modulo E) p_0_1[color=#ffffff, issapicrule,
                      role='Process']:
   [ State_1( a.1 ) ] --> [ State_11( a.1 ), State_12( a.1 ) ]

// process: event A( a.1 );
rule (modulo E) eventAa_0_11[color=#ffffff,
                             issapicrule, role='Process']:
   [ State_11( a.1 ) ] --[ A( a.1 ) ]-> [ State_111( a.1 ) ]

// process: 0
rule (modulo E) p_0_111[color=#ffffff, issapicrule,
                        role='Process']:
   [ State_111( a.1 ) ] --> [ ]

restriction Restr_ifAddeda_0_12_1:
  "∀ x #NOW.
    (Restr_ifAddeda_0_12_1( x ) @ #NOW) ⇒
    (∃ #a. (A( x ) @ #a) ∧ (#a < #NOW))"

// process: if Added( a.1 )
rule (modulo E) ifAddeda_0_12[color=#ffffff,
                              issapicrule, role='Process']:
   [ State_12( a.1 ) ]
  --[ Restr_ifAddeda_0_12_1( a.1 ) ]->
   [ State_121( a.1 ) ]

restriction Restr_ifAddeda_1_12_1:
  "∀ x #NOW.
    (Restr_ifAddeda_1_12_1( x ) @ #NOW) ⇒
    (¬(∃ #a. (A( x ) @ #a) ∧ (#a < #NOW)))"
  // safety formula

// process: if Added( a.1 )
rule (modulo E) ifAddeda_1_12[color=#ffffff,
                              issapicrule, role='Process']:
   [ State_12( a.1 ) ]
  --[ Restr_ifAddeda_1_12_1( a.1 ) ]->
   [ State_122( a.1 ) ]

// process: event C( );
rule (modulo E) eventC_0_121[color=#ffffff,
                             issapicrule, role='Process']:
   [ State_121( a.1 ) ] --[ C( ) ]-> [ State_1211( a.1 ) ]

// process: 0
rule (modulo E) p_0_1211[color=#ffffff, issapicrule,
                         role='Process']:
   [ State_1211( a.1 ) ] --> [ ]

// process: 0
rule (modulo E) p_0_122[color=#ffffff, issapicrule,
                        role='Process']:
   [ State_122( a.1 ) ] --> [ ]

restriction single_session:
  "∀ #i #j. ((Init( ) @ #i) ∧ (Init( ) @ #j)) ⇒ (#i = #j)"
  // safety formula

/* All wellformedness checks were successful. */


end
#end_spthy

#tamarin_dylean PredicatesBinding.deep as PredicatesBinding.Replay
