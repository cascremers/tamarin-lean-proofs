-- The theory of `examples/sapic/fast/basic/operator-precedence-1.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `operator-precedence-1.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory OperatorPrecedencePar

begin

// Function signature and definition of the equational theory E

functions: fst/1, pair/2, snd/1
equations: fst(<x.1, x.2>) = x.1, snd(<x.1, x.2>) = x.2

heuristic: p

section{* A few test cases for operator precedence *}

lemma semicolon_binds_stronger_than_parallel:
  exists-trace
  "((∃ #c. C( ) @ #c) ∧ (¬(∃ #a. A( ) @ #a))) ∧ (¬(∃ #b. B( ) @ #b))"
/*
guarded formula characterizing all satisfying traces:
"(∃ #c. (C( ) @ #c)) ∧ (∀ #a. (A( ) @ #a) ⇒ ⊥) ∧ (∀ #b. (B( ) @ #b) ⇒ ⊥)"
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

// process: event A( );
rule (modulo E) eventA_0_1[color=#ffffff,
                           issapicrule, role='Process']:
   [ State_1( ) ] --[ A( ) ]-> [ State_11( ) ]

// process: event B( );
rule (modulo E) eventB_0_11[color=#ffffff,
                            issapicrule, role='Process']:
   [ State_11( ) ] --[ B( ) ]-> [ State_111( ) ]

// process: 0
rule (modulo E) p_0_111[color=#ffffff, issapicrule,
                        role='Process']:
   [ State_111( ) ] --> [ ]

// process: event C( );
rule (modulo E) eventC_0_2[color=#ffffff,
                           issapicrule, role='Process']:
   [ State_2( ) ] --[ C( ) ]-> [ State_21( ) ]

// process: 0
rule (modulo E) p_0_21[color=#ffffff, issapicrule,
                       role='Process']:
   [ State_21( ) ] --> [ ]

restriction single_session:
  "∀ #i #j. ((Init( ) @ #i) ∧ (Init( ) @ #j)) ⇒ (#i = #j)"
  // safety formula

/* All wellformedness checks were successful. */


end
#end_spthy

#tamarin_dylean OperatorPrecedencePar.deep as OperatorPrecedencePar.Replay
