-- The theory of `examples/sapic/fast/basic/ndc-nested-5.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `ndc-nested-5.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory nestedNDC5

begin

// Function signature and definition of the equational theory E

functions: fst/1, h/1, pair/2, pk/1, sign/2, snd/1, true/0, verify/3
equations:
    fst(<x.1, x.2>) = x.1,
    snd(<x.1, x.2>) = x.2,
    verify(sign(x.1, x.2), x.1, pk(x.2)) = true

heuristic: p

section{* small example for progression function *}

lemma A_possible:
  exists-trace "∃ #t. A( ) @ #t"
/*
guarded formula characterizing all satisfying traces:
"∃ #t. (A( ) @ #t)"
*/
by sorry

lemma B_possible:
  exists-trace "∃ #t. B( ) @ #t"
/*
guarded formula characterizing all satisfying traces:
"∃ #t. (B( ) @ #t)"
*/
by sorry

lemma C_possible:
  exists-trace "∃ #t. C( ) @ #t"
/*
guarded formula characterizing all satisfying traces:
"∃ #t. (C( ) @ #t)"
*/
by sorry

lemma D_possible:
  exists-trace "∃ #t. D( ) @ #t"
/*
guarded formula characterizing all satisfying traces:
"∃ #t. (D( ) @ #t)"
*/
by sorry

lemma E_possible:
  exists-trace "∃ #t. D( ) @ #t"
/*
guarded formula characterizing all satisfying traces:
"∃ #t. (D( ) @ #t)"
*/
by sorry

lemma oneEventAlways:
  all-traces
  "((((∃ #t. A( ) @ #t) ∨ (∃ #t. B( ) @ #t)) ∨ (∃ #t. C( ) @ #t)) ∨
    (∃ #t. D( ) @ #t)) ∨
   (∃ #t. E( ) @ #t)"
/*
guarded formula characterizing all counter-examples:
"(∀ #t. (A( ) @ #t) ⇒ ⊥) ∧
 (∀ #t. (B( ) @ #t) ⇒ ⊥) ∧
 (∀ #t. (C( ) @ #t) ⇒ ⊥) ∧
 (∀ #t. (D( ) @ #t) ⇒ ⊥) ∧
 (∀ #t. (E( ) @ #t) ⇒ ⊥)"
*/
by sorry

// process: +
rule (modulo E) MessageIDRule[color=#ffffff, issapicrule,
                              role='Process']:
   [ Fr( ~mid_ ) ] --> [ MID_Receiver( ~mid_ ), MID_Sender( ~mid_ ) ]

// process: 0
rule (modulo E) p_1_12[color=#ffffff, issapicrule,
                       role='Process']:
   [ !Semistate_121( ~prog_ ) ] --[ ProgressTo_1211( ~prog_ ), B( ) ]-> [ ]

// process: 0
rule (modulo E) p_1_21[color=#ffffff, issapicrule,
                       role='Process']:
   [ !Semistate_211( ~prog_ ) ] --[ ProgressTo_2111( ~prog_ ), C( ) ]-> [ ]

// process: !
rule (modulo E) p_1_22[color=#ffffff, issapicrule,
                       role='Process']:
   [ !Semistate_221( ~prog_ ) ] --> [ State_221( ~prog_ ) ]

// process: !
rule (modulo E) p_0_2212[color=#ffffff, issapicrule,
                         role='Process']:
   [ State_221( ~prog_ ) ] --> [ !Semistate_22121( ~prog_ ) ]

// process: 0
rule (modulo E) p_1_2212[color=#ffffff, issapicrule,
                         role='Process']:
   [ !Semistate_22121( ~prog_ ) ]
  --[ ProgressTo_221211( ~prog_ ), E( ) ]->
   [ ]

// process: 0
rule (modulo E) eventD_0_2211[color=#ffffff, issapicrule,
                              role='Process']:
   [ State_221( ~prog_ ) ] --[ ProgressTo_22111( ~prog_ ), D( ) ]-> [ ]

// process: +
rule (modulo E) Init[color=#ffffff, issapicrule,
                     role='Process']:
   [ Fr( ~prog_ ) ]
  --[ ProgressFrom_( ~prog_ ), Init( ) ]->
   [ State_( ~prog_ ) ]

// process: !
rule (modulo E) p_0_12[color=#ffffff, issapicrule,
                       role='Process']:
   [ State_( ~prog_ ) ] --> [ !Semistate_121( ~prog_ ) ]

// process: !
rule (modulo E) p_0_21[color=#ffffff, issapicrule,
                       role='Process']:
   [ State_( ~prog_ ) ] --> [ !Semistate_211( ~prog_ ) ]

// process: !
rule (modulo E) p_0_22[color=#ffffff, issapicrule,
                       role='Process']:
   [ State_( ~prog_ ) ] --> [ !Semistate_221( ~prog_ ) ]

// process: 0
rule (modulo E) eventA_0_11[color=#ffffff, issapicrule,
                            role='Process']:
   [ State_( ~prog_ ) ] --[ ProgressTo_111( ~prog_ ), A( ) ]-> [ ]

restriction single_session:
  "∀ #i #j. ((Init( ) @ #i) ∧ (Init( ) @ #j)) ⇒ (#i = #j)"
  // safety formula

restriction Progress__to_111_or_1211_or_2111_or_22111_or_221211:
  "∀ prog_ #t.
    (ProgressFrom_( prog_ ) @ #t) ⇒
    ((∃ #t.1. ProgressTo_111( prog_ ) @ #t.1) ∨
     ((∃ #t.1. ProgressTo_1211( prog_ ) @ #t.1) ∨
      ((∃ #t.1. ProgressTo_2111( prog_ ) @ #t.1) ∨
       ((∃ #t.1. ProgressTo_22111( prog_ ) @ #t.1) ∨
        (∃ #t.1. ProgressTo_221211( prog_ ) @ #t.1)))))"

restriction progressInit:
  "∃ #t. Init( ) @ #t"

/* All wellformedness checks were successful. */


end
#end_spthy

#tamarin_dylean nestedNDC5.deep as nestedNDC5.Replay
