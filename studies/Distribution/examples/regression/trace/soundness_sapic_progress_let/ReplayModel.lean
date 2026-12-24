-- The theory of `examples/regression/trace/soundness-sapic-progress-let.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `soundness-sapic-progress-let.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory SoundnessSapicProgressLet

begin

// Function signature and definition of the equational theory E

functions: fst/1, pair/2, snd/1
equations: fst(<x.1, x.2>) = x.1, snd(<x.1, x.2>) = x.2

heuristic: p

lemma recv_pair:
  all-traces "∀ x #i. (Recv( x ) @ #i) ⇒ (∃ a b. x = <a, b>)"
/*
guarded formula characterizing all counter-examples:
"∃ x #i. (Recv( x ) @ #i) ∧ ∀ a b. (x = <a, b>) ⇒ ⊥"
*/
by sorry

lemma recv_nonpair:
  exists-trace "∃ #i. Recv( 'c' ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ #i. (Recv( 'c' ) @ #i)"
*/
by sorry

lemma matching_input:
  exists-trace "∃ #i. A( 'a', 'b' ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ #i. (A( 'a', 'b' ) @ #i)"
*/
by sorry

lemma success_matches:
  all-traces
  "∀ a b #i. (A( a, b ) @ #i) ⇒ (∃ #j. (Recv( <a, b> ) @ #j) ∧ (#j < #i))"
/*
guarded formula characterizing all counter-examples:
"∃ a b #i. (A( a, b ) @ #i) ∧ ∀ #j. (Recv( <a, b> ) @ #j) ⇒ ¬(#j < #i)"
*/
by sorry

// process: in(x.1);
rule (modulo E) Init[color=#ffffff, issapicrule,
                     role='Process']:
   [ ] --[ Init( ) ]-> [ State_( ) ]

// process: in(x.1);
rule (modulo E) inx_0_[color=#ffffff, issapicrule,
                       role='Process']:
   [ Fr( ~prog_1 ), State_( ), In( x.1 ) ]
  --[ ProgressFrom_1( ~prog_1 ) ]->
   [ State_1( ~prog_1, x.1 ) ]

// process: let <a.1, b.1>=x.1
rule (modulo E) eventRecvx_0_1[color=#ffffff, issapicrule, role='Process']:
   [ State_1( ~prog_1, x.1 ) ]
  --[ Recv( x.1 ) ]->
   [ Let_111( x.1, ~prog_1, x.1 ) ]

// process: let <a.1, b.1>=x.1
rule (modulo E) letabx_1_11[color=#ffffff,
                            issapicrule, role='Process']:
   [ Let_111( <a.1, b.1>, ~prog_1, x.1 ) ]
  -->
   [ State_111( ~prog_1, a.1, b.1, x.1 ) ]

// process: 0
rule (modulo E) eventAab_0_111[color=#ffffff, issapicrule,
                               role='Process']:
   [ State_111( ~prog_1, a.1, b.1, x.1 ) ]
  --[ ProgressTo_1111( ~prog_1 ), A( a.1, b.1 ) ]->
   [ ]

restriction Restr_letabx_2_11_1:
  "∀ x #NOW.
    (Restr_letabx_2_11_1( x ) @ #NOW) ⇒ (∀ a b. (<a, b> = x) ⇒ (⊥))"
  // safety formula

// process: let <a.1, b.1>=x.1
rule (modulo E) letabx_2_11[color=#ffffff,
                            issapicrule, role='Process']:
   [ Let_111( x.1, ~prog_1, x.1 ) ]
  --[ ProgressTo_112( ~prog_1 ), Restr_letabx_2_11_1( x.1 ) ]->
   [ State_112( ~prog_1, x.1 ) ]

restriction single_session:
  "∀ #i #j. ((Init( ) @ #i) ∧ (Init( ) @ #j)) ⇒ (#i = #j)"
  // safety formula

restriction Progress_1_to_1111_or_112:
  "∀ prog_1 #t.
    (ProgressFrom_1( prog_1 ) @ #t) ⇒
    ((∃ #t.1. ProgressTo_1111( prog_1 ) @ #t.1) ∨
     (∃ #t.1. ProgressTo_112( prog_1 ) @ #t.1))"

restriction progressInit:
  "∃ #t. Init( ) @ #t"

/* All wellformedness checks were successful. */


end
#end_spthy

#tamarin_dylean SoundnessSapicProgressLet.deep as SoundnessSapicProgressLet.Replay
