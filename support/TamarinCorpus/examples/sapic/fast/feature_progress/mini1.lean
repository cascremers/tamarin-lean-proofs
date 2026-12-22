-- The theory of `examples/sapic/fast/feature-progress/mini1.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `mini1.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory mini1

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

lemma B_impossible:
  all-traces "¬(∃ #t. B( ) @ #t)"
/*
guarded formula characterizing all counter-examples:
"∃ #t. (B( ) @ #t)"
*/
by sorry

// process: +
rule (modulo E) MessageIDRule[color=#ffffff, issapicrule,
                              role='Process']:
   [ Fr( ~mid_ ) ] --> [ MID_Receiver( ~mid_ ), MID_Sender( ~mid_ ) ]

// process: +
rule (modulo E) Init[color=#ffffff, issapicrule,
                     role='Process']:
   [ Fr( ~prog_ ) ]
  --[ ProgressFrom_( ~prog_ ), Init( ) ]->
   [ State_( ~prog_ ) ]

// process: in('r',m.1);
rule (modulo E) inrm_0_1[color=#ffffff,
                         issapicrule, role='Process']:
   [ State_( ~prog_ ), In( m.1 ), MID_Receiver( ~mid_1 ) ]
  --[ Receive( ~mid_1, m.1 ) ]->
   [ State_11( ~prog_, m.1 ) ]

// process: 0
rule (modulo E) eventA_0_11[color=#ffffff, issapicrule,
                            role='Process']:
   [ State_11( ~prog_, m.1 ) ] --[ ProgressTo_111( ~prog_ ), A( ) ]-> [ ]

// process: out('r',n.1);
rule (modulo E) newn_0_2[color=#ffffff,
                         issapicrule, role='Process']:
   [ State_( ~prog_ ), Fr( n.1 ), MID_Sender( ~mid_21 ) ]
  --[ Send( ~mid_21, n.1 ) ]->
   [ Out( n.1 ), State_211( ~prog_, n.1 ) ]

// process: 0
rule (modulo E) eventB_0_211[color=#ffffff, issapicrule,
                             role='Process']:
   [ State_211( ~prog_, n.1 ) ] --[ ProgressTo_2111( ~prog_ ), B( ) ]-> [ ]

restriction single_session:
  "∀ #i #j. ((Init( ) @ #i) ∧ (Init( ) @ #j)) ⇒ (#i = #j)"
  // safety formula

restriction Progress__to_111_or_2111:
  "∀ prog_ #t.
    (ProgressFrom_( prog_ ) @ #t) ⇒
    ((∃ #t.1. ProgressTo_111( prog_ ) @ #t.1) ∨
     (∃ #t.1. ProgressTo_2111( prog_ ) @ #t.1))"

restriction progressInit:
  "∃ #t. Init( ) @ #t"

restriction reliable:
  "∀ #i x y.
    (Send( x, y ) @ #i) ⇒ (∃ #j. (Receive( x, y ) @ #j) ∧ (#i < #j))"

/* All wellformedness checks were successful. */


end
#end_spthy

#tamarin_dylean mini1.deep as mini1.Replay
