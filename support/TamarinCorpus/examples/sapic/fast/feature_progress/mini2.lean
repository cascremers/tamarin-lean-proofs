-- The theory of `examples/sapic/fast/feature-progress/mini2.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `mini2.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory mini2

begin

// Function signature and definition of the equational theory E

functions: fst/1, h/1, pair/2, pk/1, sign/2, snd/1, true/0, verify/3
equations:
    fst(<x.1, x.2>) = x.1,
    snd(<x.1, x.2>) = x.2,
    verify(sign(x.1, x.2), x.1, pk(x.2)) = true

heuristic: p

section{* small example for progression function *}

lemma A_impossible:
  all-traces "¬(∃ #t. A( ) @ #t)"
/*
guarded formula characterizing all counter-examples:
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

// process: new k.1;
rule (modulo E) MessageIDRule[color=#ffffff,
                              issapicrule, role='Process']:
   [ Fr( ~mid_ ) ] --> [ MID_Receiver( ~mid_ ), MID_Sender( ~mid_ ) ]

// process: new k.1;
rule (modulo E) Init[color=#ffffff, issapicrule,
                     role='Process']:
   [ Fr( ~prog_ ) ]
  --[ ProgressFrom_( ~prog_ ), Init( ) ]->
   [ State_( ~prog_ ) ]

// process: new k.1;
rule (modulo E) newk_0_[color=#ffffff, issapicrule,
                        role='Process']:
   [ State_( ~prog_ ), Fr( k.1 ) ]
  --[ ProgressTo_1( ~prog_ ) ]->
   [ State_1( ~prog_, k.1 ) ]

// process: in('r',sign(m.1, =k.1));
rule (modulo E) inrsignmk_0_11[color=#ffffff, issapicrule, role='Process']:
   [
   Fr( ~prog_111 ), State_1( ~prog_, k.1 ), In( sign(m.1, k.1) ),
   MID_Receiver( ~mid_11 )
   ]
  --[ ProgressFrom_111( ~prog_111 ), Receive( ~mid_11, sign(m.1, k.1) ) ]->
   [ State_111( ~prog_, ~prog_111, k.1, m.1 ) ]

// process: 0
rule (modulo E) eventA_0_111[color=#ffffff, issapicrule,
                             role='Process']:
   [ State_111( ~prog_, ~prog_111, k.1, m.1 ) ]
  --[ ProgressTo_1111( ~prog_111 ), A( ) ]->
   [ ]

// process: in('r',m.2);
rule (modulo E) inrm_0_12[color=#ffffff,
                          issapicrule, role='Process']:
   [
   Fr( ~prog_121 ), State_1( ~prog_, k.1 ), In( m.2 ),
   MID_Receiver( ~mid_12 )
   ]
  --[ ProgressFrom_121( ~prog_121 ), Receive( ~mid_12, m.2 ) ]->
   [ State_121( ~prog_, ~prog_121, k.1, m.2 ) ]

// process: out('c',m.2);
rule (modulo E) outcm_0_121[color=#ffffff,
                            issapicrule, role='Process']:
   [ State_121( ~prog_, ~prog_121, k.1, m.2 ), In( 'c' ) ]
  --[ ChannelIn( 'c' ) ]->
   [ State_1211( ~prog_, ~prog_121, k.1, m.2 ), Out( m.2 ) ]

// process: 0
rule (modulo E) eventB_0_1211[color=#ffffff, issapicrule,
                              role='Process']:
   [ State_1211( ~prog_, ~prog_121, k.1, m.2 ) ]
  --[ ProgressTo_12111( ~prog_121 ), B( ) ]->
   [ ]

restriction single_session:
  "∀ #i #j. ((Init( ) @ #i) ∧ (Init( ) @ #j)) ⇒ (#i = #j)"
  // safety formula

restriction Progress__to_1:
  "∀ prog_ #t.
    (ProgressFrom_( prog_ ) @ #t) ⇒ (∃ #t.1. ProgressTo_1( prog_ ) @ #t.1)"

restriction Progress_111_to_1111:
  "∀ prog_111 #t.
    (ProgressFrom_111( prog_111 ) @ #t) ⇒
    (∃ #t.1. ProgressTo_1111( prog_111 ) @ #t.1)"

restriction Progress_121_to_12111:
  "∀ prog_121 #t.
    (ProgressFrom_121( prog_121 ) @ #t) ⇒
    (∃ #t.1. ProgressTo_12111( prog_121 ) @ #t.1)"

restriction progressInit:
  "∃ #t. Init( ) @ #t"

/* All wellformedness checks were successful. */


end
#end_spthy

#tamarin_dylean mini2.deep as mini2.Replay
