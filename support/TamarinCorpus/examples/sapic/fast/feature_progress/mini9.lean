-- The theory of `examples/sapic/fast/feature-progress/mini9.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `mini9.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory mini9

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

lemma A_or_B:
  all-traces
  "∀ #t1. (Start( ) @ #t1) ⇒ ((∃ #t2. A( ) @ #t2) ∨ (∃ #t2. B( ) @ #t2))"
/*
guarded formula characterizing all counter-examples:
"∃ #t1.
  (Start( ) @ #t1) ∧ (∀ #t2. (A( ) @ #t2) ⇒ ⊥) ∧ (∀ #t2. (B( ) @ #t2) ⇒ ⊥)"
*/
by sorry

// process: event Start( );
rule (modulo E) MessageIDRule[color=#ffffff,
                              issapicrule, role='Process']:
   [ Fr( ~mid_ ) ] --> [ MID_Receiver( ~mid_ ), MID_Sender( ~mid_ ) ]

// process: event Start( );
rule (modulo E) Init[color=#ffffff,
                     issapicrule, role='Process']:
   [ Fr( ~prog_ ) ]
  --[ ProgressFrom_( ~prog_ ), Init( ) ]->
   [ State_( ~prog_ ) ]

// process: event Start( );
rule (modulo E) eventStart_0_[color=#ffffff,
                              issapicrule, role='Process']:
   [ State_( ~prog_ ) ] --[ Start( ) ]-> [ State_1( ~prog_ ) ]

// process: 0
rule (modulo E) outrHelp_0_111[color=#ffffff, issapicrule,
                               role='Process']:
   [ MID_Sender( ~mid_111 ), State_11( ~prog_ ) ]
  --[ ProgressTo_1111( ~prog_ ), Send( ~mid_111, 'Help' ) ]->
   [ Out( 'Help' ) ]

// process: in('c',m.1);
rule (modulo E) incm_0_112[color=#ffffff,
                           issapicrule, role='Process']:
   [ State_11( ~prog_ ), In( <'c', m.1> ) ]
  --[ ChannelIn( <'c', m.1> ) ]->
   [ State_1121( ~prog_, m.1 ) ]

// process: 0
rule (modulo E) eventB_0_1121[color=#ffffff, issapicrule,
                              role='Process']:
   [ State_1121( ~prog_, m.1 ) ]
  --[ ProgressTo_11211( ~prog_ ), B( ) ]->
   [ ]

// process: |
rule (modulo E) p_0_1[color=#ffffff, issapicrule,
                      role='Process']:
   [ State_1( ~prog_ ) ]
  --[ ProgressTo_12( ~prog_ ) ]->
   [ State_11( ~prog_ ), State_12( ~prog_ ) ]

// process: in('r','Help');
rule (modulo E) inrHelp_0_12[color=#ffffff,
                             issapicrule, role='Process']:
   [
   Fr( ~prog_121 ), State_12( ~prog_ ), In( 'Help' ),
   MID_Receiver( ~mid_12 )
   ]
  --[ ProgressFrom_121( ~prog_121 ), Receive( ~mid_12, 'Help' ) ]->
   [ State_121( ~prog_, ~prog_121 ) ]

// process: 0
rule (modulo E) eventA_0_121[color=#ffffff, issapicrule,
                             role='Process']:
   [ State_121( ~prog_, ~prog_121 ) ]
  --[ ProgressTo_1211( ~prog_121 ), A( ) ]->
   [ ]

restriction single_session:
  "∀ #i #j. ((Init( ) @ #i) ∧ (Init( ) @ #j)) ⇒ (#i = #j)"
  // safety formula

restriction Progress__to_1111_or_11211:
  "∀ prog_ #t.
    (ProgressFrom_( prog_ ) @ #t) ⇒
    ((∃ #t.1. ProgressTo_1111( prog_ ) @ #t.1) ∨
     (∃ #t.1. ProgressTo_11211( prog_ ) @ #t.1))"

restriction Progress__to_12:
  "∀ prog_ #t.
    (ProgressFrom_( prog_ ) @ #t) ⇒ (∃ #t.1. ProgressTo_12( prog_ ) @ #t.1)"

restriction Progress_121_to_1211:
  "∀ prog_121 #t.
    (ProgressFrom_121( prog_121 ) @ #t) ⇒
    (∃ #t.1. ProgressTo_1211( prog_121 ) @ #t.1)"

restriction progressInit:
  "∃ #t. Init( ) @ #t"

restriction reliable:
  "∀ #i x y.
    (Send( x, y ) @ #i) ⇒ (∃ #j. (Receive( x, y ) @ #j) ∧ (#i < #j))"

/* All wellformedness checks were successful. */


end
#end_spthy

#tamarin_dylean mini9.deep as mini9.Replay
