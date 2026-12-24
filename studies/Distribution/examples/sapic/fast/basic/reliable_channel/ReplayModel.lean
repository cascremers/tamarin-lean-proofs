-- The theory of `examples/sapic/fast/basic/reliable-channel.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `reliable-channel.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory reliableChannels

begin

// Function signature and definition of the equational theory E

functions: fst/1, h/1, pair/2, pk/1, sign/2, snd/1, true/0, verify/3
equations:
    fst(<x.1, x.2>) = x.1,
    snd(<x.1, x.2>) = x.2,
    verify(sign(x.1, x.2), x.1, pk(x.2)) = true

heuristic: p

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

lemma A_once:
  all-traces "¬(∃ #t1 #t2. ((A( ) @ #t1) ∧ (A( ) @ #t2)) ∧ (¬(#t1 = #t2)))"
/*
guarded formula characterizing all counter-examples:
"∃ #t1 #t2. (A( ) @ #t1) ∧ (A( ) @ #t2) ∧ ¬(#t1 = #t2)"
*/
by sorry

lemma B_multiple:
  exists-trace "∃ #t1 #t2. ((B( ) @ #t1) ∧ (B( ) @ #t2)) ∧ (¬(#t1 = #t2))"
/*
guarded formula characterizing all satisfying traces:
"∃ #t1 #t2. (B( ) @ #t1) ∧ (B( ) @ #t2) ∧ ¬(#t1 = #t2)"
*/
by sorry

// process: +
rule (modulo E) MessageIDRule[color=#ffffff, issapicrule,
                              role='Process']:
   [ Fr( ~mid_ ) ] --> [ MID_Receiver( ~mid_ ), MID_Sender( ~mid_ ) ]

// process: +
rule (modulo E) Init[color=#ffffff, issapicrule,
                     role='Process']:
   [ ] --[ Init( ) ]-> [ State_( ) ]

// process: in('r',m.1);
rule (modulo E) inrm_0_1[color=#ffffff,
                         issapicrule, role='Process']:
   [ State_( ), In( m.1 ), MID_Receiver( ~mid_1 ) ]
  --[ Receive( ~mid_1, m.1 ) ]->
   [ State_11( m.1 ) ]

// process: event A( );
rule (modulo E) eventA_0_11[color=#ffffff,
                            issapicrule, role='Process']:
   [ State_11( m.1 ) ] --[ A( ) ]-> [ State_111( m.1 ) ]

// process: 0
rule (modulo E) p_0_111[color=#ffffff, issapicrule,
                        role='Process']:
   [ State_111( m.1 ) ] --> [ ]

// process: !
rule (modulo E) p_0_2[color=#ffffff, issapicrule,
                      role='Process']:
   [ State_( ) ] --> [ !Semistate_21( ) ]

// process: !
rule (modulo E) p_1_2[color=#ffffff, issapicrule,
                      role='Process']:
   [ !Semistate_21( ) ] --> [ State_21( ) ]

// process: in('r',m.2);
rule (modulo E) inrm_0_21[color=#ffffff,
                          issapicrule, role='Process']:
   [ State_21( ), In( m.2 ), MID_Receiver( ~mid_21 ) ]
  --[ Receive( ~mid_21, m.2 ) ]->
   [ State_211( m.2 ) ]

// process: event B( );
rule (modulo E) eventB_0_211[color=#ffffff,
                             issapicrule, role='Process']:
   [ State_211( m.2 ) ] --[ B( ) ]-> [ State_2111( m.2 ) ]

// process: 0
rule (modulo E) p_0_2111[color=#ffffff, issapicrule,
                         role='Process']:
   [ State_2111( m.2 ) ] --> [ ]

restriction single_session:
  "∀ #i #j. ((Init( ) @ #i) ∧ (Init( ) @ #j)) ⇒ (#i = #j)"
  // safety formula

/* All wellformedness checks were successful. */


end
#end_spthy

#tamarin_dylean reliableChannels.deep as reliableChannels.Replay
