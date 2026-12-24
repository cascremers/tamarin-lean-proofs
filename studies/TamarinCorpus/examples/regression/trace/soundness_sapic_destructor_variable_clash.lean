-- The theory of `examples/regression/trace/soundness-sapic-destructor-variable-clash.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `soundness-sapic-destructor-variable-clash.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory SoundnessSapicDestructorVariableClash

begin

// Function signature and definition of the equational theory E

functions: adec/2 [destructor], aenc/2, fst/1, pair/2, pk/1, snd/1
equations:
    adec(aenc(x.1, pk(x.2)), x.2) = x.1,
    fst(<x.1, x.2>) = x.1,
    snd(<x.1, x.2>) = x.2

heuristic: p

lemma dec_reach:
  exists-trace "∃ #i. Dec( 's' ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ #i. (Dec( 's' ) @ #i)"
*/
by sorry

lemma no_dec:
  all-traces "∀ m #i. (Dec( m ) @ #i) ⇒ (⊥)"
/*
guarded formula characterizing all counter-examples:
"∃ m #i. (Dec( m ) @ #i)"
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

// process: A();
rule (modulo E) A_0_1[color=#ffffff, issapicrule,
                      role='Process']:
   [ State_1( ) ] --> [ State_11( ) ]

// process: in(x.1);
rule (modulo E) inx_0_11[color=#804046, issapicrule,
                         role='A']:
   [ State_11( ), In( x.1 ) ] --> [ State_111( x.1 ) ]

// process: event Dummy( x.1 );
rule (modulo E) eventDummyx_0_111[color=#804046, issapicrule, role='A']:
   [ State_111( x.1 ) ] --[ Dummy( x.1 ) ]-> [ State_1111( x.1 ) ]

// process: 0
rule (modulo E) p_0_1111[color=#804046, issapicrule,
                         role='A']:
   [ State_1111( x.1 ) ] --> [ ]

// process: B();
rule (modulo E) B_0_2[color=#ffffff, issapicrule,
                      role='Process']:
   [ State_2( ) ] --> [ State_21( ) ]

// process: new sk.1;
rule (modulo E) newsk_0_21[color=#628040,
                           issapicrule, role='B']:
   [ State_21( ), Fr( sk.1 ) ] --> [ State_211( sk.1 ) ]

// process: out(pk(sk.1));
rule (modulo E) outpksk_0_211[color=#628040,
                              issapicrule, role='B']:
   [ State_211( sk.1 ) ] --> [ State_2111( sk.1 ), Out( pk(sk.1) ) ]

// process: in(x.2);
rule (modulo E) inx_0_2111[color=#628040,
                           issapicrule, role='B']:
   [ State_2111( sk.1 ), In( x.2 ) ] --> [ State_21111( sk.1, x.2 ) ]

// process: let m.1=adec(x.2, sk.1)
rule (modulo E) letmadecxsk_0_21111[color=#628040, issapicrule, role='B']:
   [ State_21111( sk.1, x.2 ) ] --> [ Let_211111( <x.2, sk.1>, sk.1, x.2 ) ]

// process: let m.1=adec(x.2, sk.1)
rule (modulo E) letmadecxsk_1_21111[color=#628040, no_derivcheck, issapicrule, role='B']:
   [ Let_211111( <aenc(x.3, pk(x.4)), x.4>, sk.1, x.2 ) ]
  -->
   [ Let_2111101( x.3, sk.1, x.2 ) ]

restriction Restr_letmadecxsk_2_21111_1:
  "∀ x #NOW.
    (Restr_letmadecxsk_2_21111_1( x ) @ #NOW) ⇒
    (∀ x.1 x.2. (<aenc(x.1, pk(x.2)), x.2> = x) ⇒ (⊥))"
  // safety formula

// process: let m.1=adec(x.2, sk.1)
rule (modulo E) letmadecxsk_2_21111[color=#628040, issapicrule, role='B']:
   [ Let_211111( <x.2, sk.1>, sk.1, x.2 ) ]
  --[ Restr_letmadecxsk_2_21111_1( <x.2, sk.1> ) ]->
   [ State_211112( sk.1, x.2 ) ]

// process: let m.1=adec(x.2, sk.1)
rule (modulo E) letmadecxsk_3_21111[color=#628040, issapicrule, role='B']:
   [ Let_2111101( m.1, sk.1, x.2 ) ] --> [ State_211111( m.1, sk.1, x.2 ) ]

restriction Restr_letmadecxsk_4_21111_1:
  "∀ x #NOW.
    (Restr_letmadecxsk_4_21111_1( x ) @ #NOW) ⇒ (∀ m. (m = x) ⇒ (⊥))"
  // safety formula

// process: let m.1=adec(x.2, sk.1)
rule (modulo E) letmadecxsk_4_21111[color=#628040, issapicrule, role='B']:
   [ Let_2111101( destructor.5, sk.1, x.2 ) ]
  --[ Restr_letmadecxsk_4_21111_1( destructor.5 ) ]->
   [ State_211112( sk.1, x.2 ) ]

// process: event Dec( m.1 );
rule (modulo E) eventDecm_0_211111[color=#628040, issapicrule, role='B']:
   [ State_211111( m.1, sk.1, x.2 ) ]
  --[ Dec( m.1 ) ]->
   [ State_2111111( m.1, sk.1, x.2 ) ]

// process: 0
rule (modulo E) p_0_2111111[color=#628040, issapicrule,
                            role='B']:
   [ State_2111111( m.1, sk.1, x.2 ) ] --> [ ]

// process: event Fail( );
rule (modulo E) eventFail_0_211112[color=#628040, issapicrule, role='B']:
   [ State_211112( sk.1, x.2 ) ]
  --[ Fail( ) ]->
   [ State_2111121( sk.1, x.2 ) ]

// process: 0
rule (modulo E) p_0_2111121[color=#628040, issapicrule,
                            role='B']:
   [ State_2111121( sk.1, x.2 ) ] --> [ ]

restriction single_session:
  "∀ #i #j. ((Init( ) @ #i) ∧ (Init( ) @ #j)) ⇒ (#i = #j)"
  // safety formula

/* All wellformedness checks were successful. */


end
#end_spthy

#tamarin_dylean SoundnessSapicDestructorVariableClash.deep as SoundnessSapicDestructorVariableClash.Replay
