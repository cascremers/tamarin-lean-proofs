-- The theory of `examples/regression/trace/soundness-sapic-destructor-failure-chain.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `soundness-sapic-destructor-failure-chain.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory SoundnessSapicDestructorFailureChain

begin

// Function signature and definition of the equational theory E

functions: c/1, d/1 [destructor], fst/1, pair/2, snd/1
equations: d(c(x)) = x, fst(<x.1, x.2>) = x.1, snd(<x.1, x.2>) = x.2

heuristic: p

lemma final_failure_reachable:
  exists-trace "∃ #i. Done( ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ #i. (Done( ) @ #i)"
*/
by sorry

// process: in(z.1);
rule (modulo E) Init[color=#ffffff, issapicrule,
                     role='Process']:
   [ ] --[ Init( ) ]-> [ State_( ) ]

// process: in(z.1);
rule (modulo E) inz_0_[color=#ffffff, issapicrule,
                       role='Process']:
   [ State_( ), In( z.1 ) ] --> [ State_1( z.1 ) ]

// process: let <'tag', a0.1>=d(z.1)
rule (modulo E) lettagadz_0_1[color=#ffffff, issapicrule, role='Process']:
   [ State_1( z.1 ) ] --> [ Let_11( z.1, z.1 ) ]

// process: let <'tag', a0.1>=d(z.1)
rule (modulo E) lettagadz_1_1[color=#ffffff, no_derivcheck, issapicrule,
                              role='Process']:
   [ Let_11( c(x.2), z.1 ) ] --> [ Let_101( x.2, z.1 ) ]

restriction Restr_lettagadz_2_1_1:
  "∀ x #NOW.
    (Restr_lettagadz_2_1_1( x ) @ #NOW) ⇒ (∀ x.1. (c(x.1) = x) ⇒ (⊥))"
  // safety formula

// process: let <'tag', a0.1>=d(z.1)
rule (modulo E) lettagadz_2_1[color=#ffffff, issapicrule, role='Process']:
   [ Let_11( z.1, z.1 ) ]
  --[ Restr_lettagadz_2_1_1( z.1 ) ]->
   [ State_12( z.1 ) ]

// process: let <'tag', a0.1>=d(z.1)
rule (modulo E) lettagadz_3_1[color=#ffffff, issapicrule, role='Process']:
   [ Let_101( <'tag', a0.1>, z.1 ) ] --> [ State_11( a0.1, z.1 ) ]

restriction Restr_lettagadz_4_1_1:
  "∀ x #NOW.
    (Restr_lettagadz_4_1_1( x ) @ #NOW) ⇒ (∀ a0. (<'tag', a0> = x) ⇒ (⊥))"
  // safety formula

// process: let <'tag', a0.1>=d(z.1)
rule (modulo E) lettagadz_4_1[color=#ffffff, issapicrule, role='Process']:
   [ Let_101( destructor.4, z.1 ) ]
  --[ Restr_lettagadz_4_1_1( destructor.4 ) ]->
   [ State_12( z.1 ) ]

// process: 0
rule (modulo E) p_0_11[color=#ffffff, issapicrule,
                       role='Process']:
   [ State_11( a0.1, z.1 ) ] --> [ ]

// process: let <'tag', a1.1>=d(z.1)
rule (modulo E) lettagadz_0_12[color=#ffffff, issapicrule, role='Process']:
   [ State_12( z.1 ) ] --> [ Let_121( z.1, z.1 ) ]

// process: let <'tag', a1.1>=d(z.1)
rule (modulo E) lettagadz_1_12[color=#ffffff, no_derivcheck, issapicrule,
                               role='Process']:
   [ Let_121( c(x.2), z.1 ) ] --> [ Let_1201( x.2, z.1 ) ]

restriction Restr_lettagadz_2_12_1:
  "∀ x #NOW.
    (Restr_lettagadz_2_12_1( x ) @ #NOW) ⇒ (∀ x.1. (c(x.1) = x) ⇒ (⊥))"
  // safety formula

// process: let <'tag', a1.1>=d(z.1)
rule (modulo E) lettagadz_2_12[color=#ffffff, issapicrule, role='Process']:
   [ Let_121( z.1, z.1 ) ]
  --[ Restr_lettagadz_2_12_1( z.1 ) ]->
   [ State_122( z.1 ) ]

// process: let <'tag', a1.1>=d(z.1)
rule (modulo E) lettagadz_3_12[color=#ffffff, issapicrule, role='Process']:
   [ Let_1201( <'tag', a1.1>, z.1 ) ] --> [ State_121( a1.1, z.1 ) ]

restriction Restr_lettagadz_4_12_1:
  "∀ x #NOW.
    (Restr_lettagadz_4_12_1( x ) @ #NOW) ⇒ (∀ a1. (<'tag', a1> = x) ⇒ (⊥))"
  // safety formula

// process: let <'tag', a1.1>=d(z.1)
rule (modulo E) lettagadz_4_12[color=#ffffff, issapicrule, role='Process']:
   [ Let_1201( destructor.5, z.1 ) ]
  --[ Restr_lettagadz_4_12_1( destructor.5 ) ]->
   [ State_122( z.1 ) ]

// process: 0
rule (modulo E) p_0_121[color=#ffffff, issapicrule,
                        role='Process']:
   [ State_121( a1.1, z.1 ) ] --> [ ]

// process: let <'tag', a2.1>=d(z.1)
rule (modulo E) lettagadz_0_122[color=#ffffff, issapicrule, role='Process']:
   [ State_122( z.1 ) ] --> [ Let_1221( z.1, z.1 ) ]

// process: let <'tag', a2.1>=d(z.1)
rule (modulo E) lettagadz_1_122[color=#ffffff, no_derivcheck, issapicrule,
                                role='Process']:
   [ Let_1221( c(x.2), z.1 ) ] --> [ Let_12201( x.2, z.1 ) ]

restriction Restr_lettagadz_2_122_1:
  "∀ x #NOW.
    (Restr_lettagadz_2_122_1( x ) @ #NOW) ⇒ (∀ x.1. (c(x.1) = x) ⇒ (⊥))"
  // safety formula

// process: let <'tag', a2.1>=d(z.1)
rule (modulo E) lettagadz_2_122[color=#ffffff, issapicrule, role='Process']:
   [ Let_1221( z.1, z.1 ) ]
  --[ Restr_lettagadz_2_122_1( z.1 ) ]->
   [ State_1222( z.1 ) ]

// process: let <'tag', a2.1>=d(z.1)
rule (modulo E) lettagadz_3_122[color=#ffffff, issapicrule, role='Process']:
   [ Let_12201( <'tag', a2.1>, z.1 ) ] --> [ State_1221( a2.1, z.1 ) ]

restriction Restr_lettagadz_4_122_1:
  "∀ x #NOW.
    (Restr_lettagadz_4_122_1( x ) @ #NOW) ⇒ (∀ a2. (<'tag', a2> = x) ⇒ (⊥))"
  // safety formula

// process: let <'tag', a2.1>=d(z.1)
rule (modulo E) lettagadz_4_122[color=#ffffff, issapicrule, role='Process']:
   [ Let_12201( destructor.6, z.1 ) ]
  --[ Restr_lettagadz_4_122_1( destructor.6 ) ]->
   [ State_1222( z.1 ) ]

// process: 0
rule (modulo E) p_0_1221[color=#ffffff, issapicrule,
                         role='Process']:
   [ State_1221( a2.1, z.1 ) ] --> [ ]

// process: let <'tag', a3.1>=d(z.1)
rule (modulo E) lettagadz_0_1222[color=#ffffff, issapicrule, role='Process']:
   [ State_1222( z.1 ) ] --> [ Let_12221( z.1, z.1 ) ]

// process: let <'tag', a3.1>=d(z.1)
rule (modulo E) lettagadz_1_1222[color=#ffffff, no_derivcheck, issapicrule,
                                 role='Process']:
   [ Let_12221( c(x.2), z.1 ) ] --> [ Let_122201( x.2, z.1 ) ]

restriction Restr_lettagadz_2_1222_1:
  "∀ x #NOW.
    (Restr_lettagadz_2_1222_1( x ) @ #NOW) ⇒ (∀ x.1. (c(x.1) = x) ⇒ (⊥))"
  // safety formula

// process: let <'tag', a3.1>=d(z.1)
rule (modulo E) lettagadz_2_1222[color=#ffffff, issapicrule, role='Process']:
   [ Let_12221( z.1, z.1 ) ]
  --[ Restr_lettagadz_2_1222_1( z.1 ) ]->
   [ State_12222( z.1 ) ]

// process: let <'tag', a3.1>=d(z.1)
rule (modulo E) lettagadz_3_1222[color=#ffffff, issapicrule, role='Process']:
   [ Let_122201( <'tag', a3.1>, z.1 ) ] --> [ State_12221( a3.1, z.1 ) ]

restriction Restr_lettagadz_4_1222_1:
  "∀ x #NOW.
    (Restr_lettagadz_4_1222_1( x ) @ #NOW) ⇒ (∀ a3. (<'tag', a3> = x) ⇒ (⊥))"
  // safety formula

// process: let <'tag', a3.1>=d(z.1)
rule (modulo E) lettagadz_4_1222[color=#ffffff, issapicrule, role='Process']:
   [ Let_122201( destructor.7, z.1 ) ]
  --[ Restr_lettagadz_4_1222_1( destructor.7 ) ]->
   [ State_12222( z.1 ) ]

// process: 0
rule (modulo E) p_0_12221[color=#ffffff, issapicrule,
                          role='Process']:
   [ State_12221( a3.1, z.1 ) ] --> [ ]

// process: let <'tag', a4.1>=d(z.1)
rule (modulo E) lettagadz_0_12222[color=#ffffff, issapicrule, role='Process']:
   [ State_12222( z.1 ) ] --> [ Let_122221( z.1, z.1 ) ]

// process: let <'tag', a4.1>=d(z.1)
rule (modulo E) lettagadz_1_12222[color=#ffffff, no_derivcheck, issapicrule,
                                  role='Process']:
   [ Let_122221( c(x.2), z.1 ) ] --> [ Let_1222201( x.2, z.1 ) ]

restriction Restr_lettagadz_2_12222_1:
  "∀ x #NOW.
    (Restr_lettagadz_2_12222_1( x ) @ #NOW) ⇒ (∀ x.1. (c(x.1) = x) ⇒ (⊥))"
  // safety formula

// process: let <'tag', a4.1>=d(z.1)
rule (modulo E) lettagadz_2_12222[color=#ffffff, issapicrule, role='Process']:
   [ Let_122221( z.1, z.1 ) ]
  --[ Restr_lettagadz_2_12222_1( z.1 ) ]->
   [ State_122222( z.1 ) ]

// process: let <'tag', a4.1>=d(z.1)
rule (modulo E) lettagadz_3_12222[color=#ffffff, issapicrule, role='Process']:
   [ Let_1222201( <'tag', a4.1>, z.1 ) ] --> [ State_122221( a4.1, z.1 ) ]

restriction Restr_lettagadz_4_12222_1:
  "∀ x #NOW.
    (Restr_lettagadz_4_12222_1( x ) @ #NOW) ⇒
    (∀ a4. (<'tag', a4> = x) ⇒ (⊥))"
  // safety formula

// process: let <'tag', a4.1>=d(z.1)
rule (modulo E) lettagadz_4_12222[color=#ffffff, issapicrule, role='Process']:
   [ Let_1222201( destructor.8, z.1 ) ]
  --[ Restr_lettagadz_4_12222_1( destructor.8 ) ]->
   [ State_122222( z.1 ) ]

// process: 0
rule (modulo E) p_0_122221[color=#ffffff, issapicrule,
                           role='Process']:
   [ State_122221( a4.1, z.1 ) ] --> [ ]

// process: let <'tag', a5.1>=d(z.1)
rule (modulo E) lettagadz_0_122222[color=#ffffff, issapicrule, role='Process']:
   [ State_122222( z.1 ) ] --> [ Let_1222221( z.1, z.1 ) ]

// process: let <'tag', a5.1>=d(z.1)
rule (modulo E) lettagadz_1_122222[color=#ffffff, no_derivcheck, issapicrule,
                                   role='Process']:
   [ Let_1222221( c(x.2), z.1 ) ] --> [ Let_12222201( x.2, z.1 ) ]

restriction Restr_lettagadz_2_122222_1:
  "∀ x #NOW.
    (Restr_lettagadz_2_122222_1( x ) @ #NOW) ⇒ (∀ x.1. (c(x.1) = x) ⇒ (⊥))"
  // safety formula

// process: let <'tag', a5.1>=d(z.1)
rule (modulo E) lettagadz_2_122222[color=#ffffff, issapicrule, role='Process']:
   [ Let_1222221( z.1, z.1 ) ]
  --[ Restr_lettagadz_2_122222_1( z.1 ) ]->
   [ State_1222222( z.1 ) ]

// process: let <'tag', a5.1>=d(z.1)
rule (modulo E) lettagadz_3_122222[color=#ffffff, issapicrule, role='Process']:
   [ Let_12222201( <'tag', a5.1>, z.1 ) ] --> [ State_1222221( a5.1, z.1 ) ]

restriction Restr_lettagadz_4_122222_1:
  "∀ x #NOW.
    (Restr_lettagadz_4_122222_1( x ) @ #NOW) ⇒
    (∀ a5. (<'tag', a5> = x) ⇒ (⊥))"
  // safety formula

// process: let <'tag', a5.1>=d(z.1)
rule (modulo E) lettagadz_4_122222[color=#ffffff, issapicrule, role='Process']:
   [ Let_12222201( destructor.9, z.1 ) ]
  --[ Restr_lettagadz_4_122222_1( destructor.9 ) ]->
   [ State_1222222( z.1 ) ]

// process: 0
rule (modulo E) p_0_1222221[color=#ffffff, issapicrule,
                            role='Process']:
   [ State_1222221( a5.1, z.1 ) ] --> [ ]

// process: let <'tag', a6.1>=d(z.1)
rule (modulo E) lettagadz_0_1222222[color=#ffffff, issapicrule, role='Process']:
   [ State_1222222( z.1 ) ] --> [ Let_12222221( z.1, z.1 ) ]

// process: let <'tag', a6.1>=d(z.1)
rule (modulo E) lettagadz_1_1222222[color=#ffffff, no_derivcheck, issapicrule,
                                    role='Process']:
   [ Let_12222221( c(x.2), z.1 ) ] --> [ Let_122222201( x.2, z.1 ) ]

restriction Restr_lettagadz_2_1222222_1:
  "∀ x #NOW.
    (Restr_lettagadz_2_1222222_1( x ) @ #NOW) ⇒ (∀ x.1. (c(x.1) = x) ⇒ (⊥))"
  // safety formula

// process: let <'tag', a6.1>=d(z.1)
rule (modulo E) lettagadz_2_1222222[color=#ffffff, issapicrule, role='Process']:
   [ Let_12222221( z.1, z.1 ) ]
  --[ Restr_lettagadz_2_1222222_1( z.1 ) ]->
   [ State_12222222( z.1 ) ]

// process: let <'tag', a6.1>=d(z.1)
rule (modulo E) lettagadz_3_1222222[color=#ffffff, issapicrule, role='Process']:
   [ Let_122222201( <'tag', a6.1>, z.1 ) ]
  -->
   [ State_12222221( a6.1, z.1 ) ]

restriction Restr_lettagadz_4_1222222_1:
  "∀ x #NOW.
    (Restr_lettagadz_4_1222222_1( x ) @ #NOW) ⇒
    (∀ a6. (<'tag', a6> = x) ⇒ (⊥))"
  // safety formula

// process: let <'tag', a6.1>=d(z.1)
rule (modulo E) lettagadz_4_1222222[color=#ffffff, issapicrule, role='Process']:
   [ Let_122222201( destructor.10, z.1 ) ]
  --[ Restr_lettagadz_4_1222222_1( destructor.10 ) ]->
   [ State_12222222( z.1 ) ]

// process: 0
rule (modulo E) p_0_12222221[color=#ffffff, issapicrule,
                             role='Process']:
   [ State_12222221( a6.1, z.1 ) ] --> [ ]

// process: let <'tag', a7.1>=d(z.1)
rule (modulo E) lettagadz_0_12222222[color=#ffffff, issapicrule, role='Process']:
   [ State_12222222( z.1 ) ] --> [ Let_122222221( z.1, z.1 ) ]

// process: let <'tag', a7.1>=d(z.1)
rule (modulo E) lettagadz_1_12222222[color=#ffffff, no_derivcheck, issapicrule,
                                     role='Process']:
   [ Let_122222221( c(x.2), z.1 ) ] --> [ Let_1222222201( x.2, z.1 ) ]

restriction Restr_lettagadz_2_12222222_1:
  "∀ x #NOW.
    (Restr_lettagadz_2_12222222_1( x ) @ #NOW) ⇒ (∀ x.1. (c(x.1) = x) ⇒ (⊥))"
  // safety formula

// process: let <'tag', a7.1>=d(z.1)
rule (modulo E) lettagadz_2_12222222[color=#ffffff, issapicrule, role='Process']:
   [ Let_122222221( z.1, z.1 ) ]
  --[ Restr_lettagadz_2_12222222_1( z.1 ) ]->
   [ State_122222222( z.1 ) ]

// process: let <'tag', a7.1>=d(z.1)
rule (modulo E) lettagadz_3_12222222[color=#ffffff, issapicrule, role='Process']:
   [ Let_1222222201( <'tag', a7.1>, z.1 ) ]
  -->
   [ State_122222221( a7.1, z.1 ) ]

restriction Restr_lettagadz_4_12222222_1:
  "∀ x #NOW.
    (Restr_lettagadz_4_12222222_1( x ) @ #NOW) ⇒
    (∀ a7. (<'tag', a7> = x) ⇒ (⊥))"
  // safety formula

// process: let <'tag', a7.1>=d(z.1)
rule (modulo E) lettagadz_4_12222222[color=#ffffff, issapicrule, role='Process']:
   [ Let_1222222201( destructor.11, z.1 ) ]
  --[ Restr_lettagadz_4_12222222_1( destructor.11 ) ]->
   [ State_122222222( z.1 ) ]

// process: 0
rule (modulo E) p_0_122222221[color=#ffffff, issapicrule,
                              role='Process']:
   [ State_122222221( a7.1, z.1 ) ] --> [ ]

// process: event Done( );
rule (modulo E) eventDone_0_122222222[color=#ffffff, issapicrule, role='Process']:
   [ State_122222222( z.1 ) ] --[ Done( ) ]-> [ State_1222222221( z.1 ) ]

// process: 0
rule (modulo E) p_0_1222222221[color=#ffffff, issapicrule,
                               role='Process']:
   [ State_1222222221( z.1 ) ] --> [ ]

restriction single_session:
  "∀ #i #j. ((Init( ) @ #i) ∧ (Init( ) @ #j)) ⇒ (#i = #j)"
  // safety formula

/* All wellformedness checks were successful. */


end
#end_spthy

#tamarin_dylean SoundnessSapicDestructorFailureChain.deep as SoundnessSapicDestructorFailureChain.Replay
