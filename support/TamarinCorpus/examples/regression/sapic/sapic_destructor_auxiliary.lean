-- The theory of `examples/regression/sapic/sapic-destructor-auxiliary.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `sapic-destructor-auxiliary.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory SapicDestructorAuxiliary

begin

// Function signature and definition of the equational theory E

functions: box/2, d/1 [destructor], fst/1, pair/2, snd/1
equations: d(box(x, y)) = x, fst(<x.1, x.2>) = x.1, snd(<x.1, x.2>) = x.2

heuristic: p

lemma seen:
  exists-trace "∃ z #i. Seen( z ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ z #i. (Seen( z ) @ #i)"
*/
by sorry

lemma no_failure:
  all-traces "∀ #i. (Failed( ) @ #i) ⇒ (⊥)"
/*
guarded formula characterizing all counter-examples:
"∃ #i. (Failed( ) @ #i)"
*/
by sorry

// process: let z.1=<d(box('ok', 'hidden')), 'tag'>
rule (modulo E) Init[color=#ffffff, issapicrule,
                     role='Process']:
   [ ] --[ Init( ) ]-> [ State_( ) ]

// process: let z.1=<d(box('ok', 'hidden')), 'tag'>
rule (modulo E) letzdboxokhiddentag_0_[color=#ffffff, issapicrule,
                                       role='Process']:
   [ State_( ) ] --> [ Let_1( box('ok', 'hidden') ) ]

// process: let z.1=<d(box('ok', 'hidden')), 'tag'>
rule (modulo E) letzdboxokhiddentag_1_[color=#ffffff, no_derivcheck,
                                       issapicrule, role='Process']:
   [ Let_1( box(x.2, y.2) ) ] --> [ Let_01( x.2 ) ]

restriction Restr_letzdboxokhiddentag_2__1:
  "∀ #NOW.
    (Restr_letzdboxokhiddentag_2__1( ) @ #NOW) ⇒
    (∀ x y. (box(x, y) = box('ok', 'hidden')) ⇒ (⊥))"
  // safety formula

// process: let z.1=<d(box('ok', 'hidden')), 'tag'>
rule (modulo E) letzdboxokhiddentag_2_[color=#ffffff, issapicrule,
                                       role='Process']:
   [ Let_1( box('ok', 'hidden') ) ]
  --[ Restr_letzdboxokhiddentag_2__1( ) ]->
   [ State_2( ) ]

// process: let z.1=<d(box('ok', 'hidden')), 'tag'>
rule (modulo E) letzdboxokhiddentag_3_[color=#ffffff, issapicrule,
                                       role='Process']:
   [ Let_01( destructor.4 ) ]
  -->
   [ Let_02( <destructor.4, 'tag'>, destructor.4 ) ]

restriction Restr_letzdboxokhiddentag_4__1:
  "∀ x #NOW.
    (Restr_letzdboxokhiddentag_4__1( x ) @ #NOW) ⇒
    (∀ destructor. (destructor = x) ⇒ (⊥))"
  // safety formula

// process: let z.1=<d(box('ok', 'hidden')), 'tag'>
rule (modulo E) letzdboxokhiddentag_4_[color=#ffffff, issapicrule,
                                       role='Process']:
   [ Let_01( destructor.5 ) ]
  --[ Restr_letzdboxokhiddentag_4__1( destructor.5 ) ]->
   [ State_2( ) ]

// process: let z.1=<d(box('ok', 'hidden')), 'tag'>
rule (modulo E) letzdboxokhiddentag_5_[color=#ffffff, issapicrule,
                                       role='Process']:
   [ Let_02( z.1, destructor.4 ) ] --> [ State_1( z.1 ) ]

restriction Restr_letzdboxokhiddentag_6__1:
  "∀ x #NOW.
    (Restr_letzdboxokhiddentag_6__1( x ) @ #NOW) ⇒ (∀ z. (z = x) ⇒ (⊥))"
  // safety formula

// process: let z.1=<d(box('ok', 'hidden')), 'tag'>
rule (modulo E) letzdboxokhiddentag_6_[color=#ffffff, issapicrule,
                                       role='Process']:
   [ Let_02( <destructor.4, 'tag'>, destructor.4 ) ]
  --[ Restr_letzdboxokhiddentag_6__1( <destructor.4, 'tag'> ) ]->
   [ State_2( ) ]

// process: event Seen( z.1 );
rule (modulo E) eventSeenz_0_1[color=#ffffff, issapicrule, role='Process']:
   [ State_1( z.1 ) ] --[ Seen( z.1 ) ]-> [ State_11( z.1 ) ]

// process: 0
rule (modulo E) p_0_11[color=#ffffff, issapicrule,
                       role='Process']:
   [ State_11( z.1 ) ] --> [ ]

// process: event Failed( );
rule (modulo E) eventFailed_0_2[color=#ffffff, issapicrule, role='Process']:
   [ State_2( ) ] --[ Failed( ) ]-> [ State_21( ) ]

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

#tamarin_dylean SapicDestructorAuxiliary.deep as SapicDestructorAuxiliary.Replay
