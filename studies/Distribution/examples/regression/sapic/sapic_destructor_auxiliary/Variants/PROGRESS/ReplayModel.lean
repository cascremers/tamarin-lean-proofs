-- The theory of `examples/regression/sapic/sapic-destructor-auxiliary+PROGRESS.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `sapic-destructor-auxiliary+PROGRESS.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true
set_option tamarin.flags "PROGRESS"
set_option tamarin.namespaceSuffix "_PROGRESS"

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
   [ Fr( ~prog_ ) ]
  --[ ProgressFrom_( ~prog_ ), Init( ) ]->
   [ Let_1( box('ok', 'hidden'), ~prog_ ) ]

// process: let z.1=<d(box('ok', 'hidden')), 'tag'>
rule (modulo E) letzdboxokhiddentag_1_[color=#ffffff, no_derivcheck,
                                       issapicrule, role='Process']:
   [ Let_1( box(x.2, y.2), ~prog_ ) ] --> [ Let_01( x.2, ~prog_ ) ]

// process: let z.1=<d(box('ok', 'hidden')), 'tag'>
rule (modulo E) letzdboxokhiddentag_3_[color=#ffffff, issapicrule,
                                       role='Process']:
   [ Let_01( destructor.4, ~prog_ ) ]
  -->
   [ Let_02( <destructor.4, 'tag'>, ~prog_, destructor.4 ) ]

// process: let z.1=<d(box('ok', 'hidden')), 'tag'>
rule (modulo E) letzdboxokhiddentag_5_[color=#ffffff, issapicrule,
                                       role='Process']:
   [ Let_02( z.1, ~prog_, destructor.4 ) ] --> [ State_1( ~prog_, z.1 ) ]

// process: 0
rule (modulo E) eventSeenz_0_1[color=#ffffff, issapicrule,
                               role='Process']:
   [ State_1( ~prog_, z.1 ) ]
  --[ ProgressTo_11( ~prog_ ), Seen( z.1 ) ]->
   [ ]

restriction Restr_letzdboxokhiddentag_2__1:
  "∀ #NOW.
    (Restr_letzdboxokhiddentag_2__1( ) @ #NOW) ⇒
    (∀ x y. (box(x, y) = box('ok', 'hidden')) ⇒ (⊥))"
  // safety formula

// process: let z.1=<d(box('ok', 'hidden')), 'tag'>
rule (modulo E) letzdboxokhiddentag_2_[color=#ffffff, issapicrule,
                                       role='Process']:
   [ Let_1( box('ok', 'hidden'), ~prog_ ) ]
  --[ Restr_letzdboxokhiddentag_2__1( ) ]->
   [ State_2( ~prog_ ) ]

restriction Restr_letzdboxokhiddentag_4__1:
  "∀ x #NOW.
    (Restr_letzdboxokhiddentag_4__1( x ) @ #NOW) ⇒
    (∀ destructor. (destructor = x) ⇒ (⊥))"
  // safety formula

// process: let z.1=<d(box('ok', 'hidden')), 'tag'>
rule (modulo E) letzdboxokhiddentag_4_[color=#ffffff, issapicrule,
                                       role='Process']:
   [ Let_01( destructor.5, ~prog_ ) ]
  --[ Restr_letzdboxokhiddentag_4__1( destructor.5 ) ]->
   [ State_2( ~prog_ ) ]

restriction Restr_letzdboxokhiddentag_6__1:
  "∀ x #NOW.
    (Restr_letzdboxokhiddentag_6__1( x ) @ #NOW) ⇒ (∀ z. (z = x) ⇒ (⊥))"
  // safety formula

// process: let z.1=<d(box('ok', 'hidden')), 'tag'>
rule (modulo E) letzdboxokhiddentag_6_[color=#ffffff, issapicrule,
                                       role='Process']:
   [ Let_02( <destructor.4, 'tag'>, ~prog_, destructor.4 ) ]
  --[ Restr_letzdboxokhiddentag_6__1( <destructor.4, 'tag'> ) ]->
   [ State_2( ~prog_ ) ]

// process: 0
rule (modulo E) eventFailed_0_2[color=#ffffff, issapicrule,
                                role='Process']:
   [ State_2( ~prog_ ) ] --[ ProgressTo_21( ~prog_ ), Failed( ) ]-> [ ]

restriction single_session:
  "∀ #i #j. ((Init( ) @ #i) ∧ (Init( ) @ #j)) ⇒ (#i = #j)"
  // safety formula

restriction Progress__to_11_or_21:
  "∀ prog_ #t.
    (ProgressFrom_( prog_ ) @ #t) ⇒
    ((∃ #t.1. ProgressTo_11( prog_ ) @ #t.1) ∨
     (∃ #t.1. ProgressTo_21( prog_ ) @ #t.1))"

restriction progressInit:
  "∃ #t. Init( ) @ #t"

/* All wellformedness checks were successful. */


end
#end_spthy

#tamarin_dylean SapicDestructorAuxiliary_PROGRESS.deep as SapicDestructorAuxiliary_PROGRESS.Replay
