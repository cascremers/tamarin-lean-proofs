-- The theory of `examples/regression/trace/sapic-lookup-destructor-progress+NESTED.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `sapic-lookup-destructor-progress+NESTED.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true
set_option tamarin.flags "NESTED"
set_option tamarin.namespaceSuffix "_NESTED"

theory SapicLookupDestructorProgress

begin

// Function signature and definition of the equational theory E

functions: box/1, fst/1, pair/2, snd/1, unbox/1 [destructor]
equations:
    fst(<x.1, x.2>) = x.1,
    snd(<x.1, x.2>) = x.2,
    unbox(box(<x, y>)) = <x, y>

heuristic: p

lemma reachable:
  exists-trace "∃ #i. Seen( 'value', 'value' ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ #i. (Seen( 'value', 'value' ) @ #i)"
*/
by sorry

lemma value_preserved:
  all-traces
  "∀ a b #i. (Seen( a, b ) @ #i) ⇒ ((a = 'value') ∧ (b = 'value'))"
/*
guarded formula characterizing all counter-examples:
"∃ a b #i. (Seen( a, b ) @ #i) ∧ ((¬(a = 'value')) ∨ (¬(b = 'value')))"
*/
by sorry

// process: insert 'cell','value';
rule (modulo E) Init[color=#ffffff,
                     issapicrule, role='Process']:
   [ Fr( ~prog_ ) ]
  --[ ProgressFrom_( ~prog_ ), Init( ) ]->
   [ State_( ~prog_ ) ]

// process: insert 'cell','value';
rule (modulo E) insertcellvalue_0_[color=#ffffff, issapicrule, role='Process']:
   [ State_( ~prog_ ) ]
  --[ Insert( 'cell', 'value' ) ]->
   [ State_1( ~prog_ ) ]

// process: lookup 'cell' as v.1
rule (modulo E) lookupcellasv_0_1[color=#ffffff, no_derivcheck, issapicrule,
                                  role='Process']:
   [ State_1( ~prog_ ) ]
  --[ IsIn( 'cell', v.1 ) ]->
   [ Let_111( box(<v.1, v.1>), ~prog_, v.1 ) ]

// process: let <a.1, b.1>=unbox(box(unbox(box(<v.1, v.1>))))
rule (modulo E) letabunboxboxunboxboxvv_1_11[color=#ffffff,
                                             no_derivcheck, issapicrule, role='Process']:
   [ Let_111( box(<x.2, y.2>), ~prog_, v.1 ) ]
  -->
   [ Let_1101( <x.2, y.2>, ~prog_, v.1 ) ]

// process: let <a.1, b.1>=unbox(box(unbox(box(<v.1, v.1>))))
rule (modulo E) letabunboxboxunboxboxvv_3_11[color=#ffffff,
                                             issapicrule, role='Process']:
   [ Let_1101( destructor.4, ~prog_, v.1 ) ]
  -->
   [ Let_1102( box(destructor.4), ~prog_, v.1, destructor.4 ) ]

// process: let <a.1, b.1>=unbox(box(unbox(box(<v.1, v.1>))))
rule (modulo E) letabunboxboxunboxboxvv_5_11[color=#ffffff,
                                             no_derivcheck, issapicrule, role='Process']:
   [ Let_1102( box(<x.2, y.2>), ~prog_, v.1, destructor.4 ) ]
  -->
   [ Let_1103( <x.2, y.2>, ~prog_, v.1 ) ]

// process: let <a.1, b.1>=unbox(box(unbox(box(<v.1, v.1>))))
rule (modulo E) letabunboxboxunboxboxvv_7_11[color=#ffffff,
                                             issapicrule, role='Process']:
   [ Let_1103( <a.1, b.1>, ~prog_, v.1 ) ]
  -->
   [ State_111( ~prog_, a.1, b.1, v.1 ) ]

// process: 0
rule (modulo E) eventSeenab_0_111[color=#ffffff,
                                  issapicrule, role='Process']:
   [ State_111( ~prog_, a.1, b.1, v.1 ) ]
  --[ ProgressTo_1111( ~prog_ ), Seen( a.1, b.1 ) ]->
   [ ]

restriction Restr_letabunboxboxunboxboxvv_2_11_1:
  "∀ x #NOW.
    (Restr_letabunboxboxunboxboxvv_2_11_1( x ) @ #NOW) ⇒
    (∀ x.1 y. (box(<x.1, y>) = x) ⇒ (⊥))"
  // safety formula

// process: let <a.1, b.1>=unbox(box(unbox(box(<v.1, v.1>))))
rule (modulo E) letabunboxboxunboxboxvv_2_11[color=#ffffff,
                                             issapicrule, role='Process']:
   [ Let_111( box(<v.1, v.1>), ~prog_, v.1 ) ]
  --[
  ProgressTo_112( ~prog_ ),
  Restr_letabunboxboxunboxboxvv_2_11_1( box(<v.1, v.1>) )
  ]->
   [ State_112( ~prog_, v.1 ) ]

restriction Restr_letabunboxboxunboxboxvv_4_11_1:
  "∀ x #NOW.
    (Restr_letabunboxboxunboxboxvv_4_11_1( x ) @ #NOW) ⇒
    (∀ destructor. (destructor = x) ⇒ (⊥))"
  // safety formula

// process: let <a.1, b.1>=unbox(box(unbox(box(<v.1, v.1>))))
rule (modulo E) letabunboxboxunboxboxvv_4_11[color=#ffffff,
                                             issapicrule, role='Process']:
   [ Let_1101( destructor.5, ~prog_, v.1 ) ]
  --[
  ProgressTo_112( ~prog_ ),
  Restr_letabunboxboxunboxboxvv_4_11_1( destructor.5 )
  ]->
   [ State_112( ~prog_, v.1 ) ]

restriction Restr_letabunboxboxunboxboxvv_6_11_1:
  "∀ x #NOW.
    (Restr_letabunboxboxunboxboxvv_6_11_1( x ) @ #NOW) ⇒
    (∀ x.1 y. (box(<x.1, y>) = x) ⇒ (⊥))"
  // safety formula

// process: let <a.1, b.1>=unbox(box(unbox(box(<v.1, v.1>))))
rule (modulo E) letabunboxboxunboxboxvv_6_11[color=#ffffff,
                                             issapicrule, role='Process']:
   [ Let_1102( box(destructor.4), ~prog_, v.1, destructor.4 ) ]
  --[
  ProgressTo_112( ~prog_ ),
  Restr_letabunboxboxunboxboxvv_6_11_1( box(destructor.4) )
  ]->
   [ State_112( ~prog_, v.1 ) ]

restriction Restr_letabunboxboxunboxboxvv_8_11_1:
  "∀ x #NOW.
    (Restr_letabunboxboxunboxboxvv_8_11_1( x ) @ #NOW) ⇒
    (∀ a b. (<a, b> = x) ⇒ (⊥))"
  // safety formula

// process: let <a.1, b.1>=unbox(box(unbox(box(<v.1, v.1>))))
rule (modulo E) letabunboxboxunboxboxvv_8_11[color=#ffffff,
                                             issapicrule, role='Process']:
   [ Let_1103( destructor.6, ~prog_, v.1 ) ]
  --[
  ProgressTo_112( ~prog_ ),
  Restr_letabunboxboxunboxboxvv_8_11_1( destructor.6 )
  ]->
   [ State_112( ~prog_, v.1 ) ]

// process: lookup 'cell' as v.1
rule (modulo E) lookupcellasv_1_1[color=#ffffff, no_derivcheck, issapicrule,
                                  role='Process']:
   [ State_1( ~prog_ ) ]
  --[ ProgressTo_12( ~prog_ ), IsNotSet( 'cell' ) ]->
   [ ]

restriction set_in:
  "∀ x y #t3.
    (IsIn( x, y ) @ #t3) ⇒
    (∃ #t2.
      ((Insert( x, y ) @ #t2) ∧ (#t2 < #t3)) ∧
      (∀ #t1 yp.
        (Insert( x, yp ) @ #t1) ⇒ (((#t1 < #t2) ∨ (#t1 = #t2)) ∨ (#t3 < #t1))))"

restriction set_notin:
  "∀ x #t3.
    (IsNotSet( x ) @ #t3) ⇒ (∀ #t1 y. (Insert( x, y ) @ #t1) ⇒ (#t3 < #t1))"
  // safety formula

restriction single_session:
  "∀ #i #j. ((Init( ) @ #i) ∧ (Init( ) @ #j)) ⇒ (#i = #j)"
  // safety formula

restriction Progress__to_1111_or_112_or_12:
  "∀ prog_ #t.
    (ProgressFrom_( prog_ ) @ #t) ⇒
    ((∃ #t.1. ProgressTo_1111( prog_ ) @ #t.1) ∨
     ((∃ #t.1. ProgressTo_112( prog_ ) @ #t.1) ∨
      (∃ #t.1. ProgressTo_12( prog_ ) @ #t.1)))"

restriction progressInit:
  "∃ #t. Init( ) @ #t"

/* All wellformedness checks were successful. */


end
#end_spthy

#tamarin_dylean SapicLookupDestructorProgress_NESTED.deep as SapicLookupDestructorProgress_NESTED.Replay
