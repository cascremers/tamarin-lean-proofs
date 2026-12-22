-- The theory of `examples/regression/trace/issue708.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `issue708.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory test_state

begin

// Function signature and definition of the equational theory E

functions: fst/1, pair/2, snd/1
equations: fst(<x.1, x.2>) = x.1, snd(<x.1, x.2>) = x.2

heuristic: p

lemma ExOld:
  exists-trace "∃ s #i. Read( s, 'oldstate' ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ s #i. (Read( s, 'oldstate' ) @ #i)"
*/
by sorry

lemma ExNew:
  exists-trace "∃ s #i. Read( s, 'newstate' ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ s #i. (Read( s, 'newstate' ) @ #i)"
*/
by sorry

lemma AlwaysOldOrNew:
  all-traces
  "∀ s x #i. (Read( s, x ) @ #i) ⇒ ((x = 'oldstate') ∨ (x = 'newstate'))"
/*
guarded formula characterizing all counter-examples:
"∃ s x #i.
  (Read( s, x ) @ #i) ∧ (¬(x = 'oldstate')) ∧ (¬(x = 'newstate'))"
*/
by sorry

lemma OldThenNew:
  all-traces
  "∀ s #i #j.
    ((Read( s, 'newstate' ) @ #i) ∧ (Read( s, 'oldstate' ) @ #j)) ⇒
    (#j < #i)"
/*
guarded formula characterizing all counter-examples:
"∃ s #i #j.
  (Read( s, 'newstate' ) @ #i) ∧ (Read( s, 'oldstate' ) @ #j) ∧ ¬(#j < #i)"
*/
by sorry

// process: new state.1;
rule (modulo E) Init[color=#ffffff, issapicrule,
                     role='Process']:
   [ ] --[ Init( ) ]-> [ State_( ) ]

// process: new state.1;
rule (modulo E) newstate_0_[color=#ffffff,
                            issapicrule, role='Process']:
   [ State_( ), Fr( state.1 ) ] --> [ State_1( state.1 ) ]

// process: in(~x.1);
rule (modulo E) inx_0_1[color=#ffffff, issapicrule,
                        role='Process']:
   [ State_1( state.1 ), In( ~x.1 ) ] --> [ State_11( ~x.1, state.1 ) ]

// process: insert state.1,'oldstate';
rule (modulo E) insertstateoldstate_0_11[color=#ffffff, issapicrule, role='Process']:
   [ State_11( ~x.1, state.1 ) ]
  --[ Insert( state.1, 'oldstate' ) ]->
   [ State_111( ~x.1, state.1 ) ]

// process: !
rule (modulo E) p_0_111[color=#ffffff, issapicrule,
                        role='Process']:
   [ State_111( ~x.1, state.1 ) ] --> [ !Semistate_1111( ~x.1, state.1 ) ]

// process: !
rule (modulo E) p_1_111[color=#ffffff, issapicrule,
                        role='Process']:
   [ !Semistate_1111( ~x.1, state.1 ) ] --> [ State_1111( ~x.1, state.1 ) ]

// process: reader(state.1);
rule (modulo E) readerstate_0_1111[color=#ffffff, issapicrule, role='Process']:
   [ State_1111( ~x.1, state.1 ) ] --> [ State_11111( ~x.1, state.1 ) ]

// process: lock state.1;
rule (modulo E) lockstate_0_11111[color=#807940,
                                  issapicrule, role='reader']:
   [ State_11111( ~x.1, state.1 ), Fr( lock ) ]
  --[ Lock_0( '0', lock, state.1 ), Lock( '0', lock, state.1 ) ]->
   [ State_111111( lock, ~x.1, state.1 ) ]

// process: lookup state.1 as x.2
rule (modulo E) lookupstateasx_0_111111[color=#807940, no_derivcheck, issapicrule,
                                        role='reader']:
   [ State_111111( lock, ~x.1, state.1 ) ]
  --[ IsIn( state.1, x.2 ) ]->
   [ State_1111111( lock, ~x.1, state.1, x.2 ) ]

// process: lookup state.1 as x.2
rule (modulo E) lookupstateasx_1_111111[color=#807940, no_derivcheck, issapicrule,
                                        role='reader']:
   [ State_111111( lock, ~x.1, state.1 ) ]
  --[ IsNotSet( state.1 ) ]->
   [ State_1111112( lock, ~x.1, state.1 ) ]

// process: event Read( state.1, x.2 );
rule (modulo E) eventReadstatex_0_1111111[color=#807940, issapicrule, role='reader']:
   [ State_1111111( lock, ~x.1, state.1, x.2 ) ]
  --[ Read( state.1, x.2 ) ]->
   [ State_11111111( lock, ~x.1, state.1, x.2 ) ]

// process: insert state.1,'newstate';
rule (modulo E) insertstatenewstate_0_11111111[color=#807940, issapicrule,
                                               role='reader']:
   [ State_11111111( lock, ~x.1, state.1, x.2 ) ]
  --[ Insert( state.1, 'newstate' ) ]->
   [ State_111111111( lock, ~x.1, state.1, x.2 ) ]

// process: unlock state.1;
rule (modulo E) unlockstate_0_111111111[color=#807940, issapicrule, role='reader']:
   [ State_111111111( lock, ~x.1, state.1, x.2 ) ]
  --[ Unlock_0( '0', lock, state.1 ), Unlock( '0', lock, state.1 ) ]->
   [ State_1111111111( lock, ~x.1, state.1, x.2 ) ]

// process: 0
rule (modulo E) p_0_1111111111[color=#807940, issapicrule,
                               role='reader']:
   [ State_1111111111( lock, ~x.1, state.1, x.2 ) ] --> [ ]

// process: 0
rule (modulo E) p_0_1111112[color=#807940, issapicrule,
                            role='reader']:
   [ State_1111112( lock, ~x.1, state.1 ) ] --> [ ]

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

restriction locking_0:
  "∀ p pp l x lp #t1 #t3.
    ((Lock_0( p, l, x ) @ #t1) ∧ (Lock( pp, lp, x ) @ #t3)) ⇒
    ((((#t1 < #t3) ∧
       (∃ #t2.
         (((((Unlock_0( p, l, x ) @ #t2) ∧ (#t1 < #t2)) ∧ (#t2 < #t3)) ∧
           (∀ #t0 pp.1. (Unlock( pp.1, l, x ) @ #t0) ⇒ (#t0 = #t2))) ∧
          (∀ pp.1 lpp #t0.
            (Lock( pp.1, lpp, x ) @ #t0) ⇒
            (((#t0 < #t1) ∨ (#t0 = #t1)) ∨ (#t2 < #t0)))) ∧
         (∀ pp.1 lpp #t0.
           (Unlock( pp.1, lpp, x ) @ #t0) ⇒
           (((#t0 < #t1) ∨ (#t2 < #t0)) ∨ (#t2 = #t0))))) ∨
      (#t3 < #t1)) ∨
     (#t1 = #t3))"

/* All wellformedness checks were successful. */


end
#end_spthy

#tamarin_dylean test_state.deep as test_state.Replay
