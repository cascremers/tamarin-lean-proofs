-- The theory of `examples/sapic/fast/basic/operator-precedence-3.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `operator-precedence-3.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory OperatorPrecedenceLookup

begin

// Function signature and definition of the equational theory E

functions: fst/1, pair/2, snd/1
equations: fst(<x.1, x.2>) = x.1, snd(<x.1, x.2>) = x.2

heuristic: p

section{* A few test cases for operator precedence *}

predicate: True( )<=>⊤

lemma elseIsResolvedInnerFirst:
  exists-trace
  "(∃ #l. LookupElse( ) @ #l) ∧ (∃ #p. PositiveBranch( ) @ #p)"
/*
guarded formula characterizing all satisfying traces:
"(∃ #l. (LookupElse( ) @ #l)) ∧ (∃ #p. (PositiveBranch( ) @ #p))"
*/
by sorry

// process: if True( )
rule (modulo E) Init[color=#ffffff, issapicrule,
                     role='Process']:
   [ ] --[ Init( ) ]-> [ State_( ) ]

restriction Restr_ifTrue_0__1:
  "∀ #NOW. (Restr_ifTrue_0__1( ) @ #NOW) ⇒ (⊤)"
  // safety formula

// process: if True( )
rule (modulo E) ifTrue_0_[color=#ffffff,
                          issapicrule, role='Process']:
   [ State_( ) ] --[ Restr_ifTrue_0__1( ) ]-> [ State_1( ) ]

restriction Restr_ifTrue_1__1:
  "∀ #NOW. (Restr_ifTrue_1__1( ) @ #NOW) ⇒ (¬(⊤))"
  // safety formula

// process: if True( )
rule (modulo E) ifTrue_1_[color=#ffffff,
                          issapicrule, role='Process']:
   [ State_( ) ] --[ Restr_ifTrue_1__1( ) ]-> [ State_2( ) ]

// process: event PositiveBranch( );
rule (modulo E) eventPositiveBranch_0_1[color=#ffffff, issapicrule, role='Process']:
   [ State_1( ) ] --[ PositiveBranch( ) ]-> [ State_11( ) ]

// process: lookup 'x' as x.1
rule (modulo E) lookupxasx_0_11[color=#ffffff, no_derivcheck, issapicrule, role='Process']:
   [ State_11( ) ] --[ IsIn( 'x', x.1 ) ]-> [ State_111( x.1 ) ]

// process: lookup 'x' as x.1
rule (modulo E) lookupxasx_1_11[color=#ffffff, no_derivcheck, issapicrule, role='Process']:
   [ State_11( ) ] --[ IsNotSet( 'x' ) ]-> [ State_112( ) ]

// process: 0
rule (modulo E) p_0_111[color=#ffffff, issapicrule,
                        role='Process']:
   [ State_111( x.1 ) ] --> [ ]

// process: event LookupElse( );
rule (modulo E) eventLookupElse_0_112[color=#ffffff, issapicrule, role='Process']:
   [ State_112( ) ] --[ LookupElse( ) ]-> [ State_1121( ) ]

// process: insert 'y','y';
rule (modulo E) insertyy_0_1121[color=#ffffff,
                                issapicrule, role='Process']:
   [ State_1121( ) ] --[ Insert( 'y', 'y' ) ]-> [ State_11211( ) ]

// process: 0
rule (modulo E) p_0_11211[color=#ffffff, issapicrule,
                          role='Process']:
   [ State_11211( ) ] --> [ ]

// process: 0
rule (modulo E) p_0_2[color=#ffffff, issapicrule,
                      role='Process']:
   [ State_2( ) ] --> [ ]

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

/* All wellformedness checks were successful. */


end
#end_spthy

#tamarin_dylean OperatorPrecedenceLookup.deep as OperatorPrecedenceLookup.Replay
