-- The theory of `examples/regression/trace/soundness-sapic-unlocked-lookup.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `soundness-sapic-unlocked-lookup.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory SoundnessSapicUnlockedLookup

begin

// Function signature and definition of the equational theory E

functions: fst/1, pair/2, snd/1
equations: fst(<x.1, x.2>) = x.1, snd(<x.1, x.2>) = x.2

heuristic: p

lemma stored_value:
  all-traces "∀ w #i. (B( w ) @ #i) ⇒ (w = '0')"
/*
guarded formula characterizing all counter-examples:
"∃ w #i. (B( w ) @ #i) ∧ ¬(w = '0')"
*/
by sorry

lemma present:
  all-traces "∀ #i. (NB( ) @ #i) ⇒ (⊥)"
/*
guarded formula characterizing all counter-examples:
"∃ #i. (NB( ) @ #i)"
*/
by sorry

lemma read_reachable:
  exists-trace "∃ #i. B( '0' ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ #i. (B( '0' ) @ #i)"
*/
by sorry

// process: new s.1;
rule (modulo E) Init[color=#ffffff, issapicrule,
                     role='Process']:
   [ ] --[ Init( ) ]-> [ State_( ) ]

// process: new s.1;
rule (modulo E) news_0_[color=#ffffff, issapicrule,
                        role='Process']:
   [ State_( ), Fr( s.1 ) ] --> [ State_1( s.1 ) ]

// process: new StateChannel:channel;
rule (modulo E) newStateChannelchannel_0_1[color=#ffffff, issapicrule, role='Process']:
   [ State_1( s.1 ), Fr( StateChannel ) ]
  -->
   [ State_11( StateChannel, s.1 ) ]

// process: insert s.1,'0';
rule (modulo E) inserts_0_11[color=#ffffff,
                             issapicrule, role='Process']:
   [ State_11( StateChannel, s.1 ) ]
  --[ Insert( s.1, '0' ) ]->
   [ State_111( StateChannel, s.1 ) ]

// process: lookup s.1 as w.1
rule (modulo E) lookupsasw_0_111[color=#ffffff, no_derivcheck, issapicrule, role='Process']:
   [ State_111( StateChannel, s.1 ) ]
  --[ IsIn( s.1, w.1 ) ]->
   [ State_1111( StateChannel, s.1, w.1 ) ]

// process: lookup s.1 as w.1
rule (modulo E) lookupsasw_1_111[color=#ffffff, no_derivcheck, issapicrule, role='Process']:
   [ State_111( StateChannel, s.1 ) ]
  --[ IsNotSet( s.1 ) ]->
   [ State_1112( StateChannel, s.1 ) ]

// process: event B( w.1 );
rule (modulo E) eventBw_0_1111[color=#ffffff,
                               issapicrule, role='Process']:
   [ State_1111( StateChannel, s.1, w.1 ) ]
  --[ B( w.1 ) ]->
   [ State_11111( StateChannel, s.1, w.1 ) ]

// process: 0
rule (modulo E) p_0_11111[color=#ffffff, issapicrule,
                          role='Process']:
   [ State_11111( StateChannel, s.1, w.1 ) ] --> [ ]

// process: event NB( );
rule (modulo E) eventNB_0_1112[color=#ffffff,
                               issapicrule, role='Process']:
   [ State_1112( StateChannel, s.1 ) ]
  --[ NB( ) ]->
   [ State_11121( StateChannel, s.1 ) ]

// process: 0
rule (modulo E) p_0_11121[color=#ffffff, issapicrule,
                          role='Process']:
   [ State_11121( StateChannel, s.1 ) ] --> [ ]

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

#tamarin_dylean SoundnessSapicUnlockedLookup.deep as SoundnessSapicUnlockedLookup.Replay
