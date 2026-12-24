-- The theory of `examples/sapic/fast/regression-tests/issue731-clustering-by-role.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `issue731-clustering-by-role.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory issue731

begin

// Function signature and definition of the equational theory E

functions: fst/1, pair/2, snd/1
equations: fst(<x.1, x.2>) = x.1, snd(<x.1, x.2>) = x.2

heuristic: p

lemma sanity:
  exists-trace
  "∃ #a #a2 #b #c #d.
    ((((AA( ) @ #a) ∧ (AA( ) @ #a2)) ∧ (BB( ) @ #b)) ∧ (CC( ) @ #c)) ∧
    (DD( ) @ #d)"
/*
guarded formula characterizing all satisfying traces:
"∃ #a #a2 #b #c #d.
  (AA( ) @ #a) ∧
  (AA( ) @ #a2) ∧
  (BB( ) @ #b) ∧
  (CC( ) @ #c) ∧
  (DD( ) @ #d)"
*/
by sorry

// process: !
rule (modulo E) Init[color=#ffffff, issapicrule,
                     role='Process']:
   [ ] --[ Init( ) ]-> [ State_( ) ]

// process: !
rule (modulo E) p_0_[color=#ffffff, issapicrule,
                     role='Process']:
   [ State_( ) ] --> [ !Semistate_1( ) ]

// process: !
rule (modulo E) p_1_[color=#ffffff, issapicrule,
                     role='Process']:
   [ !Semistate_1( ) ] --> [ State_1( ) ]

// process: |
rule (modulo E) p_0_1[color=#ffffff, issapicrule,
                      role='Process']:
   [ State_1( ) ] --> [ State_11( ), State_12( ) ]

// process: Init();
rule (modulo E) Init_0_11[color=#ffffff, issapicrule,
                          role='Process']:
   [ State_11( ) ] --> [ State_111( ) ]

// process: |
rule (modulo E) p_0_111[color=#408047, issapicrule,
                        role='Init']:
   [ State_111( ) ] --> [ State_1111( ), State_1112( ) ]

// process: A();
rule (modulo E) A_0_1111[color=#408047, issapicrule,
                         role='Init']:
   [ State_1111( ) ] --> [ State_11111( ) ]

// process: event Nothing( );
rule (modulo E) eventNothing_0_11111[color=#804046, issapicrule, role='Init_A']:
   [ State_11111( ) ] --[ Nothing( ) ]-> [ State_111111( ) ]

// process: event AA( );
rule (modulo E) eventAA_0_111111[color=#804046,
                                 issapicrule, role='Init_A']:
   [ State_111111( ) ] --[ AA( ) ]-> [ State_1111111( ) ]

// process: 0
rule (modulo E) p_0_1111111[color=#804046, issapicrule,
                            role='Init_A']:
   [ State_1111111( ) ] --> [ ]

// process: B();
rule (modulo E) B_0_1112[color=#408047, issapicrule,
                         role='Init']:
   [ State_1112( ) ] --> [ State_11121( ) ]

// process: event BB( );
rule (modulo E) eventBB_0_11121[color=#628040,
                                issapicrule, role='Init_B']:
   [ State_11121( ) ] --[ BB( ) ]-> [ State_111211( ) ]

// process: 0
rule (modulo E) p_0_111211[color=#628040, issapicrule,
                           role='Init_B']:
   [ State_111211( ) ] --> [ ]

// process: Resp();
rule (modulo E) Resp_0_12[color=#ffffff, issapicrule,
                          role='Process']:
   [ State_12( ) ] --> [ State_121( ) ]

// process: |
rule (modulo E) p_0_121[color=#514080, issapicrule,
                        role='Resp']:
   [ State_121( ) ] --> [ State_1211( ), State_1212( ) ]

// process: C();
rule (modulo E) C_0_1211[color=#514080, issapicrule,
                         role='Resp']:
   [ State_1211( ) ] --> [ State_12111( ) ]

// process: event CC( );
rule (modulo E) eventCC_0_12111[color=#405780,
                                issapicrule, role='Resp_C']:
   [ State_12111( ) ] --[ CC( ) ]-> [ State_121111( ) ]

// process: 0
rule (modulo E) p_0_121111[color=#405780, issapicrule,
                           role='Resp_C']:
   [ State_121111( ) ] --> [ ]

// process: D();
rule (modulo E) D_0_1212[color=#514080, issapicrule,
                         role='Resp']:
   [ State_1212( ) ] --> [ State_12121( ) ]

// process: event DD( );
rule (modulo E) eventDD_0_12121[color=#408048,
                                issapicrule, role='Resp_D']:
   [ State_12121( ) ] --[ DD( ) ]-> [ State_121211( ) ]

// process: 0
rule (modulo E) p_0_121211[color=#408048, issapicrule,
                           role='Resp_D']:
   [ State_121211( ) ] --> [ ]

restriction single_session:
  "∀ #i #j. ((Init( ) @ #i) ∧ (Init( ) @ #j)) ⇒ (#i = #j)"
  // safety formula

/* All wellformedness checks were successful. */


end
#end_spthy

#tamarin_dylean issue731.deep as issue731.Replay
