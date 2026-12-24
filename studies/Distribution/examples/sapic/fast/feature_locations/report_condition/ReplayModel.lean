-- The theory of `examples/sapic/fast/feature-locations/report_condition.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `report_condition.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory ReportCondition

begin

// Function signature and definition of the equational theory E

functions: check_rep/2 [destructor], fst/1, get_rep/1 [destructor],
           pair/2, rep/2 [private], report/1, snd/1
equations:
    check_rep(rep(x.1, x.2), x.2) = x.1,
    fst(<x.1, x.2>) = x.1,
    get_rep(rep(x.1, x.2)) = x.1,
    snd(<x.1, x.2>) = x.2

heuristic: p

predicate: Report( x, y )<=>¬(y = 'loc')

lemma can_run_v:
  exists-trace "∃ #i m. Local( m, 'loc' ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ #i m. (Local( m, 'loc' ) @ #i)"
*/
by sorry

lemma simp [reuse]:
  all-traces
  "∀ #i m. (!KU( rep(m, 'loc') ) @ #i) ⇒ (∃ #j. Remote( m, 'loc' ) @ #j)"
/*
guarded formula characterizing all counter-examples:
"∃ #i m.
  (!KU( rep(m, 'loc') ) @ #i) ∧ ∀ #j. (Remote( m, 'loc' ) @ #j) ⇒ ⊥"
*/
by sorry

lemma attested_comput:
  all-traces
  "∀ #i m. (Local( m, 'loc' ) @ #i) ⇒ (∃ #j. Remote( m, 'loc' ) @ #j)"
/*
guarded formula characterizing all counter-examples:
"∃ #i m. (Local( m, 'loc' ) @ #i) ∧ ∀ #j. (Remote( m, 'loc' ) @ #j) ⇒ ⊥"
*/
by sorry

restriction Restr_ReportRule_1:
  "∀ x #NOW. (Restr_ReportRule_1( x ) @ #NOW) ⇒ (¬(x = 'loc'))"
  // safety formula

// process: !
rule (modulo E) ReportRule[color=#ffffff, issapicrule,
                           role='Process']:
   [ In( <x, loc> ) ]
  --[ Restr_ReportRule_1( loc ) ]->
   [ Out( rep(x, loc) ) ]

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

// process: p();
rule (modulo E) p_0_11[color=#ffffff, issapicrule,
                       role='Process']:
   [ State_11( ) ] --> [ State_111( ) ]

// process: in(x.1);
rule (modulo E) inx_0_111[color=#804046, issapicrule,
                          role='p']:
   [ State_111( ), In( x.1 ) ] --> [ State_1111( x.1 ) ]

restriction Restr_restrictxworse_0_1111_1:
  "∀ x #NOW.
    (Restr_restrictxworse_0_1111_1( x ) @ #NOW) ⇒ (¬(x = 'worse'))"
  // safety formula

// process: [ ] --[ _restrict(¬(x.1 = 'worse')) ]-> [ ];
rule (modulo E) restrictxworse_0_1111[color=#804046, issapicrule,
                                      role='p']:
   [ State_1111( x.1 ) ]
  --[ Restr_restrictxworse_0_1111_1( x.1 ) ]->
   [ State_11111( x.1 ) ]

restriction Restr_ifxbad_0_11111_1:
  "∀ x #NOW. (Restr_ifxbad_0_11111_1( x ) @ #NOW) ⇒ (¬(x = 'bad'))"
  // safety formula

// process: if ¬(x.1 = 'bad')
rule (modulo E) ifxbad_0_11111[color=#804046, issapicrule, role='p']:
   [ State_11111( x.1 ) ]
  --[ Restr_ifxbad_0_11111_1( x.1 ) ]->
   [ State_111111( x.1 ) ]

restriction Restr_ifxbad_1_11111_1:
  "∀ x #NOW. (Restr_ifxbad_1_11111_1( x ) @ #NOW) ⇒ (¬(¬(x = 'bad')))"
  // safety formula

// process: if ¬(x.1 = 'bad')
rule (modulo E) ifxbad_1_11111[color=#804046, issapicrule, role='p']:
   [ State_11111( x.1 ) ]
  --[ Restr_ifxbad_1_11111_1( x.1 ) ]->
   [ State_111112( x.1 ) ]

// process: event Remote( x.1, 'loc' );
rule (modulo E) eventRemotexloc_0_111111[color=#804046, issapicrule, role='p']:
   [ State_111111( x.1 ) ]
  --[ Remote( x.1, 'loc' ) ]->
   [ State_1111111( x.1 ) ]

// process: out(<x.1, rep(x.1, 'loc')>);
rule (modulo E) outxrepxloc_0_1111111[color=#804046, issapicrule, role='p']:
   [ State_1111111( x.1 ) ]
  -->
   [ State_11111111( x.1 ), Out( <x.1, rep(x.1, 'loc')> ) ]

// process: 0
rule (modulo E) p_0_11111111[color=#804046, issapicrule,
                             role='p']:
   [ State_11111111( x.1 ) ] --> [ ]

// process: 0
rule (modulo E) p_0_111112[color=#804046, issapicrule,
                           role='p']:
   [ State_111112( x.1 ) ] --> [ ]

// process: !
rule (modulo E) p_0_12[color=#ffffff, issapicrule,
                       role='Process']:
   [ State_12( ) ] --> [ !Semistate_121( ) ]

// process: !
rule (modulo E) p_1_12[color=#ffffff, issapicrule,
                       role='Process']:
   [ !Semistate_121( ) ] --> [ State_121( ) ]

// process: v();
rule (modulo E) v_0_121[color=#ffffff, issapicrule,
                        role='Process']:
   [ State_121( ) ] --> [ State_1211( ) ]

// process: in(<x.2, r.1>);
rule (modulo E) inxr_0_1211[color=#658040,
                            issapicrule, role='v']:
   [ State_1211( ), In( <x.2, r.1> ) ] --> [ State_12111( r.1, x.2 ) ]

// process: if x.2=check_rep(r.1, 'loc')
rule (modulo E) ifxcheckreprloc_0_12111[color=#658040, issapicrule, role='v']:
   [ State_12111( r.1, x.2 ) ]
  --[ Pred_Eq( x.2, check_rep(r.1, 'loc') ) ]->
   [ State_121111( r.1, x.2 ) ]

// process: if x.2=check_rep(r.1, 'loc')
rule (modulo E) ifxcheckreprloc_1_12111[color=#658040, issapicrule, role='v']:
   [ State_12111( r.1, x.2 ) ]
  --[ Pred_Not_Eq( x.2, check_rep(r.1, 'loc') ) ]->
   [ State_121112( r.1, x.2 ) ]

// process: event Local( x.2, 'loc' );
rule (modulo E) eventLocalxloc_0_121111[color=#658040, issapicrule, role='v']:
   [ State_121111( r.1, x.2 ) ]
  --[ Local( x.2, 'loc' ) ]->
   [ State_1211111( r.1, x.2 ) ]

// process: 0
rule (modulo E) p_0_1211111[color=#658040, issapicrule,
                            role='v']:
   [ State_1211111( r.1, x.2 ) ] --> [ ]

// process: 0
rule (modulo E) p_0_121112[color=#658040, issapicrule,
                           role='v']:
   [ State_121112( r.1, x.2 ) ] --> [ ]

restriction predicate_eq:
  "∀ #i a b. (Pred_Eq( a, b ) @ #i) ⇒ (a = b)"
  // safety formula

restriction predicate_not_eq:
  "∀ #i a b. (Pred_Not_Eq( a, b ) @ #i) ⇒ (¬(a = b))"
  // safety formula

restriction single_session:
  "∀ #i #j. ((Init( ) @ #i) ∧ (Init( ) @ #j)) ⇒ (#i = #j)"
  // safety formula

/* All wellformedness checks were successful. */


end
#end_spthy

#tamarin_dylean ReportCondition.deep as ReportCondition.Replay
