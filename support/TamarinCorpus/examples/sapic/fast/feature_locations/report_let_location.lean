-- The theory of `examples/sapic/fast/feature-locations/report_let_location.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `report_let_location.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory ReportLetLocation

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

predicate: Report( x, y )<=>(¬(y = <'loc', 'p'>)) ∧ (¬(y = <'loc', 'q'>))

lemma can_run_v:
  exists-trace "∃ #i m. Local( m, <'loc', 'p'> ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ #i m. (Local( m, <'loc', 'p'> ) @ #i)"
*/
by sorry

lemma simp_p [reuse]:
  all-traces
  "∀ #i m.
    (!KU( rep(m, <'loc', 'p'>) ) @ #i) ⇒
    (∃ #j. Remote( m, <'loc', 'p'> ) @ #j)"
/*
guarded formula characterizing all counter-examples:
"∃ #i m.
  (!KU( rep(m, <'loc', 'p'>) ) @ #i)
 ∧
  ∀ #j. (Remote( m, <'loc', 'p'> ) @ #j) ⇒ ⊥"
*/
by sorry

lemma simp_q [reuse]:
  all-traces
  "∀ #i m.
    (!KU( rep(m, <'loc', 'q'>) ) @ #i) ⇒
    (∃ #j. Remote( m, <'loc', 'q'> ) @ #j)"
/*
guarded formula characterizing all counter-examples:
"∃ #i m.
  (!KU( rep(m, <'loc', 'q'>) ) @ #i)
 ∧
  ∀ #j. (Remote( m, <'loc', 'q'> ) @ #j) ⇒ ⊥"
*/
by sorry

lemma attested_comput:
  all-traces
  "∀ #i m.
    (Local( m, <'loc', 'p'> ) @ #i) ⇒ (∃ #j. Remote( m, <'loc', 'p'> ) @ #j)"
/*
guarded formula characterizing all counter-examples:
"∃ #i m.
  (Local( m, <'loc', 'p'> ) @ #i)
 ∧
  ∀ #j. (Remote( m, <'loc', 'p'> ) @ #j) ⇒ ⊥"
*/
by sorry

restriction Restr_ReportRule_1:
  "∀ x #NOW x.1.
    (Restr_ReportRule_1( x, x.1 ) @ #NOW) ⇒
    ((¬(x = <'loc', 'p'>)) ∧ (¬(x.1 = <'loc', 'q'>)))"
  // safety formula

// process: !
rule (modulo E) ReportRule[color=#ffffff, issapicrule,
                           role='Process']:
   [ In( <x, loc> ) ]
  --[ Restr_ReportRule_1( loc, loc ) ]->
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

// process: p(<'loc', 'p'>);
rule (modulo E) plocp_0_11[color=#ffffff,
                           issapicrule, role='Process']:
   [ State_11( ) ] --> [ State_111( ) ]

// process: in(x.1);
rule (modulo E) inx_0_111[color=#804046, issapicrule,
                          role='p']:
   [ State_111( ), In( x.1 ) ] --> [ State_1111( x.1 ) ]

// process: event Remote( x.1, <'loc', 'p'> );
rule (modulo E) eventRemotexlocp_0_1111[color=#804046, issapicrule, role='p']:
   [ State_1111( x.1 ) ]
  --[ Remote( x.1, <'loc', 'p'> ) ]->
   [ State_11111( x.1 ) ]

// process: out(<x.1, rep(x.1, <'loc', 'p'>)>);
rule (modulo E) outxrepxlocp_0_11111[color=#804046, issapicrule, role='p']:
   [ State_11111( x.1 ) ]
  -->
   [ State_111111( x.1 ), Out( <x.1, rep(x.1, <'loc', 'p'>)> ) ]

// process: 0
rule (modulo E) p_0_111111[color=#804046, issapicrule,
                           role='p']:
   [ State_111111( x.1 ) ] --> [ ]

// process: !
rule (modulo E) p_0_12[color=#ffffff, issapicrule,
                       role='Process']:
   [ State_12( ) ] --> [ !Semistate_121( ) ]

// process: !
rule (modulo E) p_1_12[color=#ffffff, issapicrule,
                       role='Process']:
   [ !Semistate_121( ) ] --> [ State_121( ) ]

// process: |
rule (modulo E) p_0_121[color=#ffffff, issapicrule,
                        role='Process']:
   [ State_121( ) ] --> [ State_1211( ), State_1212( ) ]

// process: q();
rule (modulo E) q_0_1211[color=#ffffff, issapicrule,
                         role='Process']:
   [ State_1211( ) ] --> [ State_12111( ) ]

// process: in(x.2);
rule (modulo E) inx_0_12111[color=#794080,
                            issapicrule, role='q']:
   [ State_12111( ), In( x.2 ) ] --> [ State_121111( x.2 ) ]

// process: event Remote( x.2, <'loc', 'q'> );
rule (modulo E) eventRemotexlocq_0_121111[color=#794080, issapicrule,
                                          role='q']:
   [ State_121111( x.2 ) ]
  --[ Remote( x.2, <'loc', 'q'> ) ]->
   [ State_1211111( x.2 ) ]

// process: out(<x.2, rep(x.2, <'loc', 'q'>)>);
rule (modulo E) outxrepxlocq_0_1211111[color=#794080, issapicrule, role='q']:
   [ State_1211111( x.2 ) ]
  -->
   [ State_12111111( x.2 ), Out( <x.2, rep(x.2, <'loc', 'q'>)> ) ]

// process: 0
rule (modulo E) p_0_12111111[color=#794080, issapicrule,
                             role='q']:
   [ State_12111111( x.2 ) ] --> [ ]

// process: !
rule (modulo E) p_0_1212[color=#ffffff, issapicrule,
                         role='Process']:
   [ State_1212( ) ] --> [ !Semistate_12121( ) ]

// process: !
rule (modulo E) p_1_1212[color=#ffffff, issapicrule,
                         role='Process']:
   [ !Semistate_12121( ) ] --> [ State_12121( ) ]

// process: v();
rule (modulo E) v_0_12121[color=#ffffff, issapicrule,
                          role='Process']:
   [ State_12121( ) ] --> [ State_121211( ) ]

// process: in(<x.3, r.1>);
rule (modulo E) inxr_0_121211[color=#658040,
                              issapicrule, role='v']:
   [ State_121211( ), In( <x.3, r.1> ) ] --> [ State_1212111( r.1, x.3 ) ]

// process: if x.3=check_rep(r.1, <'loc', 'p'>)
rule (modulo E) ifxcheckreprlocp_0_1212111[color=#658040, issapicrule,
                                           role='v']:
   [ State_1212111( r.1, x.3 ) ]
  --[ Pred_Eq( x.3, check_rep(r.1, <'loc', 'p'>) ) ]->
   [ State_12121111( r.1, x.3 ) ]

// process: if x.3=check_rep(r.1, <'loc', 'p'>)
rule (modulo E) ifxcheckreprlocp_1_1212111[color=#658040, issapicrule,
                                           role='v']:
   [ State_1212111( r.1, x.3 ) ]
  --[ Pred_Not_Eq( x.3, check_rep(r.1, <'loc', 'p'>) ) ]->
   [ State_12121112( r.1, x.3 ) ]

// process: event Local( x.3, <'loc', 'p'> );
rule (modulo E) eventLocalxlocp_0_12121111[color=#658040, issapicrule,
                                           role='v']:
   [ State_12121111( r.1, x.3 ) ]
  --[ Local( x.3, <'loc', 'p'> ) ]->
   [ State_121211111( r.1, x.3 ) ]

// process: 0
rule (modulo E) p_0_121211111[color=#658040, issapicrule,
                              role='v']:
   [ State_121211111( r.1, x.3 ) ] --> [ ]

// process: 0
rule (modulo E) p_0_12121112[color=#658040, issapicrule,
                             role='v']:
   [ State_12121112( r.1, x.3 ) ] --> [ ]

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

#tamarin_dylean ReportLetLocation.deep as ReportLetLocation.Replay
