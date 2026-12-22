-- The theory of `examples/sapic/fast/regression-tests/issue909-temporal-restrict.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `issue909-temporal-restrict.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory R4

begin

// Function signature and definition of the equational theory E

functions: fst/1, pair/2, snd/1
equations: fst(<x.1, x.2>) = x.1, snd(<x.1, x.2>) = x.2

heuristic: p

lemma reachable:
  exists-trace "∃ m #i. Ev( m ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ m #i. (Ev( m ) @ #i)"
*/
by sorry

// process: in(m.1);
rule (modulo E) Init[color=#ffffff, issapicrule,
                     role='Process']:
   [ ] --[ Init( ) ]-> [ State_( ) ]

// process: in(m.1);
rule (modulo E) inm_0_[color=#ffffff, issapicrule,
                       role='Process']:
   [ State_( ), In( m.1 ) ] --> [ State_1( m.1 ) ]

// process: in(k.1);
rule (modulo E) ink_0_1[color=#ffffff, issapicrule,
                        role='Process']:
   [ State_1( m.1 ), In( k.1 ) ] --> [ State_11( k.1, m.1 ) ]

restriction Restr_EvmrestrictjKkj_0_11_1:
  "∀ x #NOW.
    (Restr_EvmrestrictjKkj_0_11_1( x ) @ #NOW) ⇒ (∃ #j. K( x ) @ #j)"

// process: [ ] --[ Ev( m.1 ), _restrict(∃ #j. K( k.1 ) @ #j) ]-> [ ];
rule (modulo E) EvmrestrictjKkj_0_11[color=#ffffff,
                                     issapicrule, role='Process']:
   [ State_11( k.1, m.1 ) ]
  --[ Ev( m.1 ), Restr_EvmrestrictjKkj_0_11_1( k.1 ) ]->
   [ State_111( k.1, m.1 ) ]

// process: out(k.1);
rule (modulo E) outk_0_111[color=#ffffff,
                           issapicrule, role='Process']:
   [ State_111( k.1, m.1 ) ] --> [ State_1111( k.1, m.1 ), Out( k.1 ) ]

// process: 0
rule (modulo E) p_0_1111[color=#ffffff, issapicrule,
                         role='Process']:
   [ State_1111( k.1, m.1 ) ] --> [ ]

restriction single_session:
  "∀ #i #j. ((Init( ) @ #i) ∧ (Init( ) @ #j)) ⇒ (#i = #j)"
  // safety formula

/* All wellformedness checks were successful. */


end
#end_spthy

#tamarin_dylean R4.deep as R4.Replay
