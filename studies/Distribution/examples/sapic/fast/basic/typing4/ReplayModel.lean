-- The theory of `examples/sapic/fast/basic/typing4.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `typing4.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory Typing

begin

// Function signature and definition of the equational theory E

builtins: multiset
functions: f/1, fst/1, g/1, h/1, pair/2, snd/1
equations: fst(<x.1, x.2>) = x.1, snd(<x.1, x.2>) = x.2

heuristic: p

lemma sanity:
  exists-trace "∃ x y #i. (Run( x, y ) @ #i) ∧ (¬(x = y))"
/*
guarded formula characterizing all satisfying traces:
"∃ x y #i. (Run( x, y ) @ #i) ∧ ¬(x = y)"
*/
by sorry

// process: |
rule (modulo E) Init[color=#ffffff, issapicrule,
                     role='Process']:
   [ ] --[ Init( ) ]-> [ State_( ) ]

// process: |
rule (modulo E) p_0_[color=#ffffff, issapicrule,
                     role='Process']:
   [ State_( ) ] --> [ State_1( ), State_2( ) ]

// process: new x.2:lol;
rule (modulo E) newxlol_0_1[color=#ffffff,
                            issapicrule, role='Process']:
   [ State_1( ), Fr( x.2 ) ] --> [ State_11( x.2 ) ]

// process: out(x.2:lol);
rule (modulo E) outxlol_0_11[color=#ffffff,
                             issapicrule, role='Process']:
   [ State_11( x.2 ) ] --> [ State_111( x.2 ), Out( x.2 ) ]

// process: 0
rule (modulo E) p_0_111[color=#ffffff, issapicrule,
                        role='Process']:
   [ State_111( x.2 ) ] --> [ ]

// process: new x.3:lol;
rule (modulo E) newxlol_0_2[color=#ffffff,
                            issapicrule, role='Process']:
   [ State_2( ), Fr( x.3 ) ] --> [ State_21( x.3 ) ]

// process: new x.4:lol;
rule (modulo E) newxlol_0_21[color=#ffffff,
                             issapicrule, role='Process']:
   [ State_21( x.3 ), Fr( x.4 ) ] --> [ State_211( x.3, x.4 ) ]

// process: event Run( x.3:lol, x.4:lol );
rule (modulo E) eventRunxlolxlol_0_211[color=#ffffff, issapicrule, role='Process']:
   [ State_211( x.3, x.4 ) ]
  --[ Run( x.3, x.4 ) ]->
   [ State_2111( x.3, x.4 ) ]

// process: out(<x.3:lol, x.4:lol>);
rule (modulo E) outxlolxlol_0_2111[color=#ffffff, issapicrule, role='Process']:
   [ State_2111( x.3, x.4 ) ]
  -->
   [ State_21111( x.3, x.4 ), Out( <x.3, x.4> ) ]

// process: 0
rule (modulo E) p_0_21111[color=#ffffff, issapicrule,
                          role='Process']:
   [ State_21111( x.3, x.4 ) ] --> [ ]

restriction single_session:
  "∀ #i #j. ((Init( ) @ #i) ∧ (Init( ) @ #j)) ⇒ (#i = #j)"
  // safety formula

/* All wellformedness checks were successful. */


end
#end_spthy

#tamarin_dylean Typing.deep as Typing.Replay
