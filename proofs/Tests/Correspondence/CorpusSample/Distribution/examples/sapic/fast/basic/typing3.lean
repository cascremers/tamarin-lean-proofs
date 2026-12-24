/- The spthy file from `typing3.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.DyLeanProof

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory Typing

begin

// Function signature and definition of the equational theory E

builtins: multiset
functions: f/1, fst/1, g/1, h/1, pair/2, snd/1
equations: fst(<x.1, x.2>) = x.1, snd(<x.1, x.2>) = x.2

heuristic: p

// process: |
rule (modulo E) Init[color=#ffffff, issapicrule,
                     role='Process']:
   [ ] --[ Init( ) ]-> [ State_( ) ]

// process: |
rule (modulo E) p_0_[color=#ffffff, issapicrule,
                     role='Process']:
   [ State_( ) ] --> [ State_1( ), State_2( ) ]

// process: new x.1:lol;
rule (modulo E) newxlol_0_1[color=#ffffff,
                            issapicrule, role='Process']:
   [ State_1( ), Fr( x.1 ) ] --> [ State_11( x.1 ) ]

// process: out(x.1:lol);
rule (modulo E) outxlol_0_11[color=#ffffff,
                             issapicrule, role='Process']:
   [ State_11( x.1 ) ] --> [ State_111( x.1 ), Out( x.1 ) ]

// process: 0
rule (modulo E) p_0_111[color=#ffffff, issapicrule,
                        role='Process']:
   [ State_111( x.1 ) ] --> [ ]

// process: new x.2:lol;
rule (modulo E) newxlol_0_2[color=#ffffff,
                            issapicrule, role='Process']:
   [ State_2( ), Fr( x.2 ) ] --> [ State_21( x.2 ) ]

// process: out(x.2:lol);
rule (modulo E) outxlol_0_21[color=#ffffff,
                             issapicrule, role='Process']:
   [ State_21( x.2 ) ] --> [ State_211( x.2 ), Out( x.2 ) ]

// process: 0
rule (modulo E) p_0_211[color=#ffffff, issapicrule,
                        role='Process']:
   [ State_211( x.2 ) ] --> [ ]

restriction single_session:
  "∀ #i #j. ((Init( ) @ #i) ∧ (Init( ) @ #j)) ⇒ (#i = #j)"
  // safety formula

/* All wellformedness checks were successful. */


end
#end_spthy

#tamarin_dylean Typing.deep as Typing.Model
namespace Typing.Model
#tamarin_model_correspondence
#tamarin_model_lemmas Typing.deep
end Typing.Model
