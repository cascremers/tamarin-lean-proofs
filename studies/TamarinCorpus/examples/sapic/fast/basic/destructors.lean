-- The theory of `examples/sapic/fast/basic/destructors.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `destructors.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory Destructors

begin

// Function signature and definition of the equational theory E

functions: fst/1, pair/2, sdec/2 [destructor], senc/2, snd/1
equations:
    fst(<x.1, x.2>) = x.1,
    sdec(k, senc(k, m)) = m,
    snd(<x.1, x.2>) = x.2

heuristic: p

section{* Testing the pattern matching with let destructors *}

lemma else:
  exists-trace "∃ #t. Else( ) @ #t"
/*
guarded formula characterizing all satisfying traces:
"∃ #t. (Else( ) @ #t)"
*/
by sorry

lemma main:
  exists-trace "∃ m #t. Dec( m ) @ #t"
/*
guarded formula characterizing all satisfying traces:
"∃ m #t. (Dec( m ) @ #t)"
*/
by sorry

lemma main2:
  all-traces "∀ m #t. (Dec( m ) @ #t) ⇒ (m = '1')"
/*
guarded formula characterizing all counter-examples:
"∃ m #t. (Dec( m ) @ #t) ∧ ¬(m = '1')"
*/
by sorry

// process: new k.1;
rule (modulo E) Init[color=#ffffff, issapicrule,
                     role='Process']:
   [ ] --[ Init( ) ]-> [ State_( ) ]

// process: new k.1;
rule (modulo E) newk_0_[color=#ffffff, issapicrule,
                        role='Process']:
   [ State_( ), Fr( k.1 ) ] --> [ State_1( k.1 ) ]

// process: out(senc(k.1, '1'));
rule (modulo E) outsenck_0_1[color=#ffffff, issapicrule, role='Process']:
   [ State_1( k.1 ) ] --> [ State_11( k.1 ), Out( senc(k.1, '1') ) ]

// process: in(x.1);
rule (modulo E) inx_0_11[color=#ffffff, issapicrule,
                         role='Process']:
   [ State_11( k.1 ), In( x.1 ) ] --> [ State_111( k.1, x.1 ) ]

// process: let y.1=sdec(k.1, x.1)
rule (modulo E) letysdeckx_0_111[color=#ffffff, issapicrule, role='Process']:
   [ State_111( k.1, x.1 ) ] --> [ Let_1111( <k.1, x.1>, k.1, x.1 ) ]

// process: let y.1=sdec(k.1, x.1)
rule (modulo E) letysdeckx_1_111[color=#ffffff, no_derivcheck, issapicrule,
                                 role='Process']:
   [ Let_1111( <k.2, senc(k.2, m.2)>, k.1, x.1 ) ]
  -->
   [ Let_11101( m.2, k.1, x.1 ) ]

restriction Restr_letysdeckx_2_111_1:
  "∀ x #NOW.
    (Restr_letysdeckx_2_111_1( x ) @ #NOW) ⇒
    (∀ k m. (<k, senc(k, m)> = x) ⇒ (⊥))"
  // safety formula

// process: let y.1=sdec(k.1, x.1)
rule (modulo E) letysdeckx_2_111[color=#ffffff, issapicrule, role='Process']:
   [ Let_1111( <k.1, x.1>, k.1, x.1 ) ]
  --[ Restr_letysdeckx_2_111_1( <k.1, x.1> ) ]->
   [ State_1112( k.1, x.1 ) ]

// process: let y.1=sdec(k.1, x.1)
rule (modulo E) letysdeckx_3_111[color=#ffffff, issapicrule, role='Process']:
   [ Let_11101( y.1, k.1, x.1 ) ] --> [ State_1111( k.1, x.1, y.1 ) ]

restriction Restr_letysdeckx_4_111_1:
  "∀ x #NOW. (Restr_letysdeckx_4_111_1( x ) @ #NOW) ⇒ (∀ y. (y = x) ⇒ (⊥))"
  // safety formula

// process: let y.1=sdec(k.1, x.1)
rule (modulo E) letysdeckx_4_111[color=#ffffff, issapicrule, role='Process']:
   [ Let_11101( destructor.4, k.1, x.1 ) ]
  --[ Restr_letysdeckx_4_111_1( destructor.4 ) ]->
   [ State_1112( k.1, x.1 ) ]

// process: event Dec( y.1 );
rule (modulo E) eventDecy_0_1111[color=#ffffff, issapicrule, role='Process']:
   [ State_1111( k.1, x.1, y.1 ) ]
  --[ Dec( y.1 ) ]->
   [ State_11111( k.1, x.1, y.1 ) ]

// process: out(y.1);
rule (modulo E) outy_0_11111[color=#ffffff,
                             issapicrule, role='Process']:
   [ State_11111( k.1, x.1, y.1 ) ]
  -->
   [ State_111111( k.1, x.1, y.1 ), Out( y.1 ) ]

// process: 0
rule (modulo E) p_0_111111[color=#ffffff, issapicrule,
                           role='Process']:
   [ State_111111( k.1, x.1, y.1 ) ] --> [ ]

// process: event Else( );
rule (modulo E) eventElse_0_1112[color=#ffffff,
                                 issapicrule, role='Process']:
   [ State_1112( k.1, x.1 ) ] --[ Else( ) ]-> [ State_11121( k.1, x.1 ) ]

// process: 0
rule (modulo E) p_0_11121[color=#ffffff, issapicrule,
                          role='Process']:
   [ State_11121( k.1, x.1 ) ] --> [ ]

restriction single_session:
  "∀ #i #j. ((Init( ) @ #i) ∧ (Init( ) @ #j)) ⇒ (#i = #j)"
  // safety formula

/* All wellformedness checks were successful. */


end
#end_spthy

#tamarin_dylean Destructors.deep as Destructors.Replay
