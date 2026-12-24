-- The theory of `examples/regression/trace/soundness-sapic-let-match-else.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `soundness-sapic-let-match-else.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory SoundnessSapicLetMatchElse

begin

// Function signature and definition of the equational theory E

functions: fst/1, pair/2, snd/1
equations: fst(<x.1, x.2>) = x.1, snd(<x.1, x.2>) = x.2

heuristic: p

lemma different_pair_fails:
  exists-trace "∃ #i. Else( <'a', 'b'>, 'c' ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ #i. (Else( <'a', 'b'>, 'c' ) @ #i)"
*/
by sorry

lemma matching_pair_succeeds:
  exists-trace "∃ #i. Then( 'a', 'b' ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ #i. (Then( 'a', 'b' ) @ #i)"
*/
by sorry

lemma nonpair_fails:
  exists-trace "∃ #i. Else( 'a', 'b' ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ #i. (Else( 'a', 'b' ) @ #i)"
*/
by sorry

lemma matching_pair_never_fails:
  all-traces "∀ a b #i. (Else( <a, b>, b ) @ #i) ⇒ (⊥)"
/*
guarded formula characterizing all counter-examples:
"∃ a b #i. (Else( <a, b>, b ) @ #i)"
*/
by sorry

lemma else_never_pair:
  all-traces "∀ a b y #i. (Else( <a, b>, y ) @ #i) ⇒ (⊥)"
/*
guarded formula characterizing all counter-examples:
"∃ a b y #i. (Else( <a, b>, y ) @ #i)"
*/
by sorry

// process: in(y.1);
rule (modulo E) Init[color=#ffffff, issapicrule,
                     role='Process']:
   [ ] --[ Init( ) ]-> [ State_( ) ]

// process: in(y.1);
rule (modulo E) iny_0_[color=#ffffff, issapicrule,
                       role='Process']:
   [ State_( ), In( y.1 ) ] --> [ State_1( y.1 ) ]

// process: in(m.1);
rule (modulo E) inm_0_1[color=#ffffff, issapicrule,
                        role='Process']:
   [ State_1( y.1 ), In( m.1 ) ] --> [ State_11( m.1, y.1 ) ]

// process: let <x.1, =y.1>=m.1
rule (modulo E) letxym_0_11[color=#ffffff,
                            issapicrule, role='Process']:
   [ State_11( m.1, y.1 ) ] --> [ Let_111( m.1, m.1, y.1 ) ]

// process: let <x.1, =y.1>=m.1
rule (modulo E) letxym_1_11[color=#ffffff,
                            issapicrule, role='Process']:
   [ Let_111( <x.1, y.1>, m.1, y.1 ) ] --> [ State_111( m.1, x.1, y.1 ) ]

restriction Restr_letxym_2_11_1:
  "∀ x #NOW x.1.
    (Restr_letxym_2_11_1( x, x.1 ) @ #NOW) ⇒ (∀ x.2. (<x.2, x> = x.1) ⇒ (⊥))"
  // safety formula

// process: let <x.1, =y.1>=m.1
rule (modulo E) letxym_2_11[color=#ffffff,
                            issapicrule, role='Process']:
   [ Let_111( m.1, m.1, y.1 ) ]
  --[ Restr_letxym_2_11_1( y.1, m.1 ) ]->
   [ State_112( m.1, y.1 ) ]

// process: event Then( x.1, y.1 );
rule (modulo E) eventThenxy_0_111[color=#ffffff, issapicrule, role='Process']:
   [ State_111( m.1, x.1, y.1 ) ]
  --[ Then( x.1, y.1 ) ]->
   [ State_1111( m.1, x.1, y.1 ) ]

// process: 0
rule (modulo E) p_0_1111[color=#ffffff, issapicrule,
                         role='Process']:
   [ State_1111( m.1, x.1, y.1 ) ] --> [ ]

// process: event Else( m.1, y.1 );
rule (modulo E) eventElsemy_0_112[color=#ffffff, issapicrule, role='Process']:
   [ State_112( m.1, y.1 ) ]
  --[ Else( m.1, y.1 ) ]->
   [ State_1121( m.1, y.1 ) ]

// process: 0
rule (modulo E) p_0_1121[color=#ffffff, issapicrule,
                         role='Process']:
   [ State_1121( m.1, y.1 ) ] --> [ ]

restriction single_session:
  "∀ #i #j. ((Init( ) @ #i) ∧ (Init( ) @ #j)) ⇒ (#i = #j)"
  // safety formula

/* All wellformedness checks were successful. */


end
#end_spthy

#tamarin_dylean SoundnessSapicLetMatchElse.deep as SoundnessSapicLetMatchElse.Replay
