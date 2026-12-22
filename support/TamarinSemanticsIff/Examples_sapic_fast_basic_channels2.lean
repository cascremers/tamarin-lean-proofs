/- The spthy file from `channels2.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.DyLeanProof

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory ChannelTestTwo

begin

// Function signature and definition of the equational theory E

functions: fst/1, pair/2, snd/1
equations: fst(<x.1, x.2>) = x.1, snd(<x.1, x.2>) = x.2

heuristic: p

lemma received:
  all-traces "¬(∃ #i. Reached( ) @ #i)"
/*
guarded formula characterizing all counter-examples:
"∃ #i. (Reached( ) @ #i)"
*/
by sorry

// process: new c.1;
rule (modulo E) Init[color=#ffffff, issapicrule,
                     role='Process']:
   [ ] --[ Init( ) ]-> [ State_( ) ]

// process: new c.1;
rule (modulo E) newc_0_[color=#ffffff, issapicrule,
                        role='Process']:
   [ State_( ), Fr( c.1 ) ] --> [ State_1( c.1 ) ]

// process: P();
rule (modulo E) P_0_1[color=#ffffff, issapicrule,
                      role='Process']:
   [ State_1( c.1 ) ] --> [ State_11( c.1 ) ]

// process: new a.1;
rule (modulo E) newa_0_11[color=#6c8040, issapicrule,
                          role='P']:
   [ State_11( c.1 ), Fr( a.1 ) ] --> [ State_111( a.1, c.1 ) ]

// process: out(c.1,a.1);
rule (modulo E) outca_0_111[color=#6c8040,
                            issapicrule, role='P']:
   [ State_111( a.1, c.1 ) ]
  -->
   [ Message( c.1, a.1 ), Semistate_1111( a.1, c.1 ) ]

// process: out(c.1,a.1);
rule (modulo E) outca_1_111[color=#6c8040,
                            issapicrule, role='P']:
   [ Semistate_1111( a.1, c.1 ), Ack( c.1, a.1 ) ]
  -->
   [ State_1111( a.1, c.1 ) ]

// process: event Reached( );
rule (modulo E) eventReached_0_1111[color=#6c8040, issapicrule, role='P']:
   [ State_1111( a.1, c.1 ) ] --[ Reached( ) ]-> [ State_11111( a.1, c.1 ) ]

// process: 0
rule (modulo E) p_0_11111[color=#6c8040, issapicrule,
                          role='P']:
   [ State_11111( a.1, c.1 ) ] --> [ ]

restriction single_session:
  "∀ #i #j. ((Init( ) @ #i) ∧ (Init( ) @ #j)) ⇒ (#i = #j)"
  // safety formula

/*
WARNING: the following wellformedness checks failed!

Facts occur in the left-hand-side but not in any right-hand-side 
=================================================================

  1. in rule "outca_1_111":  factName `Ack' arity: 2 multiplicity: Linear
*/


end
#end_spthy

#tamarin_dylean ChannelTestTwo.deep as ChannelTestTwo.Model
namespace ChannelTestTwo.Model
#tamarin_model_correspondence
#tamarin_model_lemmas ChannelTestTwo.deep
end ChannelTestTwo.Model
