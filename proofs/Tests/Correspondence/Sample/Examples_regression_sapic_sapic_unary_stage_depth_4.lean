/- The spthy file from `sapic-unary-stage-depth-4.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.DyLeanProof

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory SapicUnaryStageDepth4

begin

// Function signature and definition of the equational theory E

functions: c/1, d/1 [destructor], fst/1, pair/2, snd/1
equations: d(c(x)) = x, fst(<x.1, x.2>) = x.1, snd(<x.1, x.2>) = x.2

heuristic: p

// process: let x.1=d(c(d(c(d(c(d(c('ok'))))))))
rule (modulo E) Init[color=#ffffff, issapicrule,
                     role='Process']:
   [ ] --[ Init( ) ]-> [ State_( ) ]

// process: let x.1=d(c(d(c(d(c(d(c('ok'))))))))
rule (modulo E) letxdcdcdcdcok_0_[color=#ffffff, issapicrule,
                                  role='Process']:
   [ State_( ) ] --> [ Let_1( c('ok') ) ]

// process: let x.1=d(c(d(c(d(c(d(c('ok'))))))))
rule (modulo E) letxdcdcdcdcok_1_[color=#ffffff, no_derivcheck,
                                  issapicrule, role='Process']:
   [ Let_1( c(x.2) ) ] --> [ Let_01( x.2 ) ]

restriction Restr_letxdcdcdcdcok_2__1:
  "∀ #NOW.
    (Restr_letxdcdcdcdcok_2__1( ) @ #NOW) ⇒ (∀ x. (c(x) = c('ok')) ⇒ (⊥))"
  // safety formula

// process: let x.1=d(c(d(c(d(c(d(c('ok'))))))))
rule (modulo E) letxdcdcdcdcok_2_[color=#ffffff, issapicrule,
                                  role='Process']:
   [ Let_1( c('ok') ) ] --[ Restr_letxdcdcdcdcok_2__1( ) ]-> [ State_2( ) ]

// process: let x.1=d(c(d(c(d(c(d(c('ok'))))))))
rule (modulo E) letxdcdcdcdcok_3_[color=#ffffff, issapicrule,
                                  role='Process']:
   [ Let_01( destructor.4 ) ]
  -->
   [ Let_02( c(destructor.4), destructor.4 ) ]

restriction Restr_letxdcdcdcdcok_4__1:
  "∀ x #NOW.
    (Restr_letxdcdcdcdcok_4__1( x ) @ #NOW) ⇒
    (∀ destructor. (destructor = x) ⇒ (⊥))"
  // safety formula

// process: let x.1=d(c(d(c(d(c(d(c('ok'))))))))
rule (modulo E) letxdcdcdcdcok_4_[color=#ffffff, issapicrule,
                                  role='Process']:
   [ Let_01( destructor.7 ) ]
  --[ Restr_letxdcdcdcdcok_4__1( destructor.7 ) ]->
   [ State_2( ) ]

// process: let x.1=d(c(d(c(d(c(d(c('ok'))))))))
rule (modulo E) letxdcdcdcdcok_5_[color=#ffffff, no_derivcheck,
                                  issapicrule, role='Process']:
   [ Let_02( c(x.2), destructor.4 ) ] --> [ Let_03( x.2 ) ]

restriction Restr_letxdcdcdcdcok_6__1:
  "∀ x #NOW.
    (Restr_letxdcdcdcdcok_6__1( x ) @ #NOW) ⇒ (∀ x.1. (c(x.1) = x) ⇒ (⊥))"
  // safety formula

// process: let x.1=d(c(d(c(d(c(d(c('ok'))))))))
rule (modulo E) letxdcdcdcdcok_6_[color=#ffffff, issapicrule,
                                  role='Process']:
   [ Let_02( c(destructor.4), destructor.4 ) ]
  --[ Restr_letxdcdcdcdcok_6__1( c(destructor.4) ) ]->
   [ State_2( ) ]

// process: let x.1=d(c(d(c(d(c(d(c('ok'))))))))
rule (modulo E) letxdcdcdcdcok_7_[color=#ffffff, issapicrule,
                                  role='Process']:
   [ Let_03( destructor.5 ) ]
  -->
   [ Let_04( c(destructor.5), destructor.5 ) ]

restriction Restr_letxdcdcdcdcok_8__1:
  "∀ x #NOW.
    (Restr_letxdcdcdcdcok_8__1( x ) @ #NOW) ⇒
    (∀ destructor. (destructor = x) ⇒ (⊥))"
  // safety formula

// process: let x.1=d(c(d(c(d(c(d(c('ok'))))))))
rule (modulo E) letxdcdcdcdcok_8_[color=#ffffff, issapicrule,
                                  role='Process']:
   [ Let_03( destructor.8 ) ]
  --[ Restr_letxdcdcdcdcok_8__1( destructor.8 ) ]->
   [ State_2( ) ]

// process: let x.1=d(c(d(c(d(c(d(c('ok'))))))))
rule (modulo E) letxdcdcdcdcok_9_[color=#ffffff, no_derivcheck,
                                  issapicrule, role='Process']:
   [ Let_04( c(x.2), destructor.5 ) ] --> [ Let_05( x.2 ) ]

restriction Restr_letxdcdcdcdcok_10__1:
  "∀ x #NOW.
    (Restr_letxdcdcdcdcok_10__1( x ) @ #NOW) ⇒ (∀ x.1. (c(x.1) = x) ⇒ (⊥))"
  // safety formula

// process: let x.1=d(c(d(c(d(c(d(c('ok'))))))))
rule (modulo E) letxdcdcdcdcok_10_[color=#ffffff, issapicrule,
                                   role='Process']:
   [ Let_04( c(destructor.5), destructor.5 ) ]
  --[ Restr_letxdcdcdcdcok_10__1( c(destructor.5) ) ]->
   [ State_2( ) ]

// process: let x.1=d(c(d(c(d(c(d(c('ok'))))))))
rule (modulo E) letxdcdcdcdcok_11_[color=#ffffff, issapicrule,
                                   role='Process']:
   [ Let_05( destructor.6 ) ]
  -->
   [ Let_06( c(destructor.6), destructor.6 ) ]

restriction Restr_letxdcdcdcdcok_12__1:
  "∀ x #NOW.
    (Restr_letxdcdcdcdcok_12__1( x ) @ #NOW) ⇒
    (∀ destructor. (destructor = x) ⇒ (⊥))"
  // safety formula

// process: let x.1=d(c(d(c(d(c(d(c('ok'))))))))
rule (modulo E) letxdcdcdcdcok_12_[color=#ffffff, issapicrule,
                                   role='Process']:
   [ Let_05( destructor.9 ) ]
  --[ Restr_letxdcdcdcdcok_12__1( destructor.9 ) ]->
   [ State_2( ) ]

// process: let x.1=d(c(d(c(d(c(d(c('ok'))))))))
rule (modulo E) letxdcdcdcdcok_13_[color=#ffffff, no_derivcheck,
                                   issapicrule, role='Process']:
   [ Let_06( c(x.2), destructor.6 ) ] --> [ Let_07( x.2 ) ]

restriction Restr_letxdcdcdcdcok_14__1:
  "∀ x #NOW.
    (Restr_letxdcdcdcdcok_14__1( x ) @ #NOW) ⇒ (∀ x.1. (c(x.1) = x) ⇒ (⊥))"
  // safety formula

// process: let x.1=d(c(d(c(d(c(d(c('ok'))))))))
rule (modulo E) letxdcdcdcdcok_14_[color=#ffffff, issapicrule,
                                   role='Process']:
   [ Let_06( c(destructor.6), destructor.6 ) ]
  --[ Restr_letxdcdcdcdcok_14__1( c(destructor.6) ) ]->
   [ State_2( ) ]

// process: let x.1=d(c(d(c(d(c(d(c('ok'))))))))
rule (modulo E) letxdcdcdcdcok_15_[color=#ffffff, issapicrule,
                                   role='Process']:
   [ Let_07( x.1 ) ] --> [ State_1( x.1 ) ]

restriction Restr_letxdcdcdcdcok_16__1:
  "∀ x #NOW.
    (Restr_letxdcdcdcdcok_16__1( x ) @ #NOW) ⇒ (∀ x.1. (x.1 = x) ⇒ (⊥))"
  // safety formula

// process: let x.1=d(c(d(c(d(c(d(c('ok'))))))))
rule (modulo E) letxdcdcdcdcok_16_[color=#ffffff, issapicrule,
                                   role='Process']:
   [ Let_07( destructor.10 ) ]
  --[ Restr_letxdcdcdcdcok_16__1( destructor.10 ) ]->
   [ State_2( ) ]

// process: event Done( x.1 );
rule (modulo E) eventDonex_0_1[color=#ffffff, issapicrule, role='Process']:
   [ State_1( x.1 ) ] --[ Done( x.1 ) ]-> [ State_11( x.1 ) ]

// process: 0
rule (modulo E) p_0_11[color=#ffffff, issapicrule,
                       role='Process']:
   [ State_11( x.1 ) ] --> [ ]

// process: event Fail( );
rule (modulo E) eventFail_0_2[color=#ffffff,
                              issapicrule, role='Process']:
   [ State_2( ) ] --[ Fail( ) ]-> [ State_21( ) ]

// process: 0
rule (modulo E) p_0_21[color=#ffffff, issapicrule,
                       role='Process']:
   [ State_21( ) ] --> [ ]

restriction single_session:
  "∀ #i #j. ((Init( ) @ #i) ∧ (Init( ) @ #j)) ⇒ (#i = #j)"
  // safety formula

/* All wellformedness checks were successful. */


end
#end_spthy

#tamarin_dylean SapicUnaryStageDepth4.deep as SapicUnaryStageDepth4.Model
namespace SapicUnaryStageDepth4.Model
#tamarin_model_correspondence
#tamarin_model_lemmas SapicUnaryStageDepth4.deep
end SapicUnaryStageDepth4.Model
