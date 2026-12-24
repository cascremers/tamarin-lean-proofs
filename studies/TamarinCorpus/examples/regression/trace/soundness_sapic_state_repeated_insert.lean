-- The theory of `examples/regression/trace/soundness-sapic-state-repeated-insert.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `soundness-sapic-state-repeated-insert.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory SoundnessSapicStateRepeatedInsert

begin

// Function signature and definition of the equational theory E

functions: fst/1, pair/2, snd/1
equations: fst(<x.1, x.2>) = x.1, snd(<x.1, x.2>) = x.2

heuristic: p

lemma successive_values:
  exists-trace "∃ #i #j. ((B( 'a' ) @ #i) ∧ (B( 'b' ) @ #j)) ∧ (#i < #j)"
/*
guarded formula characterizing all satisfying traces:
"∃ #i #j. (B( 'a' ) @ #i) ∧ (B( 'b' ) @ #j) ∧ #i < #j"
*/
by sorry

// process: new s.1;
rule (modulo E) Init[color=#ffffff, issapicrule,
                     role='Process']:
   [ ] --[ Init( ) ]-> [ State_( ) ]

// process: new s.1;
rule (modulo E) news_0_[color=#ffffff, issapicrule,
                        role='Process']:
   [ State_( ), Fr( s.1 ) ] --> [ State_1( s.1 ) ]

// process: new StateChannel:channel;
rule (modulo E) newStateChannelchannel_0_1[color=#ffffff, issapicrule, role='Process']:
   [ State_1( s.1 ), Fr( StateChannel ) ]
  -->
   [ State_11( StateChannel, s.1 ) ]

// process: !
rule (modulo E) p_0_11[color=#ffffff, issapicrule,
                       role='Process']:
   [ State_11( StateChannel, s.1 ) ]
  -->
   [ !Semistate_111( StateChannel, s.1 ) ]

// process: !
rule (modulo E) p_1_11[color=#ffffff, issapicrule,
                       role='Process']:
   [ !Semistate_111( StateChannel, s.1 ) ]
  -->
   [ State_111( StateChannel, s.1 ) ]

// process: |
rule (modulo E) p_0_111[color=#ffffff, issapicrule,
                        role='Process']:
   [ State_111( StateChannel, s.1 ) ]
  -->
   [ State_1111( StateChannel, s.1 ), State_1112( StateChannel, s.1 ) ]

// process: in(x.1);
rule (modulo E) inx_0_1111[color=#ffffff,
                           issapicrule, role='Process']:
   [ State_1111( StateChannel, s.1 ), In( x.1 ) ]
  -->
   [ State_11111( StateChannel, s.1, x.1 ) ]

// process: insert s.1,x.1;
rule (modulo E) insertsx_0_11111[color=#ffffff, issapicrule, role='Process']:
   [ State_11111( StateChannel, s.1, x.1 ) ]
  --[ Insert( s.1, x.1 ) ]->
   [ State_111111( StateChannel, s.1, x.1 ) ]

// process: 0
rule (modulo E) p_0_111111[color=#ffffff, issapicrule,
                           role='Process']:
   [ State_111111( StateChannel, s.1, x.1 ) ] --> [ ]

// process: !
rule (modulo E) p_0_1112[color=#ffffff, issapicrule,
                         role='Process']:
   [ State_1112( StateChannel, s.1 ) ]
  -->
   [ !Semistate_11121( StateChannel, s.1 ) ]

// process: !
rule (modulo E) p_1_1112[color=#ffffff, issapicrule,
                         role='Process']:
   [ !Semistate_11121( StateChannel, s.1 ) ]
  -->
   [ State_11121( StateChannel, s.1 ) ]

// process: lock s.1;
rule (modulo E) locks_0_11121[color=#ffffff,
                              issapicrule, role='Process']:
   [ State_11121( StateChannel, s.1 ), Fr( lock ) ]
  --[ Lock_0( '0', lock, s.1 ), Lock( '0', lock, s.1 ) ]->
   [ State_111211( StateChannel, lock, s.1 ) ]

// process: lookup s.1 as v.1
rule (modulo E) lookupsasv_0_111211[color=#ffffff, no_derivcheck, issapicrule, role='Process']:
   [ State_111211( StateChannel, lock, s.1 ) ]
  --[ IsIn( s.1, v.1 ) ]->
   [ State_1112111( StateChannel, lock, s.1, v.1 ) ]

// process: lookup s.1 as v.1
rule (modulo E) lookupsasv_1_111211[color=#ffffff, no_derivcheck, issapicrule, role='Process']:
   [ State_111211( StateChannel, lock, s.1 ) ]
  --[ IsNotSet( s.1 ) ]->
   [ State_1112112( StateChannel, lock, s.1 ) ]

// process: event B( v.1 );
rule (modulo E) eventBv_0_1112111[color=#ffffff, issapicrule, role='Process']:
   [ State_1112111( StateChannel, lock, s.1, v.1 ) ]
  --[ B( v.1 ) ]->
   [ State_11121111( StateChannel, lock, s.1, v.1 ) ]

// process: insert s.1,v.1;
rule (modulo E) insertsv_0_11121111[color=#ffffff, issapicrule, role='Process']:
   [ State_11121111( StateChannel, lock, s.1, v.1 ) ]
  --[ Insert( s.1, v.1 ) ]->
   [ State_111211111( StateChannel, lock, s.1, v.1 ) ]

// process: unlock s.1;
rule (modulo E) unlocks_0_111211111[color=#ffffff,
                                    issapicrule, role='Process']:
   [ State_111211111( StateChannel, lock, s.1, v.1 ) ]
  --[ Unlock_0( '0', lock, s.1 ), Unlock( '0', lock, s.1 ) ]->
   [ State_1112111111( StateChannel, lock, s.1, v.1 ) ]

// process: 0
rule (modulo E) p_0_1112111111[color=#ffffff, issapicrule,
                               role='Process']:
   [ State_1112111111( StateChannel, lock, s.1, v.1 ) ] --> [ ]

// process: 0
rule (modulo E) p_0_1112112[color=#ffffff, issapicrule,
                            role='Process']:
   [ State_1112112( StateChannel, lock, s.1 ) ] --> [ ]

restriction set_in:
  "∀ x y #t3.
    (IsIn( x, y ) @ #t3) ⇒
    (∃ #t2.
      ((Insert( x, y ) @ #t2) ∧ (#t2 < #t3)) ∧
      (∀ #t1 yp.
        (Insert( x, yp ) @ #t1) ⇒ (((#t1 < #t2) ∨ (#t1 = #t2)) ∨ (#t3 < #t1))))"

restriction set_notin:
  "∀ x #t3.
    (IsNotSet( x ) @ #t3) ⇒ (∀ #t1 y. (Insert( x, y ) @ #t1) ⇒ (#t3 < #t1))"
  // safety formula

restriction single_session:
  "∀ #i #j. ((Init( ) @ #i) ∧ (Init( ) @ #j)) ⇒ (#i = #j)"
  // safety formula

restriction locking_0:
  "∀ p pp l x lp #t1 #t3.
    ((Lock_0( p, l, x ) @ #t1) ∧ (Lock( pp, lp, x ) @ #t3)) ⇒
    ((((#t1 < #t3) ∧
       (∃ #t2.
         (((((Unlock_0( p, l, x ) @ #t2) ∧ (#t1 < #t2)) ∧ (#t2 < #t3)) ∧
           (∀ #t0 pp.1. (Unlock( pp.1, l, x ) @ #t0) ⇒ (#t0 = #t2))) ∧
          (∀ pp.1 lpp #t0.
            (Lock( pp.1, lpp, x ) @ #t0) ⇒
            (((#t0 < #t1) ∨ (#t0 = #t1)) ∨ (#t2 < #t0)))) ∧
         (∀ pp.1 lpp #t0.
           (Unlock( pp.1, lpp, x ) @ #t0) ⇒
           (((#t0 < #t1) ∨ (#t2 < #t0)) ∨ (#t2 = #t0))))) ∨
      (#t3 < #t1)) ∨
     (#t1 = #t3))"

/* All wellformedness checks were successful. */


end
#end_spthy

#tamarin_dylean SoundnessSapicStateRepeatedInsert.deep as SoundnessSapicStateRepeatedInsert.Replay
