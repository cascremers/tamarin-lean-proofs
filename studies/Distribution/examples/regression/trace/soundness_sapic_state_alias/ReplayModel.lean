-- The theory of `examples/regression/trace/soundness-sapic-state-alias.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `soundness-sapic-state-alias.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory SoundnessSapicStateAlias

begin

// Function signature and definition of the equational theory E

functions: fst/1, pair/2, snd/1
equations: fst(<x.1, x.2>) = x.1, snd(<x.1, x.2>) = x.2

heuristic: p

lemma alias_read:
  exists-trace "∃ #i. B( '0' ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ #i. (B( '0' ) @ #i)"
*/
by sorry

lemma stored_value:
  all-traces "∀ v #i. (B( v ) @ #i) ⇒ (v = '0')"
/*
guarded formula characterizing all counter-examples:
"∃ v #i. (B( v ) @ #i) ∧ ¬(v = '0')"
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

// process: insert s.1,'0';
rule (modulo E) inserts_0_11[color=#ffffff,
                             issapicrule, role='Process']:
   [ State_11( StateChannel, s.1 ) ]
  --[ Insert( s.1, '0' ) ]->
   [ State_111( StateChannel, s.1 ) ]

// process: out(s.1);
rule (modulo E) outs_0_111[color=#ffffff,
                           issapicrule, role='Process']:
   [ State_111( StateChannel, s.1 ) ]
  -->
   [ State_1111( StateChannel, s.1 ), Out( s.1 ) ]

// process: in(t.1);
rule (modulo E) int_0_1111[color=#ffffff,
                           issapicrule, role='Process']:
   [ State_1111( StateChannel, s.1 ), In( t.1 ) ]
  -->
   [ State_11111( StateChannel, s.1, t.1 ) ]

// process: lock t.1;
rule (modulo E) lockt_0_11111[color=#ffffff,
                              issapicrule, role='Process']:
   [ State_11111( StateChannel, s.1, t.1 ), Fr( lock ) ]
  --[ Lock_0( '0', lock, t.1 ), Lock( '0', lock, t.1 ) ]->
   [ State_111111( StateChannel, lock, s.1, t.1 ) ]

// process: lookup t.1 as v.1
rule (modulo E) lookuptasv_0_111111[color=#ffffff, no_derivcheck, issapicrule, role='Process']:
   [ State_111111( StateChannel, lock, s.1, t.1 ) ]
  --[ IsIn( t.1, v.1 ) ]->
   [ State_1111111( StateChannel, lock, s.1, t.1, v.1 ) ]

// process: lookup t.1 as v.1
rule (modulo E) lookuptasv_1_111111[color=#ffffff, no_derivcheck, issapicrule, role='Process']:
   [ State_111111( StateChannel, lock, s.1, t.1 ) ]
  --[ IsNotSet( t.1 ) ]->
   [ State_1111112( StateChannel, lock, s.1, t.1 ) ]

// process: event B( v.1 );
rule (modulo E) eventBv_0_1111111[color=#ffffff, issapicrule, role='Process']:
   [ State_1111111( StateChannel, lock, s.1, t.1, v.1 ) ]
  --[ B( v.1 ) ]->
   [ State_11111111( StateChannel, lock, s.1, t.1, v.1 ) ]

// process: insert t.1,v.1;
rule (modulo E) inserttv_0_11111111[color=#ffffff, issapicrule, role='Process']:
   [ State_11111111( StateChannel, lock, s.1, t.1, v.1 ) ]
  --[ Insert( t.1, v.1 ) ]->
   [ State_111111111( StateChannel, lock, s.1, t.1, v.1 ) ]

// process: unlock t.1;
rule (modulo E) unlockt_0_111111111[color=#ffffff,
                                    issapicrule, role='Process']:
   [ State_111111111( StateChannel, lock, s.1, t.1, v.1 ) ]
  --[ Unlock_0( '0', lock, t.1 ), Unlock( '0', lock, t.1 ) ]->
   [ State_1111111111( StateChannel, lock, s.1, t.1, v.1 ) ]

// process: 0
rule (modulo E) p_0_1111111111[color=#ffffff, issapicrule,
                               role='Process']:
   [ State_1111111111( StateChannel, lock, s.1, t.1, v.1 ) ] --> [ ]

// process: 0
rule (modulo E) p_0_1111112[color=#ffffff, issapicrule,
                            role='Process']:
   [ State_1111112( StateChannel, lock, s.1, t.1 ) ] --> [ ]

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

#tamarin_dylean SoundnessSapicStateAlias.deep as SoundnessSapicStateAlias.Replay
