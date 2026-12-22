-- The theory of `examples/regression/trace/soundness-sapic-state-delete.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `soundness-sapic-state-delete.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory SoundnessSapicStateDelete

begin

// Function signature and definition of the equational theory E

functions: fst/1, pair/2, snd/1
equations: fst(<x.1, x.2>) = x.1, snd(<x.1, x.2>) = x.2

heuristic: p

lemma setup_reachable:
  exists-trace "∃ #i. Setup( ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ #i. (Setup( ) @ #i)"
*/
by sorry

lemma deletion_reaches_else:
  exists-trace
  "∃ #i #j.
    ((BeforeDelete( '0' ) @ #i) ∧ (MissingAfterDelete( ) @ #j)) ∧ (#i < #j)"
/*
guarded formula characterizing all satisfying traces:
"∃ #i #j.
  (BeforeDelete( '0' ) @ #i) ∧ (MissingAfterDelete( ) @ #j) ∧ #i < #j"
*/
by sorry

lemma deleted_unreachable:
  all-traces "∀ v #i. (B( v ) @ #i) ⇒ (⊥)"
/*
guarded formula characterizing all counter-examples:
"∃ v #i. (B( v ) @ #i)"
*/
by sorry

lemma control_deleted_unreachable:
  all-traces "∀ v #i. (UnexpectedRead( v ) @ #i) ⇒ (⊥)"
/*
guarded formula characterizing all counter-examples:
"∃ v #i. (UnexpectedRead( v ) @ #i)"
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

// process: Candidate();
rule (modulo E) Candidate_0_1[color=#ffffff,
                              issapicrule, role='Process']:
   [ State_1( ) ] --> [ State_11( ) ]

// process: new s.1;
rule (modulo E) news_0_11[color=#624080, issapicrule,
                          role='Candidate']:
   [ State_11( ), Fr( s.1 ) ] --> [ State_111( s.1 ) ]

// process: new StateChannel:channel;
rule (modulo E) newStateChannelchannel_0_111[color=#ffffff, issapicrule,
                                             role='Process']:
   [ State_111( s.1 ), Fr( StateChannel ) ]
  -->
   [ State_1111( StateChannel, s.1 ) ]

// process: insert s.1,'0';
rule (modulo E) inserts_0_1111[color=#624080,
                               issapicrule, role='Candidate']:
   [ State_1111( StateChannel, s.1 ) ]
  --[ Insert( s.1, '0' ) ]->
   [ State_11111( StateChannel, s.1 ) ]

// process: event Setup( );
rule (modulo E) eventSetup_0_11111[color=#624080, issapicrule, role='Candidate']:
   [ State_11111( StateChannel, s.1 ) ]
  --[ Setup( ) ]->
   [ State_111111( StateChannel, s.1 ) ]

// process: delete s.1;
rule (modulo E) deletes_0_111111[color=#624080,
                                 issapicrule, role='Candidate']:
   [ State_111111( StateChannel, s.1 ) ]
  --[ Delete( s.1 ) ]->
   [ State_1111111( StateChannel, s.1 ) ]

// process: lock s.1;
rule (modulo E) locks_0_1111111[color=#624080,
                                issapicrule, role='Candidate']:
   [ State_1111111( StateChannel, s.1 ), Fr( lock ) ]
  --[ Lock_0( '0', lock, s.1 ), Lock( '0', lock, s.1 ) ]->
   [ State_11111111( StateChannel, lock, s.1 ) ]

// process: lookup s.1 as v.1
rule (modulo E) lookupsasv_0_11111111[color=#624080, no_derivcheck, issapicrule,
                                      role='Candidate']:
   [ State_11111111( StateChannel, lock, s.1 ) ]
  --[ IsIn( s.1, v.1 ) ]->
   [ State_111111111( StateChannel, lock, s.1, v.1 ) ]

// process: lookup s.1 as v.1
rule (modulo E) lookupsasv_1_11111111[color=#624080, no_derivcheck, issapicrule,
                                      role='Candidate']:
   [ State_11111111( StateChannel, lock, s.1 ) ]
  --[ IsNotSet( s.1 ) ]->
   [ State_111111112( StateChannel, lock, s.1 ) ]

// process: event B( v.1 );
rule (modulo E) eventBv_0_111111111[color=#624080, issapicrule, role='Candidate']:
   [ State_111111111( StateChannel, lock, s.1, v.1 ) ]
  --[ B( v.1 ) ]->
   [ State_1111111111( StateChannel, lock, s.1, v.1 ) ]

// process: insert s.1,v.1;
rule (modulo E) insertsv_0_1111111111[color=#624080, issapicrule, role='Candidate']:
   [ State_1111111111( StateChannel, lock, s.1, v.1 ) ]
  --[ Insert( s.1, v.1 ) ]->
   [ State_11111111111( StateChannel, lock, s.1, v.1 ) ]

// process: unlock s.1;
rule (modulo E) unlocks_0_11111111111[color=#624080, issapicrule, role='Candidate']:
   [ State_11111111111( StateChannel, lock, s.1, v.1 ) ]
  --[ Unlock_0( '0', lock, s.1 ), Unlock( '0', lock, s.1 ) ]->
   [ State_111111111111( StateChannel, lock, s.1, v.1 ) ]

// process: 0
rule (modulo E) p_0_111111111111[color=#624080, issapicrule,
                                 role='Candidate']:
   [ State_111111111111( StateChannel, lock, s.1, v.1 ) ] --> [ ]

// process: 0
rule (modulo E) p_0_111111112[color=#624080, issapicrule,
                              role='Candidate']:
   [ State_111111112( StateChannel, lock, s.1 ) ] --> [ ]

// process: Control();
rule (modulo E) Control_0_2[color=#ffffff,
                            issapicrule, role='Process']:
   [ State_2( ) ] --> [ State_21( ) ]

// process: new s.2;
rule (modulo E) news_0_21[color=#80407e, issapicrule,
                          role='Control']:
   [ State_21( ), Fr( s.2 ) ] --> [ State_211( s.2 ) ]

// process: new StateChannel.1:channel;
rule (modulo E) newStateChannelchannel_0_211[color=#ffffff, issapicrule,
                                             role='Process']:
   [ State_211( s.2 ), Fr( StateChannel.1 ) ]
  -->
   [ State_2111( StateChannel.1, s.2 ) ]

// process: insert s.2,'0';
rule (modulo E) inserts_0_2111[color=#80407e,
                               issapicrule, role='Control']:
   [ State_2111( StateChannel.1, s.2 ) ]
  --[ Insert( s.2, '0' ) ]->
   [ State_21111( StateChannel.1, s.2 ) ]

// process: lookup s.2 as before.1
rule (modulo E) lookupsasbefore_0_21111[color=#80407e, no_derivcheck, issapicrule,
                                        role='Control']:
   [ State_21111( StateChannel.1, s.2 ) ]
  --[ IsIn( s.2, before.1 ) ]->
   [ State_211111( StateChannel.1, before.1, s.2 ) ]

// process: lookup s.2 as before.1
rule (modulo E) lookupsasbefore_1_21111[color=#80407e, no_derivcheck, issapicrule,
                                        role='Control']:
   [ State_21111( StateChannel.1, s.2 ) ]
  --[ IsNotSet( s.2 ) ]->
   [ State_211112( StateChannel.1, s.2 ) ]

// process: event BeforeDelete( before.1 );
rule (modulo E) eventBeforeDeletebefore_0_211111[color=#80407e, issapicrule,
                                                 role='Control']:
   [ State_211111( StateChannel.1, before.1, s.2 ) ]
  --[ BeforeDelete( before.1 ) ]->
   [ State_2111111( StateChannel.1, before.1, s.2 ) ]

// process: delete s.2;
rule (modulo E) deletes_0_2111111[color=#80407e,
                                  issapicrule, role='Control']:
   [ State_2111111( StateChannel.1, before.1, s.2 ) ]
  --[ Delete( s.2 ) ]->
   [ State_21111111( StateChannel.1, before.1, s.2 ) ]

// process: lock s.2;
rule (modulo E) locks_0_21111111[color=#80407e,
                                 issapicrule, role='Control']:
   [ State_21111111( StateChannel.1, before.1, s.2 ), Fr( lock.1 ) ]
  --[ Lock_1( '1', lock.1, s.2 ), Lock( '1', lock.1, s.2 ) ]->
   [ State_211111111( StateChannel.1, before.1, lock.1, s.2 ) ]

// process: lookup s.2 as v.2
rule (modulo E) lookupsasv_0_211111111[color=#80407e, no_derivcheck, issapicrule,
                                       role='Control']:
   [ State_211111111( StateChannel.1, before.1, lock.1, s.2 ) ]
  --[ IsIn( s.2, v.2 ) ]->
   [ State_2111111111( StateChannel.1, before.1, lock.1, s.2, v.2 ) ]

// process: lookup s.2 as v.2
rule (modulo E) lookupsasv_1_211111111[color=#80407e, no_derivcheck, issapicrule,
                                       role='Control']:
   [ State_211111111( StateChannel.1, before.1, lock.1, s.2 ) ]
  --[ IsNotSet( s.2 ) ]->
   [ State_2111111112( StateChannel.1, before.1, lock.1, s.2 ) ]

// process: event UnexpectedRead( v.2 );
rule (modulo E) eventUnexpectedReadv_0_2111111111[color=#80407e, issapicrule,
                                                  role='Control']:
   [ State_2111111111( StateChannel.1, before.1, lock.1, s.2, v.2 ) ]
  --[ UnexpectedRead( v.2 ) ]->
   [ State_21111111111( StateChannel.1, before.1, lock.1, s.2, v.2 ) ]

// process: insert s.2,v.2;
rule (modulo E) insertsv_0_21111111111[color=#80407e, issapicrule, role='Control']:
   [ State_21111111111( StateChannel.1, before.1, lock.1, s.2, v.2 ) ]
  --[ Insert( s.2, v.2 ) ]->
   [ State_211111111111( StateChannel.1, before.1, lock.1, s.2, v.2 ) ]

// process: unlock s.2;
rule (modulo E) unlocks_0_211111111111[color=#80407e, issapicrule, role='Control']:
   [ State_211111111111( StateChannel.1, before.1, lock.1, s.2, v.2 ) ]
  --[ Unlock_1( '1', lock.1, s.2 ), Unlock( '1', lock.1, s.2 ) ]->
   [ State_2111111111111( StateChannel.1, before.1, lock.1, s.2, v.2 ) ]

// process: 0
rule (modulo E) p_0_2111111111111[color=#80407e,
                                  issapicrule, role='Control']:
   [ State_2111111111111( StateChannel.1, before.1, lock.1, s.2, v.2 ) ]
  -->
   [ ]

// process: event MissingAfterDelete( );
rule (modulo E) eventMissingAfterDelete_0_2111111112[color=#80407e, issapicrule,
                                                     role='Control']:
   [ State_2111111112( StateChannel.1, before.1, lock.1, s.2 ) ]
  --[ MissingAfterDelete( ) ]->
   [ State_21111111121( StateChannel.1, before.1, lock.1, s.2 ) ]

// process: unlock s.2;
rule (modulo E) unlocks_0_21111111121[color=#80407e, issapicrule, role='Control']:
   [ State_21111111121( StateChannel.1, before.1, lock.1, s.2 ) ]
  --[ Unlock_1( '1', lock.1, s.2 ), Unlock( '1', lock.1, s.2 ) ]->
   [ State_211111111211( StateChannel.1, before.1, lock.1, s.2 ) ]

// process: 0
rule (modulo E) p_0_211111111211[color=#80407e, issapicrule,
                                 role='Control']:
   [ State_211111111211( StateChannel.1, before.1, lock.1, s.2 ) ] --> [ ]

// process: 0
rule (modulo E) p_0_211112[color=#80407e, issapicrule,
                           role='Control']:
   [ State_211112( StateChannel.1, s.2 ) ] --> [ ]

restriction set_in:
  "∀ x y #t3.
    (IsIn( x, y ) @ #t3) ⇒
    (∃ #t2.
      (((Insert( x, y ) @ #t2) ∧ (#t2 < #t3)) ∧
       (∀ #t1. (Delete( x ) @ #t1) ⇒ ((#t1 < #t2) ∨ (#t3 < #t1)))) ∧
      (∀ #t1 yp.
        (Insert( x, yp ) @ #t1) ⇒ (((#t1 < #t2) ∨ (#t1 = #t2)) ∨ (#t3 < #t1))))"

restriction set_notin:
  "∀ x #t3.
    (IsNotSet( x ) @ #t3) ⇒
    ((∀ #t1 y. (Insert( x, y ) @ #t1) ⇒ (#t3 < #t1)) ∨
     (∃ #t1.
       ((Delete( x ) @ #t1) ∧ (#t1 < #t3)) ∧
       (∀ #t2 y. ((Insert( x, y ) @ #t2) ∧ (#t2 < #t3)) ⇒ (#t2 < #t1))))"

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

restriction locking_1:
  "∀ p pp l x lp #t1 #t3.
    ((Lock_1( p, l, x ) @ #t1) ∧ (Lock( pp, lp, x ) @ #t3)) ⇒
    ((((#t1 < #t3) ∧
       (∃ #t2.
         (((((Unlock_1( p, l, x ) @ #t2) ∧ (#t1 < #t2)) ∧ (#t2 < #t3)) ∧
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

#tamarin_dylean SoundnessSapicStateDelete.deep as SoundnessSapicStateDelete.Replay
