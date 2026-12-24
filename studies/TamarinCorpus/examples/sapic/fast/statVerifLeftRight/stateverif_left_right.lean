-- The theory of `examples/sapic/fast/statVerifLeftRight/stateverif_left_right.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `stateverif_left_right.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory StatVerifSecurityDevice

begin

// Function signature and definition of the equational theory E

functions: adec/2, aenc/2, fst/1, pair/2, pk/1, snd/1
equations:
    adec(aenc(x.1, pk(x.2)), x.2) = x.1,
    fst(<x.1, x.2>) = x.1,
    snd(<x.1, x.2>) = x.2

heuristic: p

lemma source [sources]:
  all-traces
  "∀ m #i.
    (Access( m ) @ #i) ⇒
    (((∃ #j. (!KU( m ) @ #j) ∧ (#j < #i)) ∨
      (∃ x #j. Exclusive( x, m ) @ #j)) ∨
     (∃ y #j. Exclusive( m, y ) @ #j))"
/*
guarded formula characterizing all counter-examples:
"∃ m #i.
  (Access( m ) @ #i)
 ∧
  (∀ #j. (!KU( m ) @ #j) ⇒ ¬(#j < #i)) ∧
  (∀ x #j. (Exclusive( x, m ) @ #j) ⇒ ⊥) ∧
  (∀ y #j. (Exclusive( m, y ) @ #j) ⇒ ⊥)"
*/
by sorry

lemma reachability_left:
  exists-trace "∃ x y #i #j. (Exclusive( x, y ) @ #i) ∧ (K( x ) @ #j)"
/*
guarded formula characterizing all satisfying traces:
"∃ x y #i #j. (Exclusive( x, y ) @ #i) ∧ (K( x ) @ #j)"
*/
by sorry

lemma reachability_right:
  exists-trace "∃ x y #i #k. (Exclusive( x, y ) @ #i) ∧ (K( y ) @ #k)"
/*
guarded formula characterizing all satisfying traces:
"∃ x y #i #k. (Exclusive( x, y ) @ #i) ∧ (K( y ) @ #k)"
*/
by sorry

lemma secrecy:
  all-traces
  "¬(∃ x y #i #k1 #k2.
      ((Exclusive( x, y ) @ #i) ∧ (K( x ) @ #k1)) ∧ (K( y ) @ #k2))"
/*
guarded formula characterizing all counter-examples:
"∃ x y #i #k1 #k2.
  (Exclusive( x, y ) @ #i) ∧ (K( x ) @ #k1) ∧ (K( y ) @ #k2)"
*/
by sorry

// process: !
rule (modulo E) Init[color=#ffffff, issapicrule,
                     role='Process']:
   [ ] --[ Init( ) ]-> [ State_( ) ]

// process: !
rule (modulo E) p_0_[color=#ffffff, issapicrule,
                     role='Process']:
   [ State_( ) ] --> [ !Semistate_1( ) ]

// process: !
rule (modulo E) p_1_[color=#ffffff, issapicrule,
                     role='Process']:
   [ !Semistate_1( ) ] --> [ State_1( ) ]

// process: new sk.1;
rule (modulo E) newsk_0_1[color=#ffffff,
                          issapicrule, role='Process']:
   [ State_1( ), Fr( sk.1 ) ] --> [ State_11( sk.1 ) ]

// process: new s.1;
rule (modulo E) news_0_11[color=#ffffff, issapicrule,
                          role='Process']:
   [ State_11( sk.1 ), Fr( s.1 ) ] --> [ State_111( s.1, sk.1 ) ]

// process: insert <'F_status', s.1>,'init';
rule (modulo E) insertFstatussinit_0_111[color=#ffffff, issapicrule,
                                         role='Process']:
   [ State_111( s.1, sk.1 ) ]
  --[ Insert( <'F_status', s.1>, 'init' ) ]->
   [ State_1111( s.1, sk.1 ) ]

// process: |
rule (modulo E) p_0_1111[color=#ffffff, issapicrule,
                         role='Process']:
   [ State_1111( s.1, sk.1 ) ]
  -->
   [ State_11111( s.1, sk.1 ), State_11112( s.1, sk.1 ) ]

// process: Device();
rule (modulo E) Device_0_11111[color=#ffffff,
                               issapicrule, role='Process']:
   [ State_11111( s.1, sk.1 ) ] --> [ State_111111( s.1, sk.1 ) ]

// process: |
rule (modulo E) p_0_111111[color=#708040, issapicrule,
                           role='Device']:
   [ State_111111( s.1, sk.1 ) ]
  -->
   [ State_1111111( s.1, sk.1 ), State_1111112( s.1, sk.1 ) ]

// process: out(pk(sk.1));
rule (modulo E) outpksk_0_1111111[color=#708040, issapicrule, role='Device']:
   [ State_1111111( s.1, sk.1 ) ]
  -->
   [ State_11111111( s.1, sk.1 ), Out( pk(sk.1) ) ]

// process: 0
rule (modulo E) p_0_11111111[color=#708040, issapicrule,
                             role='Device']:
   [ State_11111111( s.1, sk.1 ) ] --> [ ]

// process: !
rule (modulo E) p_0_1111112[color=#708040, issapicrule,
                            role='Device']:
   [ State_1111112( s.1, sk.1 ) ] --> [ !Semistate_11111121( s.1, sk.1 ) ]

// process: !
rule (modulo E) p_1_1111112[color=#708040, issapicrule,
                            role='Device']:
   [ !Semistate_11111121( s.1, sk.1 ) ] --> [ State_11111121( s.1, sk.1 ) ]

// process: |
rule (modulo E) p_0_11111121[color=#708040, issapicrule,
                             role='Device']:
   [ State_11111121( s.1, sk.1 ) ]
  -->
   [ State_111111211( s.1, sk.1 ), State_111111212( s.1, sk.1 ) ]

// process: lock s.1;
rule (modulo E) locks_0_111111211[color=#708040,
                                  issapicrule, role='Device']:
   [ State_111111211( s.1, sk.1 ), Fr( lock ) ]
  --[ Lock_0( '0', lock, s.1 ), Lock( '0', lock, s.1 ) ]->
   [ State_1111112111( lock, s.1, sk.1 ) ]

// process: in(req.1);
rule (modulo E) inreq_0_1111112111[color=#708040,
                                   issapicrule, role='Device']:
   [ State_1111112111( lock, s.1, sk.1 ), In( req.1 ) ]
  -->
   [ State_11111121111( lock, req.1, s.1, sk.1 ) ]

// process: lookup <'F_status', s.1> as status.1
rule (modulo E) lookupFstatussasstatus_0_11111121111[color=#708040,
                                                     no_derivcheck, issapicrule, role='Device']:
   [ State_11111121111( lock, req.1, s.1, sk.1 ) ]
  --[ IsIn( <'F_status', s.1>, status.1 ) ]->
   [ State_111111211111( lock, req.1, s.1, sk.1, status.1 ) ]

// process: lookup <'F_status', s.1> as status.1
rule (modulo E) lookupFstatussasstatus_1_11111121111[color=#708040,
                                                     no_derivcheck, issapicrule, role='Device']:
   [ State_11111121111( lock, req.1, s.1, sk.1 ) ]
  --[ IsNotSet( <'F_status', s.1> ) ]->
   [ State_111111211112( lock, req.1, s.1, sk.1 ) ]

// process: if status.1='init'
rule (modulo E) ifstatusinit_0_111111211111[color=#708040, issapicrule, role='Device']:
   [ State_111111211111( lock, req.1, s.1, sk.1, status.1 ) ]
  --[ Pred_Eq( status.1, 'init' ) ]->
   [ State_1111112111111( lock, req.1, s.1, sk.1, status.1 ) ]

// process: if status.1='init'
rule (modulo E) ifstatusinit_1_111111211111[color=#708040, issapicrule, role='Device']:
   [ State_111111211111( lock, req.1, s.1, sk.1, status.1 ) ]
  --[ Pred_Not_Eq( status.1, 'init' ) ]->
   [ State_1111112111112( lock, req.1, s.1, sk.1, status.1 ) ]

// process: if req.1='left'
rule (modulo E) ifreqleft_0_1111112111111[color=#708040, issapicrule, role='Device']:
   [ State_1111112111111( lock, req.1, s.1, sk.1, status.1 ) ]
  --[ Pred_Eq( req.1, 'left' ) ]->
   [ State_11111121111111( lock, req.1, s.1, sk.1, status.1 ) ]

// process: if req.1='left'
rule (modulo E) ifreqleft_1_1111112111111[color=#708040, issapicrule, role='Device']:
   [ State_1111112111111( lock, req.1, s.1, sk.1, status.1 ) ]
  --[ Pred_Not_Eq( req.1, 'left' ) ]->
   [ State_11111121111112( lock, req.1, s.1, sk.1, status.1 ) ]

// process: event InitDevice( s.1 );
rule (modulo E) eventInitDevices_0_11111121111111[color=#708040, issapicrule,
                                                  role='Device']:
   [ State_11111121111111( lock, req.1, s.1, sk.1, status.1 ) ]
  --[ InitDevice( s.1 ) ]->
   [ State_111111211111111( lock, req.1, s.1, sk.1, status.1 ) ]

// process: insert <'F_status', s.1>,req.1;
rule (modulo E) insertFstatussreq_0_111111211111111[color=#708040, issapicrule,
                                                    role='Device']:
   [ State_111111211111111( lock, req.1, s.1, sk.1, status.1 ) ]
  --[ Insert( <'F_status', s.1>, req.1 ) ]->
   [ State_1111112111111111( lock, req.1, s.1, sk.1, status.1 ) ]

// process: unlock s.1;
rule (modulo E) unlocks_0_1111112111111111[color=#708040, issapicrule, role='Device']:
   [ State_1111112111111111( lock, req.1, s.1, sk.1, status.1 ) ]
  --[ Unlock_0( '0', lock, s.1 ), Unlock( '0', lock, s.1 ) ]->
   [ State_11111121111111111( lock, req.1, s.1, sk.1, status.1 ) ]

// process: 0
rule (modulo E) p_0_11111121111111111[color=#708040,
                                      issapicrule, role='Device']:
   [ State_11111121111111111( lock, req.1, s.1, sk.1, status.1 ) ] --> [ ]

// process: if req.1='right'
rule (modulo E) ifreqright_0_11111121111112[color=#708040, issapicrule, role='Device']:
   [ State_11111121111112( lock, req.1, s.1, sk.1, status.1 ) ]
  --[ Pred_Eq( req.1, 'right' ) ]->
   [ State_111111211111121( lock, req.1, s.1, sk.1, status.1 ) ]

// process: if req.1='right'
rule (modulo E) ifreqright_1_11111121111112[color=#708040, issapicrule, role='Device']:
   [ State_11111121111112( lock, req.1, s.1, sk.1, status.1 ) ]
  --[ Pred_Not_Eq( req.1, 'right' ) ]->
   [ State_111111211111122( lock, req.1, s.1, sk.1, status.1 ) ]

// process: event InitDevice( s.1 );
rule (modulo E) eventInitDevices_0_111111211111121[color=#708040, issapicrule,
                                                   role='Device']:
   [ State_111111211111121( lock, req.1, s.1, sk.1, status.1 ) ]
  --[ InitDevice( s.1 ) ]->
   [ State_1111112111111211( lock, req.1, s.1, sk.1, status.1 ) ]

// process: insert <'F_status', s.1>,req.1;
rule (modulo E) insertFstatussreq_0_1111112111111211[color=#708040, issapicrule,
                                                     role='Device']:
   [ State_1111112111111211( lock, req.1, s.1, sk.1, status.1 ) ]
  --[ Insert( <'F_status', s.1>, req.1 ) ]->
   [ State_11111121111112111( lock, req.1, s.1, sk.1, status.1 ) ]

// process: unlock s.1;
rule (modulo E) unlocks_0_11111121111112111[color=#708040, issapicrule, role='Device']:
   [ State_11111121111112111( lock, req.1, s.1, sk.1, status.1 ) ]
  --[ Unlock_0( '0', lock, s.1 ), Unlock( '0', lock, s.1 ) ]->
   [ State_111111211111121111( lock, req.1, s.1, sk.1, status.1 ) ]

// process: 0
rule (modulo E) p_0_111111211111121111[color=#708040,
                                       issapicrule, role='Device']:
   [ State_111111211111121111( lock, req.1, s.1, sk.1, status.1 ) ] --> [ ]

// process: 0
rule (modulo E) p_0_111111211111122[color=#708040,
                                    issapicrule, role='Device']:
   [ State_111111211111122( lock, req.1, s.1, sk.1, status.1 ) ] --> [ ]

// process: 0
rule (modulo E) p_0_1111112111112[color=#708040,
                                  issapicrule, role='Device']:
   [ State_1111112111112( lock, req.1, s.1, sk.1, status.1 ) ] --> [ ]

// process: 0
rule (modulo E) p_0_111111211112[color=#708040, issapicrule,
                                 role='Device']:
   [ State_111111211112( lock, req.1, s.1, sk.1 ) ] --> [ ]

// process: !
rule (modulo E) p_0_111111212[color=#708040, issapicrule,
                              role='Device']:
   [ State_111111212( s.1, sk.1 ) ]
  -->
   [ !Semistate_1111112121( s.1, sk.1 ) ]

// process: !
rule (modulo E) p_1_111111212[color=#708040, issapicrule,
                              role='Device']:
   [ !Semistate_1111112121( s.1, sk.1 ) ]
  -->
   [ State_1111112121( s.1, sk.1 ) ]

// process: lock s.1;
rule (modulo E) locks_0_1111112121[color=#708040,
                                   issapicrule, role='Device']:
   [ State_1111112121( s.1, sk.1 ), Fr( lock.1 ) ]
  --[ Lock_1( '1', lock.1, s.1 ), Lock( '1', lock.1, s.1 ) ]->
   [ State_11111121211( lock.1, s.1, sk.1 ) ]

// process: in(aenc(<x.1, y.1>, pk(=sk.1)));
rule (modulo E) inaencxypksk_0_11111121211[color=#708040, issapicrule,
                                           role='Device']:
   [
   State_11111121211( lock.1, s.1, sk.1 ), In( aenc(<x.1, y.1>, pk(sk.1)) )
   ]
  -->
   [ State_111111212111( lock.1, s.1, sk.1, x.1, y.1 ) ]

// process: lookup <'F_status', s.1> as status.2
rule (modulo E) lookupFstatussasstatus_0_111111212111[color=#708040,
                                                      no_derivcheck, issapicrule, role='Device']:
   [ State_111111212111( lock.1, s.1, sk.1, x.1, y.1 ) ]
  --[ IsIn( <'F_status', s.1>, status.2 ) ]->
   [ State_1111112121111( lock.1, s.1, sk.1, x.1, y.1, status.2 ) ]

// process: lookup <'F_status', s.1> as status.2
rule (modulo E) lookupFstatussasstatus_1_111111212111[color=#708040,
                                                      no_derivcheck, issapicrule, role='Device']:
   [ State_111111212111( lock.1, s.1, sk.1, x.1, y.1 ) ]
  --[ IsNotSet( <'F_status', s.1> ) ]->
   [ State_1111112121112( lock.1, s.1, sk.1, x.1, y.1 ) ]

// process: if status.2='left'
rule (modulo E) ifstatusleft_0_1111112121111[color=#708040, issapicrule, role='Device']:
   [ State_1111112121111( lock.1, s.1, sk.1, x.1, y.1, status.2 ) ]
  --[ Pred_Eq( status.2, 'left' ) ]->
   [ State_11111121211111( lock.1, s.1, sk.1, x.1, y.1, status.2 ) ]

// process: if status.2='left'
rule (modulo E) ifstatusleft_1_1111112121111[color=#708040, issapicrule, role='Device']:
   [ State_1111112121111( lock.1, s.1, sk.1, x.1, y.1, status.2 ) ]
  --[ Pred_Not_Eq( status.2, 'left' ) ]->
   [ State_11111121211112( lock.1, s.1, sk.1, x.1, y.1, status.2 ) ]

// process: event Access( x.1 );
rule (modulo E) eventAccessx_0_11111121211111[color=#708040, issapicrule, role='Device']:
   [ State_11111121211111( lock.1, s.1, sk.1, x.1, y.1, status.2 ) ]
  --[ Access( x.1 ) ]->
   [ State_111111212111111( lock.1, s.1, sk.1, x.1, y.1, status.2 ) ]

// process: out(x.1);
rule (modulo E) outx_0_111111212111111[color=#708040, issapicrule, role='Device']:
   [ State_111111212111111( lock.1, s.1, sk.1, x.1, y.1, status.2 ) ]
  -->
   [
   State_1111112121111111( lock.1, s.1, sk.1, x.1, y.1, status.2 ),
   Out( x.1 )
   ]

// process: unlock s.1;
rule (modulo E) unlocks_0_1111112121111111[color=#708040, issapicrule, role='Device']:
   [ State_1111112121111111( lock.1, s.1, sk.1, x.1, y.1, status.2 ) ]
  --[ Unlock_1( '1', lock.1, s.1 ), Unlock( '1', lock.1, s.1 ) ]->
   [ State_11111121211111111( lock.1, s.1, sk.1, x.1, y.1, status.2 ) ]

// process: 0
rule (modulo E) p_0_11111121211111111[color=#708040,
                                      issapicrule, role='Device']:
   [ State_11111121211111111( lock.1, s.1, sk.1, x.1, y.1, status.2 ) ]
  -->
   [ ]

// process: if status.2='right'
rule (modulo E) ifstatusright_0_11111121211112[color=#708040, issapicrule, role='Device']:
   [ State_11111121211112( lock.1, s.1, sk.1, x.1, y.1, status.2 ) ]
  --[ Pred_Eq( status.2, 'right' ) ]->
   [ State_111111212111121( lock.1, s.1, sk.1, x.1, y.1, status.2 ) ]

// process: if status.2='right'
rule (modulo E) ifstatusright_1_11111121211112[color=#708040, issapicrule, role='Device']:
   [ State_11111121211112( lock.1, s.1, sk.1, x.1, y.1, status.2 ) ]
  --[ Pred_Not_Eq( status.2, 'right' ) ]->
   [ State_111111212111122( lock.1, s.1, sk.1, x.1, y.1, status.2 ) ]

// process: event Access( y.1 );
rule (modulo E) eventAccessy_0_111111212111121[color=#708040, issapicrule, role='Device']:
   [ State_111111212111121( lock.1, s.1, sk.1, x.1, y.1, status.2 ) ]
  --[ Access( y.1 ) ]->
   [ State_1111112121111211( lock.1, s.1, sk.1, x.1, y.1, status.2 ) ]

// process: out(y.1);
rule (modulo E) outy_0_1111112121111211[color=#708040, issapicrule, role='Device']:
   [ State_1111112121111211( lock.1, s.1, sk.1, x.1, y.1, status.2 ) ]
  -->
   [
   State_11111121211112111( lock.1, s.1, sk.1, x.1, y.1, status.2 ),
   Out( y.1 )
   ]

// process: unlock s.1;
rule (modulo E) unlocks_0_11111121211112111[color=#708040, issapicrule, role='Device']:
   [ State_11111121211112111( lock.1, s.1, sk.1, x.1, y.1, status.2 ) ]
  --[ Unlock_1( '1', lock.1, s.1 ), Unlock( '1', lock.1, s.1 ) ]->
   [ State_111111212111121111( lock.1, s.1, sk.1, x.1, y.1, status.2 ) ]

// process: 0
rule (modulo E) p_0_111111212111121111[color=#708040,
                                       issapicrule, role='Device']:
   [ State_111111212111121111( lock.1, s.1, sk.1, x.1, y.1, status.2 ) ]
  -->
   [ ]

// process: unlock s.1;
rule (modulo E) unlocks_0_111111212111122[color=#708040, issapicrule, role='Device']:
   [ State_111111212111122( lock.1, s.1, sk.1, x.1, y.1, status.2 ) ]
  --[ Unlock_1( '1', lock.1, s.1 ), Unlock( '1', lock.1, s.1 ) ]->
   [ State_1111112121111221( lock.1, s.1, sk.1, x.1, y.1, status.2 ) ]

// process: 0
rule (modulo E) p_0_1111112121111221[color=#708040,
                                     issapicrule, role='Device']:
   [ State_1111112121111221( lock.1, s.1, sk.1, x.1, y.1, status.2 ) ]
  -->
   [ ]

// process: 0
rule (modulo E) p_0_1111112121112[color=#708040,
                                  issapicrule, role='Device']:
   [ State_1111112121112( lock.1, s.1, sk.1, x.1, y.1 ) ] --> [ ]

// process: !
rule (modulo E) p_0_11112[color=#ffffff, issapicrule,
                          role='Process']:
   [ State_11112( s.1, sk.1 ) ] --> [ !Semistate_111121( s.1, sk.1 ) ]

// process: !
rule (modulo E) p_1_11112[color=#ffffff, issapicrule,
                          role='Process']:
   [ !Semistate_111121( s.1, sk.1 ) ] --> [ State_111121( s.1, sk.1 ) ]

// process: User();
rule (modulo E) User_0_111121[color=#ffffff,
                              issapicrule, role='Process']:
   [ State_111121( s.1, sk.1 ) ] --> [ State_1111211( s.1, sk.1 ) ]

// process: new lm.1;
rule (modulo E) newlm_0_1111211[color=#80406c,
                                issapicrule, role='User']:
   [ State_1111211( s.1, sk.1 ), Fr( lm.1 ) ]
  -->
   [ State_11112111( lm.1, s.1, sk.1 ) ]

// process: new rm.1;
rule (modulo E) newrm_0_11112111[color=#80406c,
                                 issapicrule, role='User']:
   [ State_11112111( lm.1, s.1, sk.1 ), Fr( rm.1 ) ]
  -->
   [ State_111121111( lm.1, rm.1, s.1, sk.1 ) ]

// process: event Exclusive( lm.1, rm.1 );
rule (modulo E) eventExclusivelmrm_0_111121111[color=#80406c, issapicrule,
                                               role='User']:
   [ State_111121111( lm.1, rm.1, s.1, sk.1 ) ]
  --[ Exclusive( lm.1, rm.1 ) ]->
   [ State_1111211111( lm.1, rm.1, s.1, sk.1 ) ]

// process: out(aenc(<lm.1, rm.1>, pk(sk.1)));
rule (modulo E) outaenclmrmpksk_0_1111211111[color=#80406c, issapicrule,
                                             role='User']:
   [ State_1111211111( lm.1, rm.1, s.1, sk.1 ) ]
  -->
   [
   State_11112111111( lm.1, rm.1, s.1, sk.1 ),
   Out( aenc(<lm.1, rm.1>, pk(sk.1)) )
   ]

// process: 0
rule (modulo E) p_0_11112111111[color=#80406c, issapicrule,
                                role='User']:
   [ State_11112111111( lm.1, rm.1, s.1, sk.1 ) ] --> [ ]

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

restriction predicate_eq:
  "∀ #i a b. (Pred_Eq( a, b ) @ #i) ⇒ (a = b)"
  // safety formula

restriction predicate_not_eq:
  "∀ #i a b. (Pred_Not_Eq( a, b ) @ #i) ⇒ (¬(a = b))"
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

#tamarin_dylean StatVerifSecurityDevice.deep as StatVerifSecurityDevice.Replay
