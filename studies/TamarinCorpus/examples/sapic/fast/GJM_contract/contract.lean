-- The theory of `examples/sapic/fast/GJM-contract/contract.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `contract.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory Contract

begin

// Function signature and definition of the equational theory E

functions: check_getmsg/2, checkpcs/5, convertpcs/2, fakepcs/4, fst/1,
           pair/2, pcs/3, pk/1, sign/2, snd/1, true/0, verify/3
equations:
    check_getmsg(sign(xm, xsk), pk(xsk)) = xm,
    checkpcs(xc, xpk, pk(ysk), zpk, fakepcs(xpk, ysk, zpk, xc)) = true,
    checkpcs(xc, pk(xsk), ypk, zpk, pcs(sign(xc, xsk), ypk, zpk)) = true,
    convertpcs(zsk, pcs(sign(xc, xsk), ypk, pk(zsk))) = sign(xc, xsk),
    fst(<x.1, x.2>) = x.1,
    snd(<x.1, x.2>) = x.2,
    verify(sign(x.1, x.2), x.1, pk(x.2)) = true

heuristic: p

section{* GM Protocol for Contract signing *}

lemma aborted_and_resolved_exclusive:
  all-traces
  "¬(∃ ct #i #j. (AbortCert( ct ) @ #i) ∧ (ResolveCert( ct ) @ #j))"
/*
guarded formula characterizing all counter-examples:
"∃ ct #i #j. (AbortCert( ct ) @ #i) ∧ (ResolveCert( ct ) @ #j)"
*/
by sorry

lemma aborted_contract_reachable:
  exists-trace
  "(((∃ ct #i. AbortCert( ct ) @ #i) ∧
     (∀ ct1 ct2 #i1 #i2.
       ((Abort1( ct1 ) @ #i1) ∧ (Abort1( ct2 ) @ #i2)) ⇒ (#i1 = #i2))) ∧
    (∀ ct #i. (Resolve1( ct ) @ #i) ⇒ (⊥))) ∧
   (∀ ct #i. (Resolve2( ct ) @ #i) ⇒ (⊥))"
/*
guarded formula characterizing all satisfying traces:
"(∃ ct #i. (AbortCert( ct ) @ #i)) ∧
 (∀ ct1 ct2 #i1 #i2.
   (Abort1( ct1 ) @ #i1) ∧ (Abort1( ct2 ) @ #i2) ⇒ #i1 = #i2) ∧
 (∀ ct #i. (Resolve1( ct ) @ #i) ⇒ ⊥) ∧
 (∀ ct #i. (Resolve2( ct ) @ #i) ⇒ ⊥)"
*/
by sorry

lemma resolved1_contract_reachable:
  exists-trace
  "(((∃ ct #i. ResolveCert( ct ) @ #i) ∧
     (∀ ct #i. (Abort1( ct ) @ #i) ⇒ (⊥))) ∧
    (∀ ct1 ct2 #i1 #i2.
      ((Resolve1( ct1 ) @ #i1) ∧ (Resolve1( ct2 ) @ #i2)) ⇒ (#i1 = #i2))) ∧
   (∀ ct #i. (Resolve2( ct ) @ #i) ⇒ (⊥))"
/*
guarded formula characterizing all satisfying traces:
"(∃ ct #i. (ResolveCert( ct ) @ #i)) ∧
 (∀ ct #i. (Abort1( ct ) @ #i) ⇒ ⊥) ∧
 (∀ ct1 ct2 #i1 #i2.
   (Resolve1( ct1 ) @ #i1) ∧ (Resolve1( ct2 ) @ #i2) ⇒ #i1 = #i2) ∧
 (∀ ct #i. (Resolve2( ct ) @ #i) ⇒ ⊥)"
*/
by sorry

lemma resolved2_contract_reachable:
  exists-trace
  "(((∃ ct #i. ResolveCert( ct ) @ #i) ∧
     (∀ ct #i. (Abort1( ct ) @ #i) ⇒ (⊥))) ∧
    (∀ ct #i. (Resolve1( ct ) @ #i) ⇒ (⊥))) ∧
   (∀ ct1 ct2 #i1 #i2.
     ((Resolve2( ct1 ) @ #i1) ∧ (Resolve2( ct2 ) @ #i2)) ⇒ (#i1 = #i2))"
/*
guarded formula characterizing all satisfying traces:
"(∃ ct #i. (ResolveCert( ct ) @ #i)) ∧
 (∀ ct #i. (Abort1( ct ) @ #i) ⇒ ⊥) ∧
 (∀ ct #i. (Resolve1( ct ) @ #i) ⇒ ⊥) ∧
 (∀ ct1 ct2 #i1 #i2.
   (Resolve2( ct1 ) @ #i1) ∧ (Resolve2( ct2 ) @ #i2) ⇒ #i1 = #i2)"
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

// process: new skT.1;
rule (modulo E) newskT_0_1[color=#ffffff,
                           issapicrule, role='Process']:
   [ State_1( ), Fr( skT.1 ) ] --> [ State_11( skT.1 ) ]

// process: out(pk(skT.1));
rule (modulo E) outpkskT_0_11[color=#ffffff,
                              issapicrule, role='Process']:
   [ State_11( skT.1 ) ] --> [ State_111( skT.1 ), Out( pk(skT.1) ) ]

// process: !
rule (modulo E) p_0_111[color=#ffffff, issapicrule,
                        role='Process']:
   [ State_111( skT.1 ) ] --> [ !Semistate_1111( skT.1 ) ]

// process: !
rule (modulo E) p_1_111[color=#ffffff, issapicrule,
                        role='Process']:
   [ !Semistate_1111( skT.1 ) ] --> [ State_1111( skT.1 ) ]

// process: |
rule (modulo E) p_0_1111[color=#ffffff, issapicrule,
                         role='Process']:
   [ State_1111( skT.1 ) ]
  -->
   [ State_11111( skT.1 ), State_11112( skT.1 ) ]

// process: Abort1();
rule (modulo E) Abort_0_11111[color=#ffffff,
                              issapicrule, role='Process']:
   [ State_11111( skT.1 ) ] --> [ State_111111( skT.1 ) ]

// process: in(<'abort', ct.1, pk1.1, pk2.1, ysig.1>);
rule (modulo E) inabortctpkpkysig_0_111111[color=#804046, issapicrule,
                                           role='Abort1']:
   [ State_111111( skT.1 ), In( <'abort', ct.1, pk1.1, pk2.1, ysig.1> ) ]
  -->
   [ State_1111111( ct.1, pk1.1, pk2.1, skT.1, ysig.1 ) ]

// process: if check_getmsg(ysig.1, pk1.1)=<ct.1, pk1.1, pk2.1>
rule (modulo E) ifcheckgetmsgysigpkctpkpk_0_1111111[color=#804046,
                                                    issapicrule, role='Abort1']:
   [ State_1111111( ct.1, pk1.1, pk2.1, skT.1, ysig.1 ) ]
  --[ Pred_Eq( check_getmsg(ysig.1, pk1.1), <ct.1, pk1.1, pk2.1> ) ]->
   [ State_11111111( ct.1, pk1.1, pk2.1, skT.1, ysig.1 ) ]

// process: if check_getmsg(ysig.1, pk1.1)=<ct.1, pk1.1, pk2.1>
rule (modulo E) ifcheckgetmsgysigpkctpkpk_1_1111111[color=#804046,
                                                    issapicrule, role='Abort1']:
   [ State_1111111( ct.1, pk1.1, pk2.1, skT.1, ysig.1 ) ]
  --[ Pred_Not_Eq( check_getmsg(ysig.1, pk1.1), <ct.1, pk1.1, pk2.1> ) ]->
   [ State_11111112( ct.1, pk1.1, pk2.1, skT.1, ysig.1 ) ]

// process: lock ct.1;
rule (modulo E) lockct_0_11111111[color=#804046,
                                  issapicrule, role='Abort1']:
   [ State_11111111( ct.1, pk1.1, pk2.1, skT.1, ysig.1 ), Fr( lock ) ]
  --[ Lock_0( '0', lock, ct.1 ), Lock( '0', lock, ct.1 ) ]->
   [ State_111111111( lock, ct.1, pk1.1, pk2.1, skT.1, ysig.1 ) ]

// process: lookup ct.1 as state.1
rule (modulo E) lookupctasstate_0_111111111[color=#804046, no_derivcheck, issapicrule,
                                            role='Abort1']:
   [ State_111111111( lock, ct.1, pk1.1, pk2.1, skT.1, ysig.1 ) ]
  --[ IsIn( ct.1, state.1 ) ]->
   [ State_1111111111( lock, ct.1, pk1.1, pk2.1, skT.1, state.1, ysig.1 ) ]

// process: lookup ct.1 as state.1
rule (modulo E) lookupctasstate_1_111111111[color=#804046, no_derivcheck, issapicrule,
                                            role='Abort1']:
   [ State_111111111( lock, ct.1, pk1.1, pk2.1, skT.1, ysig.1 ) ]
  --[ IsNotSet( ct.1 ) ]->
   [ State_1111111112( lock, ct.1, pk1.1, pk2.1, skT.1, ysig.1 ) ]

// process: unlock ct.1;
rule (modulo E) unlockct_0_1111111111[color=#804046, issapicrule, role='Abort1']:
   [ State_1111111111( lock, ct.1, pk1.1, pk2.1, skT.1, state.1, ysig.1 ) ]
  --[ Unlock_0( '0', lock, ct.1 ), Unlock( '0', lock, ct.1 ) ]->
   [ State_11111111111( lock, ct.1, pk1.1, pk2.1, skT.1, state.1, ysig.1 ) ]

// process: 0
rule (modulo E) p_0_11111111111[color=#804046, issapicrule,
                                role='Abort1']:
   [ State_11111111111( lock, ct.1, pk1.1, pk2.1, skT.1, state.1, ysig.1 ) ]
  -->
   [ ]

// process: insert ct.1,'aborted';
rule (modulo E) insertctaborted_0_1111111112[color=#804046, issapicrule, role='Abort1']:
   [ State_1111111112( lock, ct.1, pk1.1, pk2.1, skT.1, ysig.1 ) ]
  --[ Insert( ct.1, 'aborted' ) ]->
   [ State_11111111121( lock, ct.1, pk1.1, pk2.1, skT.1, ysig.1 ) ]

// process: event Abort1( ct.1 );
rule (modulo E) eventAbortct_0_11111111121[color=#804046, issapicrule, role='Abort1']:
   [ State_11111111121( lock, ct.1, pk1.1, pk2.1, skT.1, ysig.1 ) ]
  --[ Abort1( ct.1 ) ]->
   [ State_111111111211( lock, ct.1, pk1.1, pk2.1, skT.1, ysig.1 ) ]

// process: unlock ct.1;
rule (modulo E) unlockct_0_111111111211[color=#804046, issapicrule, role='Abort1']:
   [ State_111111111211( lock, ct.1, pk1.1, pk2.1, skT.1, ysig.1 ) ]
  --[ Unlock_0( '0', lock, ct.1 ), Unlock( '0', lock, ct.1 ) ]->
   [ State_1111111112111( lock, ct.1, pk1.1, pk2.1, skT.1, ysig.1 ) ]

// process: out(sign(<<ct.1, pk1.1, pk2.1>, ysig.1>, skT.1));
rule (modulo E) outsignctpkpkysigskT_0_1111111112111[color=#804046,
                                                     issapicrule, role='Abort1']:
   [ State_1111111112111( lock, ct.1, pk1.1, pk2.1, skT.1, ysig.1 ) ]
  -->
   [
   State_11111111121111( lock, ct.1, pk1.1, pk2.1, skT.1, ysig.1 ),
   Out( sign(<<ct.1, pk1.1, pk2.1>, ysig.1>, skT.1) )
   ]

// process: 0
rule (modulo E) p_0_11111111121111[color=#804046,
                                   issapicrule, role='Abort1']:
   [ State_11111111121111( lock, ct.1, pk1.1, pk2.1, skT.1, ysig.1 ) ]
  -->
   [ ]

// process: 0
rule (modulo E) p_0_11111112[color=#804046, issapicrule,
                             role='Abort1']:
   [ State_11111112( ct.1, pk1.1, pk2.1, skT.1, ysig.1 ) ] --> [ ]

// process: !
rule (modulo E) p_0_11112[color=#ffffff, issapicrule,
                          role='Process']:
   [ State_11112( skT.1 ) ] --> [ !Semistate_111121( skT.1 ) ]

// process: !
rule (modulo E) p_1_11112[color=#ffffff, issapicrule,
                          role='Process']:
   [ !Semistate_111121( skT.1 ) ] --> [ State_111121( skT.1 ) ]

// process: |
rule (modulo E) p_0_111121[color=#ffffff, issapicrule,
                           role='Process']:
   [ State_111121( skT.1 ) ]
  -->
   [ State_1111211( skT.1 ), State_1111212( skT.1 ) ]

// process: Resolve2();
rule (modulo E) Resolve_0_1111211[color=#ffffff,
                                  issapicrule, role='Process']:
   [ State_1111211( skT.1 ) ] --> [ State_11112111( skT.1 ) ]

// process: in(<'resolve2', ct.2, pk1.2, pk2.2, ypcs1.1, ysig2.1>);
rule (modulo E) inresolvectpkpkypcsysig_0_11112111[color=#5c8040,
                                                   issapicrule, role='Resolve2']:
   [
   State_11112111( skT.1 ),
   In( <'resolve2', ct.2, pk1.2, pk2.2, ypcs1.1, ysig2.1> )
   ]
  -->
   [ State_111121111( skT.1, ypcs1.1, ysig2.1, ct.2, pk1.2, pk2.2 ) ]

// process: if check_getmsg(ysig2.1, pk2.2)=ct.2
rule (modulo E) ifcheckgetmsgysigpkct_0_111121111[color=#5c8040, issapicrule,
                                                  role='Resolve2']:
   [ State_111121111( skT.1, ypcs1.1, ysig2.1, ct.2, pk1.2, pk2.2 ) ]
  --[ Pred_Eq( check_getmsg(ysig2.1, pk2.2), ct.2 ) ]->
   [ State_1111211111( skT.1, ypcs1.1, ysig2.1, ct.2, pk1.2, pk2.2 ) ]

// process: if check_getmsg(ysig2.1, pk2.2)=ct.2
rule (modulo E) ifcheckgetmsgysigpkct_1_111121111[color=#5c8040, issapicrule,
                                                  role='Resolve2']:
   [ State_111121111( skT.1, ypcs1.1, ysig2.1, ct.2, pk1.2, pk2.2 ) ]
  --[ Pred_Not_Eq( check_getmsg(ysig2.1, pk2.2), ct.2 ) ]->
   [ State_1111211112( skT.1, ypcs1.1, ysig2.1, ct.2, pk1.2, pk2.2 ) ]

// process: if check_getmsg(convertpcs(skT.1, ypcs1.1), pk1.2)=ct.2
rule (modulo E) ifcheckgetmsgconvertpcsskTypcspkct_0_1111211111[color=#5c8040,
                                                                issapicrule, role='Resolve2']:
   [ State_1111211111( skT.1, ypcs1.1, ysig2.1, ct.2, pk1.2, pk2.2 ) ]
  --[ Pred_Eq( check_getmsg(convertpcs(skT.1, ypcs1.1), pk1.2), ct.2 ) ]->
   [ State_11112111111( skT.1, ypcs1.1, ysig2.1, ct.2, pk1.2, pk2.2 ) ]

// process: if check_getmsg(convertpcs(skT.1, ypcs1.1), pk1.2)=ct.2
rule (modulo E) ifcheckgetmsgconvertpcsskTypcspkct_1_1111211111[color=#5c8040,
                                                                issapicrule, role='Resolve2']:
   [ State_1111211111( skT.1, ypcs1.1, ysig2.1, ct.2, pk1.2, pk2.2 ) ]
  --[ Pred_Not_Eq( check_getmsg(convertpcs(skT.1, ypcs1.1), pk1.2), ct.2 )
  ]->
   [ State_11112111112( skT.1, ypcs1.1, ysig2.1, ct.2, pk1.2, pk2.2 ) ]

// process: if checkpcs(ct.2, pk1.2, pk2.2, pk(skT.1), ypcs1.1)=true
rule (modulo E) ifcheckpcsctpkpkpkskTypcstrue_0_11112111111[color=#5c8040,
                                                            issapicrule, role='Resolve2']:
   [ State_11112111111( skT.1, ypcs1.1, ysig2.1, ct.2, pk1.2, pk2.2 ) ]
  --[ Pred_Eq( checkpcs(ct.2, pk1.2, pk2.2, pk(skT.1), ypcs1.1), true ) ]->
   [ State_111121111111( skT.1, ypcs1.1, ysig2.1, ct.2, pk1.2, pk2.2 ) ]

// process: if checkpcs(ct.2, pk1.2, pk2.2, pk(skT.1), ypcs1.1)=true
rule (modulo E) ifcheckpcsctpkpkpkskTypcstrue_1_11112111111[color=#5c8040,
                                                            issapicrule, role='Resolve2']:
   [ State_11112111111( skT.1, ypcs1.1, ysig2.1, ct.2, pk1.2, pk2.2 ) ]
  --[ Pred_Not_Eq( checkpcs(ct.2, pk1.2, pk2.2, pk(skT.1), ypcs1.1), true )
  ]->
   [ State_111121111112( skT.1, ypcs1.1, ysig2.1, ct.2, pk1.2, pk2.2 ) ]

// process: lock ct.2;
rule (modulo E) lockct_0_111121111111[color=#5c8040, issapicrule, role='Resolve2']:
   [
   State_111121111111( skT.1, ypcs1.1, ysig2.1, ct.2, pk1.2, pk2.2 ),
   Fr( lock.1 )
   ]
  --[ Lock_1( '1', lock.1, ct.2 ), Lock( '1', lock.1, ct.2 ) ]->
   [
   State_1111211111111( lock.1, skT.1, ypcs1.1, ysig2.1, ct.2, pk1.2, pk2.2
   )
   ]

// process: lookup ct.2 as status.1
rule (modulo E) lookupctasstatus_0_1111211111111[color=#5c8040, no_derivcheck,
                                                 issapicrule, role='Resolve2']:
   [
   State_1111211111111( lock.1, skT.1, ypcs1.1, ysig2.1, ct.2, pk1.2, pk2.2
   )
   ]
  --[ IsIn( ct.2, status.1 ) ]->
   [
   State_11112111111111( lock.1, skT.1, status.1, ypcs1.1, ysig2.1, ct.2,
                         pk1.2, pk2.2
   )
   ]

// process: lookup ct.2 as status.1
rule (modulo E) lookupctasstatus_1_1111211111111[color=#5c8040, no_derivcheck,
                                                 issapicrule, role='Resolve2']:
   [
   State_1111211111111( lock.1, skT.1, ypcs1.1, ysig2.1, ct.2, pk1.2, pk2.2
   )
   ]
  --[ IsNotSet( ct.2 ) ]->
   [
   State_11112111111112( lock.1, skT.1, ypcs1.1, ysig2.1, ct.2, pk1.2, pk2.2
   )
   ]

// process: unlock ct.2;
rule (modulo E) unlockct_0_11112111111111[color=#5c8040, issapicrule, role='Resolve2']:
   [
   State_11112111111111( lock.1, skT.1, status.1, ypcs1.1, ysig2.1, ct.2,
                         pk1.2, pk2.2
   )
   ]
  --[ Unlock_1( '1', lock.1, ct.2 ), Unlock( '1', lock.1, ct.2 ) ]->
   [
   State_111121111111111( lock.1, skT.1, status.1, ypcs1.1, ysig2.1, ct.2,
                          pk1.2, pk2.2
   )
   ]

// process: 0
rule (modulo E) p_0_111121111111111[color=#5c8040,
                                    issapicrule, role='Resolve2']:
   [
   State_111121111111111( lock.1, skT.1, status.1, ypcs1.1, ysig2.1, ct.2,
                          pk1.2, pk2.2
   )
   ]
  -->
   [ ]

// process: insert ct.2,'resolved2';
rule (modulo E) insertctresolved_0_11112111111112[color=#5c8040, issapicrule,
                                                  role='Resolve2']:
   [
   State_11112111111112( lock.1, skT.1, ypcs1.1, ysig2.1, ct.2, pk1.2, pk2.2
   )
   ]
  --[ Insert( ct.2, 'resolved2' ) ]->
   [
   State_111121111111121( lock.1, skT.1, ypcs1.1, ysig2.1, ct.2, pk1.2,
                          pk2.2
   )
   ]

// process: event Resolve2( ct.2 );
rule (modulo E) eventResolvect_0_111121111111121[color=#5c8040, issapicrule,
                                                 role='Resolve2']:
   [
   State_111121111111121( lock.1, skT.1, ypcs1.1, ysig2.1, ct.2, pk1.2,
                          pk2.2
   )
   ]
  --[ Resolve2( ct.2 ) ]->
   [
   State_1111211111111211( lock.1, skT.1, ypcs1.1, ysig2.1, ct.2, pk1.2,
                           pk2.2
   )
   ]

// process: unlock ct.2;
rule (modulo E) unlockct_0_1111211111111211[color=#5c8040, issapicrule, role='Resolve2']:
   [
   State_1111211111111211( lock.1, skT.1, ypcs1.1, ysig2.1, ct.2, pk1.2,
                           pk2.2
   )
   ]
  --[ Unlock_1( '1', lock.1, ct.2 ), Unlock( '1', lock.1, ct.2 ) ]->
   [
   State_11112111111112111( lock.1, skT.1, ypcs1.1, ysig2.1, ct.2, pk1.2,
                            pk2.2
   )
   ]

// process: out(sign(<convertpcs(skT.1, ypcs1.1), ysig2.1>, skT.1));
rule (modulo E) outsignconvertpcsskTypcsysigskT_0_11112111111112111[color=#5c8040,
                                                                    issapicrule, role='Resolve2']:
   [
   State_11112111111112111( lock.1, skT.1, ypcs1.1, ysig2.1, ct.2, pk1.2,
                            pk2.2
   )
   ]
  -->
   [
   State_111121111111121111( lock.1, skT.1, ypcs1.1, ysig2.1, ct.2, pk1.2,
                             pk2.2
   ),
   Out( sign(<convertpcs(skT.1, ypcs1.1), ysig2.1>, skT.1) )
   ]

// process: 0
rule (modulo E) p_0_111121111111121111[color=#5c8040,
                                       issapicrule, role='Resolve2']:
   [
   State_111121111111121111( lock.1, skT.1, ypcs1.1, ysig2.1, ct.2, pk1.2,
                             pk2.2
   )
   ]
  -->
   [ ]

// process: 0
rule (modulo E) p_0_111121111112[color=#5c8040, issapicrule,
                                 role='Resolve2']:
   [ State_111121111112( skT.1, ypcs1.1, ysig2.1, ct.2, pk1.2, pk2.2 ) ]
  -->
   [ ]

// process: 0
rule (modulo E) p_0_11112111112[color=#5c8040, issapicrule,
                                role='Resolve2']:
   [ State_11112111112( skT.1, ypcs1.1, ysig2.1, ct.2, pk1.2, pk2.2 ) ]
  -->
   [ ]

// process: 0
rule (modulo E) p_0_1111211112[color=#5c8040, issapicrule,
                               role='Resolve2']:
   [ State_1111211112( skT.1, ypcs1.1, ysig2.1, ct.2, pk1.2, pk2.2 ) ]
  -->
   [ ]

// process: !
rule (modulo E) p_0_1111212[color=#ffffff, issapicrule,
                            role='Process']:
   [ State_1111212( skT.1 ) ] --> [ !Semistate_11112121( skT.1 ) ]

// process: !
rule (modulo E) p_1_1111212[color=#ffffff, issapicrule,
                            role='Process']:
   [ !Semistate_11112121( skT.1 ) ] --> [ State_11112121( skT.1 ) ]

// process: |
rule (modulo E) p_0_11112121[color=#ffffff, issapicrule,
                             role='Process']:
   [ State_11112121( skT.1 ) ]
  -->
   [ State_111121211( skT.1 ), State_111121212( skT.1 ) ]

// process: Resolve1();
rule (modulo E) Resolve_0_111121211[color=#ffffff,
                                    issapicrule, role='Process']:
   [ State_111121211( skT.1 ) ] --> [ State_1111212111( skT.1 ) ]

// process: in(<'resolve1', ct.3, pk1.3, pk2.3, ysig1.1, ypcs2.1>);
rule (modulo E) inresolvectpkpkysigypcs_0_1111212111[color=#798040,
                                                     issapicrule, role='Resolve1']:
   [
   State_1111212111( skT.1 ),
   In( <'resolve1', ct.3, pk1.3, pk2.3, ysig1.1, ypcs2.1> )
   ]
  -->
   [ State_11112121111( skT.1, ypcs2.1, ysig1.1, ct.3, pk1.3, pk2.3 ) ]

// process: if check_getmsg(ysig1.1, pk1.3)=ct.3
rule (modulo E) ifcheckgetmsgysigpkct_0_11112121111[color=#798040,
                                                    issapicrule, role='Resolve1']:
   [ State_11112121111( skT.1, ypcs2.1, ysig1.1, ct.3, pk1.3, pk2.3 ) ]
  --[ Pred_Eq( check_getmsg(ysig1.1, pk1.3), ct.3 ) ]->
   [ State_111121211111( skT.1, ypcs2.1, ysig1.1, ct.3, pk1.3, pk2.3 ) ]

// process: if check_getmsg(ysig1.1, pk1.3)=ct.3
rule (modulo E) ifcheckgetmsgysigpkct_1_11112121111[color=#798040,
                                                    issapicrule, role='Resolve1']:
   [ State_11112121111( skT.1, ypcs2.1, ysig1.1, ct.3, pk1.3, pk2.3 ) ]
  --[ Pred_Not_Eq( check_getmsg(ysig1.1, pk1.3), ct.3 ) ]->
   [ State_111121211112( skT.1, ypcs2.1, ysig1.1, ct.3, pk1.3, pk2.3 ) ]

// process: if check_getmsg(convertpcs(skT.1, ypcs2.1), pk2.3)=ct.3
rule (modulo E) ifcheckgetmsgconvertpcsskTypcspkct_0_111121211111[color=#798040,
                                                                  issapicrule, role='Resolve1']:
   [ State_111121211111( skT.1, ypcs2.1, ysig1.1, ct.3, pk1.3, pk2.3 ) ]
  --[ Pred_Eq( check_getmsg(convertpcs(skT.1, ypcs2.1), pk2.3), ct.3 ) ]->
   [ State_1111212111111( skT.1, ypcs2.1, ysig1.1, ct.3, pk1.3, pk2.3 ) ]

// process: if check_getmsg(convertpcs(skT.1, ypcs2.1), pk2.3)=ct.3
rule (modulo E) ifcheckgetmsgconvertpcsskTypcspkct_1_111121211111[color=#798040,
                                                                  issapicrule, role='Resolve1']:
   [ State_111121211111( skT.1, ypcs2.1, ysig1.1, ct.3, pk1.3, pk2.3 ) ]
  --[ Pred_Not_Eq( check_getmsg(convertpcs(skT.1, ypcs2.1), pk2.3), ct.3 )
  ]->
   [ State_1111212111112( skT.1, ypcs2.1, ysig1.1, ct.3, pk1.3, pk2.3 ) ]

// process: if checkpcs(ct.3, pk2.3, pk1.3, pk(skT.1), ypcs2.1)=true
rule (modulo E) ifcheckpcsctpkpkpkskTypcstrue_0_1111212111111[color=#798040,
                                                              issapicrule, role='Resolve1']:
   [ State_1111212111111( skT.1, ypcs2.1, ysig1.1, ct.3, pk1.3, pk2.3 ) ]
  --[ Pred_Eq( checkpcs(ct.3, pk2.3, pk1.3, pk(skT.1), ypcs2.1), true ) ]->
   [ State_11112121111111( skT.1, ypcs2.1, ysig1.1, ct.3, pk1.3, pk2.3 ) ]

// process: if checkpcs(ct.3, pk2.3, pk1.3, pk(skT.1), ypcs2.1)=true
rule (modulo E) ifcheckpcsctpkpkpkskTypcstrue_1_1111212111111[color=#798040,
                                                              issapicrule, role='Resolve1']:
   [ State_1111212111111( skT.1, ypcs2.1, ysig1.1, ct.3, pk1.3, pk2.3 ) ]
  --[ Pred_Not_Eq( checkpcs(ct.3, pk2.3, pk1.3, pk(skT.1), ypcs2.1), true )
  ]->
   [ State_11112121111112( skT.1, ypcs2.1, ysig1.1, ct.3, pk1.3, pk2.3 ) ]

// process: lock ct.3;
rule (modulo E) lockct_0_11112121111111[color=#798040, issapicrule, role='Resolve1']:
   [
   State_11112121111111( skT.1, ypcs2.1, ysig1.1, ct.3, pk1.3, pk2.3 ),
   Fr( lock.2 )
   ]
  --[ Lock_2( '2', lock.2, ct.3 ), Lock( '2', lock.2, ct.3 ) ]->
   [
   State_111121211111111( skT.1, ypcs2.1, ysig1.1, lock.2, ct.3, pk1.3,
                          pk2.3
   )
   ]

// process: lookup ct.3 as status.2
rule (modulo E) lookupctasstatus_0_111121211111111[color=#798040, no_derivcheck,
                                                   issapicrule, role='Resolve1']:
   [
   State_111121211111111( skT.1, ypcs2.1, ysig1.1, lock.2, ct.3, pk1.3,
                          pk2.3
   )
   ]
  --[ IsIn( ct.3, status.2 ) ]->
   [
   State_1111212111111111( skT.1, ypcs2.1, ysig1.1, lock.2, status.2, ct.3,
                           pk1.3, pk2.3
   )
   ]

// process: lookup ct.3 as status.2
rule (modulo E) lookupctasstatus_1_111121211111111[color=#798040, no_derivcheck,
                                                   issapicrule, role='Resolve1']:
   [
   State_111121211111111( skT.1, ypcs2.1, ysig1.1, lock.2, ct.3, pk1.3,
                          pk2.3
   )
   ]
  --[ IsNotSet( ct.3 ) ]->
   [
   State_1111212111111112( skT.1, ypcs2.1, ysig1.1, lock.2, ct.3, pk1.3,
                           pk2.3
   )
   ]

// process: unlock ct.3;
rule (modulo E) unlockct_0_1111212111111111[color=#798040, issapicrule, role='Resolve1']:
   [
   State_1111212111111111( skT.1, ypcs2.1, ysig1.1, lock.2, status.2, ct.3,
                           pk1.3, pk2.3
   )
   ]
  --[ Unlock_2( '2', lock.2, ct.3 ), Unlock( '2', lock.2, ct.3 ) ]->
   [
   State_11112121111111111( skT.1, ypcs2.1, ysig1.1, lock.2, status.2, ct.3,
                            pk1.3, pk2.3
   )
   ]

// process: 0
rule (modulo E) p_0_11112121111111111[color=#798040,
                                      issapicrule, role='Resolve1']:
   [
   State_11112121111111111( skT.1, ypcs2.1, ysig1.1, lock.2, status.2, ct.3,
                            pk1.3, pk2.3
   )
   ]
  -->
   [ ]

// process: insert ct.3,'resolved1';
rule (modulo E) insertctresolved_0_1111212111111112[color=#798040, issapicrule,
                                                    role='Resolve1']:
   [
   State_1111212111111112( skT.1, ypcs2.1, ysig1.1, lock.2, ct.3, pk1.3,
                           pk2.3
   )
   ]
  --[ Insert( ct.3, 'resolved1' ) ]->
   [
   State_11112121111111121( skT.1, ypcs2.1, ysig1.1, lock.2, ct.3, pk1.3,
                            pk2.3
   )
   ]

// process: event Resolve1( ct.3 );
rule (modulo E) eventResolvect_0_11112121111111121[color=#798040, issapicrule,
                                                   role='Resolve1']:
   [
   State_11112121111111121( skT.1, ypcs2.1, ysig1.1, lock.2, ct.3, pk1.3,
                            pk2.3
   )
   ]
  --[ Resolve1( ct.3 ) ]->
   [
   State_111121211111111211( skT.1, ypcs2.1, ysig1.1, lock.2, ct.3, pk1.3,
                             pk2.3
   )
   ]

// process: unlock ct.3;
rule (modulo E) unlockct_0_111121211111111211[color=#798040, issapicrule, role='Resolve1']:
   [
   State_111121211111111211( skT.1, ypcs2.1, ysig1.1, lock.2, ct.3, pk1.3,
                             pk2.3
   )
   ]
  --[ Unlock_2( '2', lock.2, ct.3 ), Unlock( '2', lock.2, ct.3 ) ]->
   [
   State_1111212111111112111( skT.1, ypcs2.1, ysig1.1, lock.2, ct.3, pk1.3,
                              pk2.3
   )
   ]

// process: out(sign(<ysig1.1, convertpcs(skT.1, ypcs2.1)>, skT.1));
rule (modulo E) outsignysigconvertpcsskTypcsskT_0_1111212111111112111[color=#798040,
                                                                      issapicrule, role='Resolve1']:
   [
   State_1111212111111112111( skT.1, ypcs2.1, ysig1.1, lock.2, ct.3, pk1.3,
                              pk2.3
   )
   ]
  -->
   [
   State_11112121111111121111( skT.1, ypcs2.1, ysig1.1, lock.2, ct.3, pk1.3,
                               pk2.3
   ),
   Out( sign(<ysig1.1, convertpcs(skT.1, ypcs2.1)>, skT.1) )
   ]

// process: 0
rule (modulo E) p_0_11112121111111121111[color=#798040,
                                         issapicrule, role='Resolve1']:
   [
   State_11112121111111121111( skT.1, ypcs2.1, ysig1.1, lock.2, ct.3, pk1.3,
                               pk2.3
   )
   ]
  -->
   [ ]

// process: 0
rule (modulo E) p_0_11112121111112[color=#798040,
                                   issapicrule, role='Resolve1']:
   [ State_11112121111112( skT.1, ypcs2.1, ysig1.1, ct.3, pk1.3, pk2.3 ) ]
  -->
   [ ]

// process: 0
rule (modulo E) p_0_1111212111112[color=#798040,
                                  issapicrule, role='Resolve1']:
   [ State_1111212111112( skT.1, ypcs2.1, ysig1.1, ct.3, pk1.3, pk2.3 ) ]
  -->
   [ ]

// process: 0
rule (modulo E) p_0_111121211112[color=#798040, issapicrule,
                                 role='Resolve1']:
   [ State_111121211112( skT.1, ypcs2.1, ysig1.1, ct.3, pk1.3, pk2.3 ) ]
  -->
   [ ]

// process: !
rule (modulo E) p_0_111121212[color=#ffffff, issapicrule,
                              role='Process']:
   [ State_111121212( skT.1 ) ] --> [ !Semistate_1111212121( skT.1 ) ]

// process: !
rule (modulo E) p_1_111121212[color=#ffffff, issapicrule,
                              role='Process']:
   [ !Semistate_1111212121( skT.1 ) ] --> [ State_1111212121( skT.1 ) ]

// process: |
rule (modulo E) p_0_1111212121[color=#ffffff, issapicrule,
                               role='Process']:
   [ State_1111212121( skT.1 ) ]
  -->
   [ State_11112121211( skT.1 ), State_11112121212( skT.1 ) ]

// process: WitnessAbort();
rule (modulo E) WitnessAbort_0_11112121211[color=#ffffff, issapicrule, role='Process']:
   [ State_11112121211( skT.1 ) ] --> [ State_111121212111( skT.1 ) ]

// process: in(signed.1);
rule (modulo E) insigned_0_111121212111[color=#804059, issapicrule, role='WitnessAbort']:
   [ State_111121212111( skT.1 ), In( signed.1 ) ]
  -->
   [ State_1111212121111( signed.1, skT.1 ) ]

// process: let <<ct.4, pk(sk1.1), pk2.4>, signed2.1>=check_getmsg(signed.1, pk(skT.1))
rule (modulo E) letctpkskpksignedcheckgetmsgsignedpkskT_0_1111212121111[color=#804059,
                                                                        issapicrule, role='WitnessAbort']:
   [ State_1111212121111( signed.1, skT.1 ) ]
  -->
   [
   Let_11112121211111( check_getmsg(signed.1, pk(skT.1)), signed.1, skT.1 )
   ]

// process: let <<ct.4, pk(sk1.1), pk2.4>, signed2.1>=check_getmsg(signed.1, pk(skT.1))
rule (modulo E) letctpkskpksignedcheckgetmsgsignedpkskT_1_1111212121111[color=#804059,
                                                                        issapicrule, role='WitnessAbort']:
   [
   Let_11112121211111( <<ct.4, pk(sk1.1), pk2.4>, signed2.1>, signed.1,
                       skT.1
   )
   ]
  -->
   [ State_11112121211111( signed.1, signed2.1, sk1.1, skT.1, ct.4, pk2.4 )
   ]

// process: if <ct.4, pk(sk1.1), pk2.4>=check_getmsg(signed2.1, pk(sk1.1))
rule (modulo E) ifctpkskpkcheckgetmsgsignedpksk_0_11112121211111[color=#804059,
                                                                 issapicrule, role='WitnessAbort']:
   [ State_11112121211111( signed.1, signed2.1, sk1.1, skT.1, ct.4, pk2.4 )
   ]
  --[
  Pred_Eq( <ct.4, pk(sk1.1), pk2.4>, check_getmsg(signed2.1, pk(sk1.1)) )
  ]->
   [ State_111121212111111( signed.1, signed2.1, sk1.1, skT.1, ct.4, pk2.4 )
   ]

// process: if <ct.4, pk(sk1.1), pk2.4>=check_getmsg(signed2.1, pk(sk1.1))
rule (modulo E) ifctpkskpkcheckgetmsgsignedpksk_1_11112121211111[color=#804059,
                                                                 issapicrule, role='WitnessAbort']:
   [ State_11112121211111( signed.1, signed2.1, sk1.1, skT.1, ct.4, pk2.4 )
   ]
  --[
  Pred_Not_Eq( <ct.4, pk(sk1.1), pk2.4>, check_getmsg(signed2.1, pk(sk1.1))
  )
  ]->
   [ State_111121212111112( signed.1, signed2.1, sk1.1, skT.1, ct.4, pk2.4 )
   ]

// process: event AbortCert( ct.4 );
rule (modulo E) eventAbortCertct_0_111121212111111[color=#804059, issapicrule,
                                                   role='WitnessAbort']:
   [ State_111121212111111( signed.1, signed2.1, sk1.1, skT.1, ct.4, pk2.4 )
   ]
  --[ AbortCert( ct.4 ) ]->
   [
   State_1111212121111111( signed.1, signed2.1, sk1.1, skT.1, ct.4, pk2.4 )
   ]

// process: 0
rule (modulo E) p_0_1111212121111111[color=#804059,
                                     issapicrule, role='WitnessAbort']:
   [
   State_1111212121111111( signed.1, signed2.1, sk1.1, skT.1, ct.4, pk2.4 )
   ]
  -->
   [ ]

// process: 0
rule (modulo E) p_0_111121212111112[color=#804059,
                                    issapicrule, role='WitnessAbort']:
   [ State_111121212111112( signed.1, signed2.1, sk1.1, skT.1, ct.4, pk2.4 )
   ]
  -->
   [ ]

// process: !
rule (modulo E) p_0_11112121212[color=#ffffff, issapicrule,
                                role='Process']:
   [ State_11112121212( skT.1 ) ] --> [ !Semistate_111121212121( skT.1 ) ]

// process: !
rule (modulo E) p_1_11112121212[color=#ffffff, issapicrule,
                                role='Process']:
   [ !Semistate_111121212121( skT.1 ) ] --> [ State_111121212121( skT.1 ) ]

// process: WitnessResolved();
rule (modulo E) WitnessResolved_0_111121212121[color=#ffffff, issapicrule, role='Process']:
   [ State_111121212121( skT.1 ) ] --> [ State_1111212121211( skT.1 ) ]

// process: in(<xsig.1, pk1.4, pk2.5>);
rule (modulo E) inxsigpkpk_0_1111212121211[color=#40805f, issapicrule,
                                           role='WitnessResolved']:
   [ State_1111212121211( skT.1 ), In( <xsig.1, pk1.4, pk2.5> ) ]
  -->
   [ State_11112121212111( skT.1, xsig.1, pk1.4, pk2.5 ) ]

// process: let <xsig1.1, xsig2.1>=check_getmsg(xsig.1, pk(skT.1))
rule (modulo E) letxsigxsigcheckgetmsgxsigpkskT_0_11112121212111[color=#40805f,
                                                                 issapicrule, role='WitnessResolved']:
   [ State_11112121212111( skT.1, xsig.1, pk1.4, pk2.5 ) ]
  -->
   [
   Let_111121212121111( check_getmsg(xsig.1, pk(skT.1)), skT.1, xsig.1,
                        pk1.4, pk2.5
   )
   ]

// process: let <xsig1.1, xsig2.1>=check_getmsg(xsig.1, pk(skT.1))
rule (modulo E) letxsigxsigcheckgetmsgxsigpkskT_1_11112121212111[color=#40805f,
                                                                 issapicrule, role='WitnessResolved']:
   [ Let_111121212121111( <xsig1.1, xsig2.1>, skT.1, xsig.1, pk1.4, pk2.5 )
   ]
  -->
   [ State_111121212121111( skT.1, xsig.1, xsig1.1, xsig2.1, pk1.4, pk2.5 )
   ]

// process: if verify(xsig1.1, pk1.4, check_getmsg(xsig1.1, pk1.4))=true
rule (modulo E) ifverifyxsigpkcheckgetmsgxsigpktrue_0_111121212121111[color=#40805f,
                                                                      issapicrule, role='WitnessResolved']:
   [ State_111121212121111( skT.1, xsig.1, xsig1.1, xsig2.1, pk1.4, pk2.5 )
   ]
  --[ Pred_Eq( verify(xsig1.1, pk1.4, check_getmsg(xsig1.1, pk1.4)), true )
  ]->
   [ State_1111212121211111( skT.1, xsig.1, xsig1.1, xsig2.1, pk1.4, pk2.5 )
   ]

// process: if verify(xsig1.1, pk1.4, check_getmsg(xsig1.1, pk1.4))=true
rule (modulo E) ifverifyxsigpkcheckgetmsgxsigpktrue_1_111121212121111[color=#40805f,
                                                                      issapicrule, role='WitnessResolved']:
   [ State_111121212121111( skT.1, xsig.1, xsig1.1, xsig2.1, pk1.4, pk2.5 )
   ]
  --[
  Pred_Not_Eq( verify(xsig1.1, pk1.4, check_getmsg(xsig1.1, pk1.4)), true )
  ]->
   [ State_1111212121211112( skT.1, xsig.1, xsig1.1, xsig2.1, pk1.4, pk2.5 )
   ]

// process: if check_getmsg(xsig1.1, pk1.4)=check_getmsg(xsig2.1, pk2.5)
rule (modulo E) ifcheckgetmsgxsigpkcheckgetmsgxsigpk_0_1111212121211111[color=#40805f,
                                                                        issapicrule, role='WitnessResolved']:
   [ State_1111212121211111( skT.1, xsig.1, xsig1.1, xsig2.1, pk1.4, pk2.5 )
   ]
  --[ Pred_Eq( check_getmsg(xsig1.1, pk1.4), check_getmsg(xsig2.1, pk2.5) )
  ]->
   [
   State_11112121212111111( skT.1, xsig.1, xsig1.1, xsig2.1, pk1.4, pk2.5 )
   ]

// process: if check_getmsg(xsig1.1, pk1.4)=check_getmsg(xsig2.1, pk2.5)
rule (modulo E) ifcheckgetmsgxsigpkcheckgetmsgxsigpk_1_1111212121211111[color=#40805f,
                                                                        issapicrule, role='WitnessResolved']:
   [ State_1111212121211111( skT.1, xsig.1, xsig1.1, xsig2.1, pk1.4, pk2.5 )
   ]
  --[
  Pred_Not_Eq( check_getmsg(xsig1.1, pk1.4), check_getmsg(xsig2.1, pk2.5) )
  ]->
   [
   State_11112121212111112( skT.1, xsig.1, xsig1.1, xsig2.1, pk1.4, pk2.5 )
   ]

// process: event ResolveCert( check_getmsg(xsig1.1, pk1.4) );
rule (modulo E) eventResolveCertcheckgetmsgxsigpk_0_11112121212111111[color=#40805f,
                                                                      issapicrule, role='WitnessResolved']:
   [
   State_11112121212111111( skT.1, xsig.1, xsig1.1, xsig2.1, pk1.4, pk2.5 )
   ]
  --[ ResolveCert( check_getmsg(xsig1.1, pk1.4) ) ]->
   [
   State_111121212121111111( skT.1, xsig.1, xsig1.1, xsig2.1, pk1.4, pk2.5 )
   ]

// process: 0
rule (modulo E) p_0_111121212121111111[color=#40805f,
                                       issapicrule, role='WitnessResolved']:
   [
   State_111121212121111111( skT.1, xsig.1, xsig1.1, xsig2.1, pk1.4, pk2.5 )
   ]
  -->
   [ ]

// process: 0
rule (modulo E) p_0_11112121212111112[color=#40805f,
                                      issapicrule, role='WitnessResolved']:
   [
   State_11112121212111112( skT.1, xsig.1, xsig1.1, xsig2.1, pk1.4, pk2.5 )
   ]
  -->
   [ ]

// process: 0
rule (modulo E) p_0_1111212121211112[color=#40805f,
                                     issapicrule, role='WitnessResolved']:
   [ State_1111212121211112( skT.1, xsig.1, xsig1.1, xsig2.1, pk1.4, pk2.5 )
   ]
  -->
   [ ]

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

restriction locking_2:
  "∀ p pp l x lp #t1 #t3.
    ((Lock_2( p, l, x ) @ #t1) ∧ (Lock( pp, lp, x ) @ #t3)) ⇒
    ((((#t1 < #t3) ∧
       (∃ #t2.
         (((((Unlock_2( p, l, x ) @ #t2) ∧ (#t1 < #t2)) ∧ (#t2 < #t3)) ∧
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

#tamarin_dylean Contract.deep as Contract.Replay
