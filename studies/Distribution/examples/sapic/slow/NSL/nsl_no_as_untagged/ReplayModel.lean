-- The theory of `examples/sapic/slow/NSL/nsl-no_as-untagged.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `nsl-no_as-untagged.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory NeedhamSchroeder

begin

// Function signature and definition of the equational theory E

functions: adec/2, aenc/2, fst/1, pair/2, pk/1, snd/1
equations:
    adec(aenc(x.1, pk(x.2)), x.2) = x.1,
    fst(<x.1, x.2>) = x.1,
    snd(<x.1, x.2>) = x.2

heuristic: p

lemma sanity1:
  all-traces "¬(∃ pka pkb k #t1. SessionA( pka, pkb, k ) @ #t1)"
/*
guarded formula characterizing all counter-examples:
"∃ pka pkb k #t1. (SessionA( pka, pkb, k ) @ #t1)"
*/
by sorry

lemma sanity2:
  all-traces "¬(∃ pka pkb k #t1. SessionB( pka, pkb, k ) @ #t1)"
/*
guarded formula characterizing all counter-examples:
"∃ pka pkb k #t1. (SessionB( pka, pkb, k ) @ #t1)"
*/
by sorry

lemma source [sources, reuse]:
  all-traces
  "(∀ ni m1 #i.
     (IN_R_1_ni( ni, m1 ) @ #i) ⇒
     (((∃ #j. (!KU( ni ) @ #j) ∧ (#j < #i)) ∨ (∃ #j. OUT_I_1( m1 ) @ #j)) ∨
      (∃ #j. OUT_I_2( m1 ) @ #j))) ∧
   (∀ nr m2 #i.
     (IN_I_2_nr( nr, m2 ) @ #i) ⇒
     ((∃ #j. (!KU( nr ) @ #j) ∧ (#j < #i)) ∨ (∃ #j. OUT_R_1( m2 ) @ #j)))"
/*
guarded formula characterizing all counter-examples:
"((∃ ni m1 #i.
    (IN_R_1_ni( ni, m1 ) @ #i)
   ∧
    (∀ #j. (!KU( ni ) @ #j) ⇒ ¬(#j < #i)) ∧
    (∀ #j. (OUT_I_1( m1 ) @ #j) ⇒ ⊥) ∧
    (∀ #j. (OUT_I_2( m1 ) @ #j) ⇒ ⊥)) ∨
  (∃ nr m2 #i.
    (IN_I_2_nr( nr, m2 ) @ #i)
   ∧
    (∀ #j. (!KU( nr ) @ #j) ⇒ ¬(#j < #i)) ∧
    (∀ #j. (OUT_R_1( m2 ) @ #j) ⇒ ⊥)))"
*/
by sorry

lemma secrecy:
  all-traces
  "¬(∃ pka pkb k #t1 #t2 #i1 #i2.
      (((SessionA( pka, pkb, k ) @ #t1) ∧ (!KU( k ) @ #t2)) ∧
       (HonestA( pka ) @ #i1)) ∧
      (HonestB( pkb ) @ #i2))"
/*
guarded formula characterizing all counter-examples:
"∃ pka pkb k #t1 #t2 #i1 #i2.
  (SessionA( pka, pkb, k ) @ #t1) ∧
  (!KU( k ) @ #t2) ∧
  (HonestA( pka ) @ #i1) ∧
  (HonestB( pkb ) @ #i2)"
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

// process: |
rule (modulo E) p_0_1[color=#ffffff, issapicrule,
                      role='Process']:
   [ State_1( ) ] --> [ State_11( ), State_12( ) ]

// process: new skA.1;
rule (modulo E) newskA_0_11[color=#ffffff,
                            issapicrule, role='Process']:
   [ State_11( ), Fr( skA.1 ) ] --> [ State_111( skA.1 ) ]

// process: event HonestA( pk(skA.1) );
rule (modulo E) eventHonestApkskA_0_111[color=#ffffff, issapicrule, role='Process']:
   [ State_111( skA.1 ) ]
  --[ HonestA( pk(skA.1) ) ]->
   [ State_1111( skA.1 ) ]

// process: out(pk(skA.1));
rule (modulo E) outpkskA_0_1111[color=#ffffff,
                                issapicrule, role='Process']:
   [ State_1111( skA.1 ) ] --> [ State_11111( skA.1 ), Out( pk(skA.1) ) ]

// process: !
rule (modulo E) p_0_11111[color=#ffffff, issapicrule,
                          role='Process']:
   [ State_11111( skA.1 ) ] --> [ !Semistate_111111( skA.1 ) ]

// process: !
rule (modulo E) p_1_11111[color=#ffffff, issapicrule,
                          role='Process']:
   [ !Semistate_111111( skA.1 ) ] --> [ State_111111( skA.1 ) ]

// process: in(pkB.1);
rule (modulo E) inpkB_0_111111[color=#ffffff,
                               issapicrule, role='Process']:
   [ State_111111( skA.1 ), In( pkB.1 ) ]
  -->
   [ State_1111111( pkB.1, skA.1 ) ]

// process: new Na.1;
rule (modulo E) newNa_0_1111111[color=#ffffff,
                                issapicrule, role='Process']:
   [ State_1111111( pkB.1, skA.1 ), Fr( Na.1 ) ]
  -->
   [ State_11111111( Na.1, pkB.1, skA.1 ) ]

// process: event OUT_I_1( aenc(<Na.1, pk(skA.1)>, pkB.1) );
rule (modulo E) eventOUTIaencNapkskApkB_0_11111111[color=#ffffff,
                                                   issapicrule, role='Process']:
   [ State_11111111( Na.1, pkB.1, skA.1 ) ]
  --[ OUT_I_1( aenc(<Na.1, pk(skA.1)>, pkB.1) ) ]->
   [ State_111111111( Na.1, pkB.1, skA.1 ) ]

// process: out(aenc(<Na.1, pk(skA.1)>, pkB.1));
rule (modulo E) outaencNapkskApkB_0_111111111[color=#ffffff, issapicrule,
                                              role='Process']:
   [ State_111111111( Na.1, pkB.1, skA.1 ) ]
  -->
   [
   State_1111111111( Na.1, pkB.1, skA.1 ),
   Out( aenc(<Na.1, pk(skA.1)>, pkB.1) )
   ]

// process: in(cypher.1);
rule (modulo E) incypher_0_1111111111[color=#ffffff, issapicrule, role='Process']:
   [ State_1111111111( Na.1, pkB.1, skA.1 ), In( cypher.1 ) ]
  -->
   [ State_11111111111( Na.1, cypher.1, pkB.1, skA.1 ) ]

// process: let <=Na.1, xNb.1, =pkB.1>=adec(cypher.1, skA.1)
rule (modulo E) letNaxNbpkBadeccypherskA_0_11111111111[color=#ffffff,
                                                       issapicrule, role='Process']:
   [ State_11111111111( Na.1, cypher.1, pkB.1, skA.1 ) ]
  -->
   [ Let_111111111111( adec(cypher.1, skA.1), Na.1, cypher.1, pkB.1, skA.1 )
   ]

// process: let <=Na.1, xNb.1, =pkB.1>=adec(cypher.1, skA.1)
rule (modulo E) letNaxNbpkBadeccypherskA_1_11111111111[color=#ffffff,
                                                       issapicrule, role='Process']:
   [ Let_111111111111( <Na.1, xNb.1, pkB.1>, Na.1, cypher.1, pkB.1, skA.1 )
   ]
  -->
   [ State_111111111111( Na.1, cypher.1, pkB.1, skA.1, xNb.1 ) ]

// process: event IN_I_2_nr( xNb.1, aenc(<Na.1, xNb.1, pkB.1>, pk(skA.1)) );
rule (modulo E) eventINInrxNbaencNaxNbpkBpkskA_0_111111111111[color=#ffffff,
                                                              issapicrule, role='Process']:
   [ State_111111111111( Na.1, cypher.1, pkB.1, skA.1, xNb.1 ) ]
  --[ IN_I_2_nr( xNb.1, aenc(<Na.1, xNb.1, pkB.1>, pk(skA.1)) ) ]->
   [ State_1111111111111( Na.1, cypher.1, pkB.1, skA.1, xNb.1 ) ]

// process: new k.1;
rule (modulo E) newk_0_1111111111111[color=#ffffff,
                                     issapicrule, role='Process']:
   [ State_1111111111111( Na.1, cypher.1, pkB.1, skA.1, xNb.1 ), Fr( k.1 ) ]
  -->
   [ State_11111111111111( Na.1, cypher.1, k.1, pkB.1, skA.1, xNb.1 ) ]

// process: event OUT_I_2( aenc(<xNb.1, k.1>, pkB.1) );
rule (modulo E) eventOUTIaencxNbkpkB_0_11111111111111[color=#ffffff,
                                                      issapicrule, role='Process']:
   [ State_11111111111111( Na.1, cypher.1, k.1, pkB.1, skA.1, xNb.1 ) ]
  --[ OUT_I_2( aenc(<xNb.1, k.1>, pkB.1) ) ]->
   [ State_111111111111111( Na.1, cypher.1, k.1, pkB.1, skA.1, xNb.1 ) ]

// process: out(aenc(<xNb.1, k.1>, pkB.1));
rule (modulo E) outaencxNbkpkB_0_111111111111111[color=#ffffff, issapicrule,
                                                 role='Process']:
   [ State_111111111111111( Na.1, cypher.1, k.1, pkB.1, skA.1, xNb.1 ) ]
  -->
   [
   State_1111111111111111( Na.1, cypher.1, k.1, pkB.1, skA.1, xNb.1 ),
   Out( aenc(<xNb.1, k.1>, pkB.1) )
   ]

// process: event SessionA( pk(skA.1), pkB.1, k.1 );
rule (modulo E) eventSessionApkskApkBk_0_1111111111111111[color=#ffffff,
                                                          issapicrule, role='Process']:
   [ State_1111111111111111( Na.1, cypher.1, k.1, pkB.1, skA.1, xNb.1 ) ]
  --[ SessionA( pk(skA.1), pkB.1, k.1 ) ]->
   [ State_11111111111111111( Na.1, cypher.1, k.1, pkB.1, skA.1, xNb.1 ) ]

// process: 0
rule (modulo E) p_0_11111111111111111[color=#ffffff,
                                      issapicrule, role='Process']:
   [ State_11111111111111111( Na.1, cypher.1, k.1, pkB.1, skA.1, xNb.1 ) ]
  -->
   [ ]

// process: !
rule (modulo E) p_0_12[color=#ffffff, issapicrule,
                       role='Process']:
   [ State_12( ) ] --> [ !Semistate_121( ) ]

// process: !
rule (modulo E) p_1_12[color=#ffffff, issapicrule,
                       role='Process']:
   [ !Semistate_121( ) ] --> [ State_121( ) ]

// process: new skB.1;
rule (modulo E) newskB_0_121[color=#ffffff,
                             issapicrule, role='Process']:
   [ State_121( ), Fr( skB.1 ) ] --> [ State_1211( skB.1 ) ]

// process: event HonestB( pk(skB.1) );
rule (modulo E) eventHonestBpkskB_0_1211[color=#ffffff, issapicrule, role='Process']:
   [ State_1211( skB.1 ) ]
  --[ HonestB( pk(skB.1) ) ]->
   [ State_12111( skB.1 ) ]

// process: out(pk(skB.1));
rule (modulo E) outpkskB_0_12111[color=#ffffff, issapicrule, role='Process']:
   [ State_12111( skB.1 ) ] --> [ State_121111( skB.1 ), Out( pk(skB.1) ) ]

// process: !
rule (modulo E) p_0_121111[color=#ffffff, issapicrule,
                           role='Process']:
   [ State_121111( skB.1 ) ] --> [ !Semistate_1211111( skB.1 ) ]

// process: !
rule (modulo E) p_1_121111[color=#ffffff, issapicrule,
                           role='Process']:
   [ !Semistate_1211111( skB.1 ) ] --> [ State_1211111( skB.1 ) ]

// process: in(cypher1.1);
rule (modulo E) incypher_0_1211111[color=#ffffff, issapicrule, role='Process']:
   [ State_1211111( skB.1 ), In( cypher1.1 ) ]
  -->
   [ State_12111111( cypher1.1, skB.1 ) ]

// process: let <xNa.1, pkA.1>=adec(cypher1.1, skB.1)
rule (modulo E) letxNapkAadeccypherskB_0_12111111[color=#ffffff,
                                                  issapicrule, role='Process']:
   [ State_12111111( cypher1.1, skB.1 ) ]
  -->
   [ Let_121111111( adec(cypher1.1, skB.1), cypher1.1, skB.1 ) ]

// process: let <xNa.1, pkA.1>=adec(cypher1.1, skB.1)
rule (modulo E) letxNapkAadeccypherskB_1_12111111[color=#ffffff,
                                                  issapicrule, role='Process']:
   [ Let_121111111( <xNa.1, pkA.1>, cypher1.1, skB.1 ) ]
  -->
   [ State_121111111( cypher1.1, pkA.1, skB.1, xNa.1 ) ]

// process: event IN_R_1_ni( xNa.1, aenc(<xNa.1, pkA.1>, pk(skB.1)) );
rule (modulo E) eventINRnixNaaencxNapkApkskB_0_121111111[color=#ffffff,
                                                         issapicrule, role='Process']:
   [ State_121111111( cypher1.1, pkA.1, skB.1, xNa.1 ) ]
  --[ IN_R_1_ni( xNa.1, aenc(<xNa.1, pkA.1>, pk(skB.1)) ) ]->
   [ State_1211111111( cypher1.1, pkA.1, skB.1, xNa.1 ) ]

// process: new Nb.1;
rule (modulo E) newNb_0_1211111111[color=#ffffff,
                                   issapicrule, role='Process']:
   [ State_1211111111( cypher1.1, pkA.1, skB.1, xNa.1 ), Fr( Nb.1 ) ]
  -->
   [ State_12111111111( Nb.1, cypher1.1, pkA.1, skB.1, xNa.1 ) ]

// process: event OUT_R_1( aenc(<xNa.1, Nb.1, pk(skB.1)>, pkA.1) );
rule (modulo E) eventOUTRaencxNaNbpkskBpkA_0_12111111111[color=#ffffff,
                                                         issapicrule, role='Process']:
   [ State_12111111111( Nb.1, cypher1.1, pkA.1, skB.1, xNa.1 ) ]
  --[ OUT_R_1( aenc(<xNa.1, Nb.1, pk(skB.1)>, pkA.1) ) ]->
   [ State_121111111111( Nb.1, cypher1.1, pkA.1, skB.1, xNa.1 ) ]

// process: out(aenc(<xNa.1, Nb.1, pk(skB.1)>, pkA.1));
rule (modulo E) outaencxNaNbpkskBpkA_0_121111111111[color=#ffffff,
                                                    issapicrule, role='Process']:
   [ State_121111111111( Nb.1, cypher1.1, pkA.1, skB.1, xNa.1 ) ]
  -->
   [
   State_1211111111111( Nb.1, cypher1.1, pkA.1, skB.1, xNa.1 ),
   Out( aenc(<xNa.1, Nb.1, pk(skB.1)>, pkA.1) )
   ]

// process: in(cypher2.1);
rule (modulo E) incypher_0_1211111111111[color=#ffffff, issapicrule, role='Process']:
   [
   State_1211111111111( Nb.1, cypher1.1, pkA.1, skB.1, xNa.1 ),
   In( cypher2.1 )
   ]
  -->
   [ State_12111111111111( Nb.1, cypher1.1, cypher2.1, pkA.1, skB.1, xNa.1 )
   ]

// process: let <=Nb.1, xk.1>=adec(cypher2.1, skB.1)
rule (modulo E) letNbxkadeccypherskB_0_12111111111111[color=#ffffff,
                                                      issapicrule, role='Process']:
   [ State_12111111111111( Nb.1, cypher1.1, cypher2.1, pkA.1, skB.1, xNa.1 )
   ]
  -->
   [
   Let_121111111111111( adec(cypher2.1, skB.1), Nb.1, cypher1.1, cypher2.1,
                        pkA.1, skB.1, xNa.1
   )
   ]

// process: let <=Nb.1, xk.1>=adec(cypher2.1, skB.1)
rule (modulo E) letNbxkadeccypherskB_1_12111111111111[color=#ffffff,
                                                      issapicrule, role='Process']:
   [
   Let_121111111111111( <Nb.1, xk.1>, Nb.1, cypher1.1, cypher2.1, pkA.1,
                        skB.1, xNa.1
   )
   ]
  -->
   [
   State_121111111111111( Nb.1, cypher1.1, cypher2.1, pkA.1, skB.1, xNa.1,
                          xk.1
   )
   ]

// process: event SessionB( pkA.1, pk(skB.1), xk.1 );
rule (modulo E) eventSessionBpkApkskBxk_0_121111111111111[color=#ffffff,
                                                          issapicrule, role='Process']:
   [
   State_121111111111111( Nb.1, cypher1.1, cypher2.1, pkA.1, skB.1, xNa.1,
                          xk.1
   )
   ]
  --[ SessionB( pkA.1, pk(skB.1), xk.1 ) ]->
   [
   State_1211111111111111( Nb.1, cypher1.1, cypher2.1, pkA.1, skB.1, xNa.1,
                           xk.1
   )
   ]

// process: 0
rule (modulo E) p_0_1211111111111111[color=#ffffff,
                                     issapicrule, role='Process']:
   [
   State_1211111111111111( Nb.1, cypher1.1, cypher2.1, pkA.1, skB.1, xNa.1,
                           xk.1
   )
   ]
  -->
   [ ]

restriction single_session:
  "∀ #i #j. ((Init( ) @ #i) ∧ (Init( ) @ #j)) ⇒ (#i = #j)"
  // safety formula

/* All wellformedness checks were successful. */


end
#end_spthy

#tamarin_dylean NeedhamSchroeder.deep as NeedhamSchroeder.Replay
