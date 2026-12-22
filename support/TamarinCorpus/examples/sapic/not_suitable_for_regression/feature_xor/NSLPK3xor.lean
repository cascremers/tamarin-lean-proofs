-- The theory of `examples/sapic/not-suitable-for-regression/feature-xor/NSLPK3xor.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `NSLPK3xor.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory NSLPK3XOR

begin

// Function signature and definition of the equational theory E

builtins: xor
functions: adec/2, aenc/2, fst/1, pair/2, pk/1, snd/1
equations:
    adec(aenc(x.1, pk(x.2)), x.2) = x.1,
    fst(<x.1, x.2>) = x.1,
    snd(<x.1, x.2>) = x.2

heuristic: p

lemma types [sources]:
  all-traces
  "(∀ ni m1 #i.
     (IN_R_1_ni( ni, m1 ) @ #i) ⇒
     ((∃ #j. (!KU( ni ) @ #j) ∧ (#j < #i)) ∨ (∃ #j. OUT_I_1( m1 ) @ #j))) ∧
   (∀ nr m2 #i.
     (IN_I_2_nr( nr, m2 ) @ #i) ⇒
     ((∃ #j. (!KU( nr ) @ #j) ∧ (#j < #i)) ∨ (∃ #j. OUT_R_1( m2 ) @ #j)))"
/*
guarded formula characterizing all counter-examples:
"((∃ ni m1 #i.
    (IN_R_1_ni( ni, m1 ) @ #i)
   ∧
    (∀ #j. (!KU( ni ) @ #j) ⇒ ¬(#j < #i)) ∧
    (∀ #j. (OUT_I_1( m1 ) @ #j) ⇒ ⊥)) ∨
  (∃ nr m2 #i.
    (IN_I_2_nr( nr, m2 ) @ #i)
   ∧
    (∀ #j. (!KU( nr ) @ #j) ⇒ ¬(#j < #i)) ∧
    (∀ #j. (OUT_R_1( m2 ) @ #j) ⇒ ⊥)))"
*/
by sorry

restriction onekeypername:
  "¬(∃ A #i #j.
      ((Register( A ) @ #i) ∧ (Register( A ) @ #j)) ∧ (¬(#i = #j)))"
  // safety formula

lemma nonce_secrecy:
  exists-trace
  "∃ A B s #i.
    (((Secret( A, B, s ) @ #i) ∧ (∃ #j. K( s ) @ #j)) ∧
     (¬(∃ #r. RevLtk( A ) @ #r))) ∧
    (¬(∃ #r. RevLtk( B ) @ #r))"
/*
guarded formula characterizing all satisfying traces:
"∃ A B s #i.
  (Secret( A, B, s ) @ #i)
 ∧
  (∃ #j. (K( s ) @ #j)) ∧
  (∀ #r. (RevLtk( A ) @ #r) ⇒ ⊥) ∧
  (∀ #r. (RevLtk( B ) @ #r) ⇒ ⊥)"
*/
by sorry

lemma injective_agree:
  exists-trace
  "¬(∀ actor peer params #i.
      (Commit( actor, peer, params ) @ #i) ⇒
      (((∃ #j.
          ((Running( actor, peer, params ) @ #j) ∧ (#j < #i)) ∧
          (¬(∃ actor2 peer2 #i2.
              (Commit( actor2, peer2, params ) @ #i2) ∧ (¬(#i = #i2))))) ∨
        (∃ #r. RevLtk( actor ) @ #r)) ∨
       (∃ #r. RevLtk( peer ) @ #r)))"
/*
guarded formula characterizing all satisfying traces:
"∃ actor peer params #i.
  (Commit( actor, peer, params ) @ #i)
 ∧
  (∀ #j.
    (Running( actor, peer, params ) @ #j)
   ⇒
    ((¬(#j < #i)) ∨
     (∃ actor2 peer2 #i2.
       (Commit( actor2, peer2, params ) @ #i2) ∧ ¬(#i = #i2)))) ∧
  (∀ #r. (RevLtk( actor ) @ #r) ⇒ ⊥) ∧
  (∀ #r. (RevLtk( peer ) @ #r) ⇒ ⊥)"
*/
by sorry

lemma session_key_setup_possible:
  exists-trace
  "∃ A B s #i.
    ((Secret( A, B, s ) @ #i) ∧ (¬(∃ #r. RevLtk( A ) @ #r))) ∧
    (¬(∃ #r. RevLtk( B ) @ #r))"
/*
guarded formula characterizing all satisfying traces:
"∃ A B s #i.
  (Secret( A, B, s ) @ #i)
 ∧
  (∀ #r. (RevLtk( A ) @ #r) ⇒ ⊥) ∧ (∀ #r. (RevLtk( B ) @ #r) ⇒ ⊥)"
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

// process: |
rule (modulo E) p_0_1[color=#ffffff, issapicrule,
                      role='Process']:
   [ State_1( ) ] --> [ State_11( ), State_12( ) ]

// process: |
rule (modulo E) p_0_11[color=#ffffff, issapicrule,
                       role='Process']:
   [ State_11( ) ] --> [ State_111( ), State_112( ) ]

// process: !
rule (modulo E) p_0_111[color=#ffffff, issapicrule,
                        role='Process']:
   [ State_111( ) ] --> [ !Semistate_1111( ) ]

// process: !
rule (modulo E) p_1_111[color=#ffffff, issapicrule,
                        role='Process']:
   [ !Semistate_1111( ) ] --> [ State_1111( ) ]

// process: Register();
rule (modulo E) Register_0_1111[color=#ffffff,
                                issapicrule, role='Process']:
   [ State_1111( ) ] --> [ State_11111( ) ]

// process: in($A.1);
rule (modulo E) inA_0_11111[color=#4e8040,
                            issapicrule, role='Register']:
   [ State_11111( ), In( $A.1 ) ] --> [ State_111111( $A.1 ) ]

// process: new ~ltkA.1;
rule (modulo E) newltkA_0_111111[color=#4e8040,
                                 issapicrule, role='Register']:
   [ State_111111( $A.1 ), Fr( ~ltkA.1 ) ]
  -->
   [ State_1111111( $A.1, ~ltkA.1 ) ]

// process: event Register( $A.1 );
rule (modulo E) eventRegisterA_0_1111111[color=#4e8040, issapicrule, role='Register']:
   [ State_1111111( $A.1, ~ltkA.1 ) ]
  --[ Register( $A.1 ) ]->
   [ State_11111111( $A.1, ~ltkA.1 ) ]

// process: lock $A.1;
rule (modulo E) lockA_0_11111111[color=#4e8040,
                                 issapicrule, role='Register']:
   [ State_11111111( $A.1, ~ltkA.1 ), Fr( lock ) ]
  --[ Lock_0( '0', lock, $A.1 ), Lock( '0', lock, $A.1 ) ]->
   [ State_111111111( lock, $A.1, ~ltkA.1 ) ]

// process: insert <'Ltk', $A.1>,~ltkA.1;
rule (modulo E) insertLtkAltkA_0_111111111[color=#4e8040, issapicrule,
                                           role='Register']:
   [ State_111111111( lock, $A.1, ~ltkA.1 ) ]
  --[ Insert( <'Ltk', $A.1>, ~ltkA.1 ) ]->
   [ State_1111111111( lock, $A.1, ~ltkA.1 ) ]

// process: insert <'Pk', $A.1>,pk(~ltkA.1);
rule (modulo E) insertPkApkltkA_0_1111111111[color=#4e8040, issapicrule,
                                             role='Register']:
   [ State_1111111111( lock, $A.1, ~ltkA.1 ) ]
  --[ Insert( <'Pk', $A.1>, pk(~ltkA.1) ) ]->
   [ State_11111111111( lock, $A.1, ~ltkA.1 ) ]

// process: unlock $A.1;
rule (modulo E) unlockA_0_11111111111[color=#4e8040, issapicrule, role='Register']:
   [ State_11111111111( lock, $A.1, ~ltkA.1 ) ]
  --[ Unlock_0( '0', lock, $A.1 ), Unlock( '0', lock, $A.1 ) ]->
   [ State_111111111111( lock, $A.1, ~ltkA.1 ) ]

// process: out(pk(~ltkA.1));
rule (modulo E) outpkltkA_0_111111111111[color=#4e8040, issapicrule, role='Register']:
   [ State_111111111111( lock, $A.1, ~ltkA.1 ) ]
  -->
   [ State_1111111111111( lock, $A.1, ~ltkA.1 ), Out( pk(~ltkA.1) ) ]

// process: 0
rule (modulo E) p_0_1111111111111[color=#4e8040,
                                  issapicrule, role='Register']:
   [ State_1111111111111( lock, $A.1, ~ltkA.1 ) ] --> [ ]

// process: !
rule (modulo E) p_0_112[color=#ffffff, issapicrule,
                        role='Process']:
   [ State_112( ) ] --> [ !Semistate_1121( ) ]

// process: !
rule (modulo E) p_1_112[color=#ffffff, issapicrule,
                        role='Process']:
   [ !Semistate_1121( ) ] --> [ State_1121( ) ]

// process: Reveal_ltk();
rule (modulo E) Revealltk_0_1121[color=#ffffff,
                                 issapicrule, role='Process']:
   [ State_1121( ) ] --> [ State_11211( ) ]

// process: in(A.2);
rule (modulo E) inA_0_11211[color=#804040,
                            issapicrule, role='Reveal_ltk']:
   [ State_11211( ), In( A.2 ) ] --> [ State_112111( A.2 ) ]

// process: lookup <'Ltk', A.2> as ltkA.2
rule (modulo E) lookupLtkAasltkA_0_112111[color=#804040, no_derivcheck, issapicrule,
                                          role='Reveal_ltk']:
   [ State_112111( A.2 ) ]
  --[ IsIn( <'Ltk', A.2>, ltkA.2 ) ]->
   [ State_1121111( A.2, ltkA.2 ) ]

// process: lookup <'Ltk', A.2> as ltkA.2
rule (modulo E) lookupLtkAasltkA_1_112111[color=#804040, no_derivcheck, issapicrule,
                                          role='Reveal_ltk']:
   [ State_112111( A.2 ) ]
  --[ IsNotSet( <'Ltk', A.2> ) ]->
   [ State_1121112( A.2 ) ]

// process: event RevLtk( A.2 );
rule (modulo E) eventRevLtkA_0_1121111[color=#804040, issapicrule, role='Reveal_ltk']:
   [ State_1121111( A.2, ltkA.2 ) ]
  --[ RevLtk( A.2 ) ]->
   [ State_11211111( A.2, ltkA.2 ) ]

// process: out(ltkA.2);
rule (modulo E) outltkA_0_11211111[color=#804040,
                                   issapicrule, role='Reveal_ltk']:
   [ State_11211111( A.2, ltkA.2 ) ]
  -->
   [ State_112111111( A.2, ltkA.2 ), Out( ltkA.2 ) ]

// process: 0
rule (modulo E) p_0_112111111[color=#804040, issapicrule,
                              role='Reveal_ltk']:
   [ State_112111111( A.2, ltkA.2 ) ] --> [ ]

// process: 0
rule (modulo E) p_0_1121112[color=#804040, issapicrule,
                            role='Reveal_ltk']:
   [ State_1121112( A.2 ) ] --> [ ]

// process: !
rule (modulo E) p_0_12[color=#ffffff, issapicrule,
                       role='Process']:
   [ State_12( ) ] --> [ !Semistate_121( ) ]

// process: !
rule (modulo E) p_1_12[color=#ffffff, issapicrule,
                       role='Process']:
   [ !Semistate_121( ) ] --> [ State_121( ) ]

// process: Initiator();
rule (modulo E) Initiator_0_121[color=#ffffff,
                                issapicrule, role='Process']:
   [ State_121( ) ] --> [ State_1211( ) ]

// process: in(<$I.1, $R.1>);
rule (modulo E) inIR_0_1211[color=#80404f,
                            issapicrule, role='Initiator']:
   [ State_1211( ), In( <$I.1, $R.1> ) ] --> [ State_12111( $I.1, $R.1 ) ]

// process: lookup <'Pk', $R.1> as pkR.1
rule (modulo E) lookupPkRaspkR_0_12111[color=#80404f, no_derivcheck, issapicrule,
                                       role='Initiator']:
   [ State_12111( $I.1, $R.1 ) ]
  --[ IsIn( <'Pk', $R.1>, pkR.1 ) ]->
   [ State_121111( $I.1, $R.1, pkR.1 ) ]

// process: lookup <'Pk', $R.1> as pkR.1
rule (modulo E) lookupPkRaspkR_1_12111[color=#80404f, no_derivcheck, issapicrule,
                                       role='Initiator']:
   [ State_12111( $I.1, $R.1 ) ]
  --[ IsNotSet( <'Pk', $R.1> ) ]->
   [ State_121112( $I.1, $R.1 ) ]

// process: new ~ni.1;
rule (modulo E) newni_0_121111[color=#80404f,
                               issapicrule, role='Initiator']:
   [ State_121111( $I.1, $R.1, pkR.1 ), Fr( ~ni.1 ) ]
  -->
   [ State_1211111( $I.1, $R.1, ~ni.1, pkR.1 ) ]

// process: event OUT_I_1( aenc(<'1', ~ni.1, $I.1>, pkR.1) );
rule (modulo E) eventOUTIaencniIpkR_0_1211111[color=#80404f,
                                              issapicrule, role='Initiator']:
   [ State_1211111( $I.1, $R.1, ~ni.1, pkR.1 ) ]
  --[ OUT_I_1( aenc(<'1', ~ni.1, $I.1>, pkR.1) ) ]->
   [ State_12111111( $I.1, $R.1, ~ni.1, pkR.1 ) ]

// process: out(aenc(<'1', ~ni.1, $I.1>, pkR.1));
rule (modulo E) outaencniIpkR_0_12111111[color=#80404f, issapicrule,
                                         role='Initiator']:
   [ State_12111111( $I.1, $R.1, ~ni.1, pkR.1 ) ]
  -->
   [
   State_121111111( $I.1, $R.1, ~ni.1, pkR.1 ),
   Out( aenc(<'1', ~ni.1, $I.1>, pkR.1) )
   ]

// process: lookup <'Ltk', $I.1> as ltkI.1
rule (modulo E) lookupLtkIasltkI_0_121111111[color=#80404f, no_derivcheck,
                                             issapicrule, role='Initiator']:
   [ State_121111111( $I.1, $R.1, ~ni.1, pkR.1 ) ]
  --[ IsIn( <'Ltk', $I.1>, ltkI.1 ) ]->
   [ State_1211111111( $I.1, $R.1, ~ni.1, ltkI.1, pkR.1 ) ]

// process: lookup <'Ltk', $I.1> as ltkI.1
rule (modulo E) lookupLtkIasltkI_1_121111111[color=#80404f, no_derivcheck,
                                             issapicrule, role='Initiator']:
   [ State_121111111( $I.1, $R.1, ~ni.1, pkR.1 ) ]
  --[ IsNotSet( <'Ltk', $I.1> ) ]->
   [ State_1211111112( $I.1, $R.1, ~ni.1, pkR.1 ) ]

// process: in(aenc(<'2', =~ni.1, x.1>, pk(=ltkI.1)));
rule (modulo E) inaencnixpkltkI_0_1211111111[color=#80404f,
                                             issapicrule, role='Initiator']:
   [
   State_1211111111( $I.1, $R.1, ~ni.1, ltkI.1, pkR.1 ),
   In( aenc(<'2', ~ni.1, x.1>, pk(ltkI.1)) )
   ]
  -->
   [ State_12111111111( $I.1, $R.1, ~ni.1, ltkI.1, pkR.1, x.1 ) ]

// process: event IN_I_2_nr( ($R.1⊕x.1), aenc(<'2', ~ni.1, x.1>, pk(ltkI.1)) );
rule (modulo E) eventINInrRxaencnixpkltkI_0_12111111111[color=#80404f,
                                                        issapicrule, role='Initiator']:
   [ State_12111111111( $I.1, $R.1, ~ni.1, ltkI.1, pkR.1, x.1 ) ]
  --[ IN_I_2_nr( ($R.1⊕x.1), aenc(<'2', ~ni.1, x.1>, pk(ltkI.1)) ) ]->
   [ State_121111111111( $I.1, $R.1, ~ni.1, ltkI.1, pkR.1, x.1 ) ]

// process: event Commit( $I.1, $R.1, <'init', ~ni.1, ($R.1⊕x.1)> );
rule (modulo E) eventCommitIRinitniRx_0_121111111111[color=#80404f,
                                                     issapicrule, role='Initiator']:
   [ State_121111111111( $I.1, $R.1, ~ni.1, ltkI.1, pkR.1, x.1 ) ]
  --[ Commit( $I.1, $R.1, <'init', ~ni.1, ($R.1⊕x.1)> ) ]->
   [ State_1211111111111( $I.1, $R.1, ~ni.1, ltkI.1, pkR.1, x.1 ) ]

// process: event Running( $R.1, $I.1, <'resp', ~ni.1, ($R.1⊕x.1)> );
rule (modulo E) eventRunningRIrespniRx_0_1211111111111[color=#80404f,
                                                       issapicrule, role='Initiator']:
   [ State_1211111111111( $I.1, $R.1, ~ni.1, ltkI.1, pkR.1, x.1 ) ]
  --[ Running( $R.1, $I.1, <'resp', ~ni.1, ($R.1⊕x.1)> ) ]->
   [ State_12111111111111( $I.1, $R.1, ~ni.1, ltkI.1, pkR.1, x.1 ) ]

// process: out(aenc(<'3', ($R.1⊕x.1)>, pkR.1));
rule (modulo E) outaencRxpkR_0_12111111111111[color=#80404f, issapicrule,
                                              role='Initiator']:
   [ State_12111111111111( $I.1, $R.1, ~ni.1, ltkI.1, pkR.1, x.1 ) ]
  -->
   [
   State_121111111111111( $I.1, $R.1, ~ni.1, ltkI.1, pkR.1, x.1 ),
   Out( aenc(<'3', ($R.1⊕x.1)>, pkR.1) )
   ]

// process: event Secret( $I.1, $R.1, ($R.1⊕x.1) );
rule (modulo E) eventSecretIRRx_0_121111111111111[color=#80404f,
                                                  issapicrule, role='Initiator']:
   [ State_121111111111111( $I.1, $R.1, ~ni.1, ltkI.1, pkR.1, x.1 ) ]
  --[ Secret( $I.1, $R.1, ($R.1⊕x.1) ) ]->
   [ State_1211111111111111( $I.1, $R.1, ~ni.1, ltkI.1, pkR.1, x.1 ) ]

// process: event Secret( $I.1, $R.1, ~ni.1 );
rule (modulo E) eventSecretIRni_0_1211111111111111[color=#80404f, issapicrule,
                                                   role='Initiator']:
   [ State_1211111111111111( $I.1, $R.1, ~ni.1, ltkI.1, pkR.1, x.1 ) ]
  --[ Secret( $I.1, $R.1, ~ni.1 ) ]->
   [ State_12111111111111111( $I.1, $R.1, ~ni.1, ltkI.1, pkR.1, x.1 ) ]

// process: 0
rule (modulo E) p_0_12111111111111111[color=#80404f,
                                      issapicrule, role='Initiator']:
   [ State_12111111111111111( $I.1, $R.1, ~ni.1, ltkI.1, pkR.1, x.1 ) ]
  -->
   [ ]

// process: 0
rule (modulo E) p_0_1211111112[color=#80404f, issapicrule,
                               role='Initiator']:
   [ State_1211111112( $I.1, $R.1, ~ni.1, pkR.1 ) ] --> [ ]

// process: 0
rule (modulo E) p_0_121112[color=#80404f, issapicrule,
                           role='Initiator']:
   [ State_121112( $I.1, $R.1 ) ] --> [ ]

// process: !
rule (modulo E) p_0_2[color=#ffffff, issapicrule,
                      role='Process']:
   [ State_2( ) ] --> [ !Semistate_21( ) ]

// process: !
rule (modulo E) p_1_2[color=#ffffff, issapicrule,
                      role='Process']:
   [ !Semistate_21( ) ] --> [ State_21( ) ]

// process: Responder();
rule (modulo E) Responder_0_21[color=#ffffff,
                               issapicrule, role='Process']:
   [ State_21( ) ] --> [ State_211( ) ]

// process: in($R.2);
rule (modulo E) inR_0_211[color=#805d40,
                          issapicrule, role='Responder']:
   [ State_211( ), In( $R.2 ) ] --> [ State_2111( $R.2 ) ]

// process: lookup <'Ltk', $R.2> as ltkR.1
rule (modulo E) lookupLtkRasltkR_0_2111[color=#805d40, no_derivcheck, issapicrule,
                                        role='Responder']:
   [ State_2111( $R.2 ) ]
  --[ IsIn( <'Ltk', $R.2>, ltkR.1 ) ]->
   [ State_21111( ltkR.1, $R.2 ) ]

// process: lookup <'Ltk', $R.2> as ltkR.1
rule (modulo E) lookupLtkRasltkR_1_2111[color=#805d40, no_derivcheck, issapicrule,
                                        role='Responder']:
   [ State_2111( $R.2 ) ]
  --[ IsNotSet( <'Ltk', $R.2> ) ]->
   [ State_21112( $R.2 ) ]

// process: in(aenc(<'1', ni.2, $I.2>, pk(=ltkR.1)));
rule (modulo E) inaencniIpkltkR_0_21111[color=#805d40, issapicrule,
                                        role='Responder']:
   [ State_21111( ltkR.1, $R.2 ), In( aenc(<'1', ni.2, $I.2>, pk(ltkR.1)) )
   ]
  -->
   [ State_211111( ltkR.1, $I.2, $R.2, ni.2 ) ]

// process: lookup <'Pk', $I.2> as pkI.1
rule (modulo E) lookupPkIaspkI_0_211111[color=#805d40, no_derivcheck, issapicrule,
                                        role='Responder']:
   [ State_211111( ltkR.1, $I.2, $R.2, ni.2 ) ]
  --[ IsIn( <'Pk', $I.2>, pkI.1 ) ]->
   [ State_2111111( ltkR.1, pkI.1, $I.2, $R.2, ni.2 ) ]

// process: lookup <'Pk', $I.2> as pkI.1
rule (modulo E) lookupPkIaspkI_1_211111[color=#805d40, no_derivcheck, issapicrule,
                                        role='Responder']:
   [ State_211111( ltkR.1, $I.2, $R.2, ni.2 ) ]
  --[ IsNotSet( <'Pk', $I.2> ) ]->
   [ State_2111112( ltkR.1, $I.2, $R.2, ni.2 ) ]

// process: new ~nr.2;
rule (modulo E) newnr_0_2111111[color=#805d40,
                                issapicrule, role='Responder']:
   [ State_2111111( ltkR.1, pkI.1, $I.2, $R.2, ni.2 ), Fr( ~nr.2 ) ]
  -->
   [ State_21111111( ltkR.1, pkI.1, $I.2, $R.2, ~nr.2, ni.2 ) ]

// process: event IN_R_1_ni( ni.2, aenc(<'1', ni.2, $I.2>, pk(ltkR.1)) );
rule (modulo E) eventINRniniaencniIpkltkR_0_21111111[color=#805d40,
                                                     issapicrule, role='Responder']:
   [ State_21111111( ltkR.1, pkI.1, $I.2, $R.2, ~nr.2, ni.2 ) ]
  --[ IN_R_1_ni( ni.2, aenc(<'1', ni.2, $I.2>, pk(ltkR.1)) ) ]->
   [ State_211111111( ltkR.1, pkI.1, $I.2, $R.2, ~nr.2, ni.2 ) ]

// process: event OUT_R_1( aenc(<'2', ni.2, ($R.2⊕~nr.2)>, pkI.1) );
rule (modulo E) eventOUTRaencniRnrpkI_0_211111111[color=#805d40,
                                                  issapicrule, role='Responder']:
   [ State_211111111( ltkR.1, pkI.1, $I.2, $R.2, ~nr.2, ni.2 ) ]
  --[ OUT_R_1( aenc(<'2', ni.2, ($R.2⊕~nr.2)>, pkI.1) ) ]->
   [ State_2111111111( ltkR.1, pkI.1, $I.2, $R.2, ~nr.2, ni.2 ) ]

// process: event Running( $I.2, $R.2, <'init', ni.2, ~nr.2> );
rule (modulo E) eventRunningIRinitninr_0_2111111111[color=#805d40,
                                                    issapicrule, role='Responder']:
   [ State_2111111111( ltkR.1, pkI.1, $I.2, $R.2, ~nr.2, ni.2 ) ]
  --[ Running( $I.2, $R.2, <'init', ni.2, ~nr.2> ) ]->
   [ State_21111111111( ltkR.1, pkI.1, $I.2, $R.2, ~nr.2, ni.2 ) ]

// process: out(aenc(<'2', ni.2, ($R.2⊕~nr.2)>, pkI.1));
rule (modulo E) outaencniRnrpkI_0_21111111111[color=#805d40,
                                              issapicrule, role='Responder']:
   [ State_21111111111( ltkR.1, pkI.1, $I.2, $R.2, ~nr.2, ni.2 ) ]
  -->
   [
   State_211111111111( ltkR.1, pkI.1, $I.2, $R.2, ~nr.2, ni.2 ),
   Out( aenc(<'2', ni.2, ($R.2⊕~nr.2)>, pkI.1) )
   ]

// process: in(aenc(<'3', ~nr.3>, pk(=ltkR.1)));
rule (modulo E) inaencnrpkltkR_0_211111111111[color=#805d40, issapicrule,
                                              role='Responder']:
   [
   State_211111111111( ltkR.1, pkI.1, $I.2, $R.2, ~nr.2, ni.2 ),
   In( aenc(<'3', ~nr.3>, pk(ltkR.1)) )
   ]
  -->
   [ State_2111111111111( ltkR.1, pkI.1, $I.2, $R.2, ~nr.2, ni.2, ~nr.3 ) ]

// process: event Commit( $R.2, $I.2, <'resp', ni.2, ~nr.3> );
rule (modulo E) eventCommitRIrespninr_0_2111111111111[color=#805d40,
                                                      issapicrule, role='Responder']:
   [ State_2111111111111( ltkR.1, pkI.1, $I.2, $R.2, ~nr.2, ni.2, ~nr.3 ) ]
  --[ Commit( $R.2, $I.2, <'resp', ni.2, ~nr.3> ) ]->
   [ State_21111111111111( ltkR.1, pkI.1, $I.2, $R.2, ~nr.2, ni.2, ~nr.3 ) ]

// process: event Secret( $R.2, $I.2, ~nr.3 );
rule (modulo E) eventSecretRInr_0_21111111111111[color=#805d40, issapicrule,
                                                 role='Responder']:
   [ State_21111111111111( ltkR.1, pkI.1, $I.2, $R.2, ~nr.2, ni.2, ~nr.3 ) ]
  --[ Secret( $R.2, $I.2, ~nr.3 ) ]->
   [ State_211111111111111( ltkR.1, pkI.1, $I.2, $R.2, ~nr.2, ni.2, ~nr.3 )
   ]

// process: event Secret( $R.2, $I.2, ni.2 );
rule (modulo E) eventSecretRIni_0_211111111111111[color=#805d40, issapicrule,
                                                  role='Responder']:
   [ State_211111111111111( ltkR.1, pkI.1, $I.2, $R.2, ~nr.2, ni.2, ~nr.3 )
   ]
  --[ Secret( $R.2, $I.2, ni.2 ) ]->
   [ State_2111111111111111( ltkR.1, pkI.1, $I.2, $R.2, ~nr.2, ni.2, ~nr.3 )
   ]

// process: 0
rule (modulo E) p_0_2111111111111111[color=#805d40,
                                     issapicrule, role='Responder']:
   [ State_2111111111111111( ltkR.1, pkI.1, $I.2, $R.2, ~nr.2, ni.2, ~nr.3 )
   ]
  -->
   [ ]

// process: 0
rule (modulo E) p_0_2111112[color=#805d40, issapicrule,
                            role='Responder']:
   [ State_2111112( ltkR.1, $I.2, $R.2, ni.2 ) ] --> [ ]

// process: 0
rule (modulo E) p_0_21112[color=#805d40, issapicrule,
                          role='Responder']:
   [ State_21112( $R.2 ) ] --> [ ]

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

/*
WARNING: the following wellformedness checks failed!

Wellformedness-error in Process
  Variable bound twice: ~nr.
*/


end
#end_spthy

#tamarin_dylean NSLPK3XOR.deep as NSLPK3XOR.Replay
