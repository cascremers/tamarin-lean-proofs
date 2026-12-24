/- The spthy file from `lake-edhoc-DHmode-FS-KCI.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import Tamarin.DSL

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory edhoc

begin

// Function signature and definition of the equational theory E

builtins: diffie-hellman
builtins: dest-pairing
functions: hash/1, hkdfexpand/2, hkdfextract/2,
           pair/2, pk/1, sdec/2 [destructor], senc/2, sign/2, true/0, verify/3 [destructor]
equations:
    fst(<x.1, x.2>) = x.1,
    sdec(senc(x.1, x.2), x.2) = x.1,
    snd(<x.1, x.2>) = x.2,
    verify(sign(x.1, x.2), x.1, pk(x.2)) = true

heuristic: p

lemma executableR1:
  exists-trace "∃ pkI pkR k3 #i. AcceptR1( pkI, pkR, k3 ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ pkI pkR k3 #i. (AcceptR1( pkI, pkR, k3 ) @ #i)"
*/
by sorry

lemma executableR2:
  exists-trace "∃ pkI pkR k3 #i. AcceptR2( pkI, pkR, k3 ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ pkI pkR k3 #i. (AcceptR2( pkI, pkR, k3 ) @ #i)"
*/
by sorry

lemma executableI:
  exists-trace "∃ pkI pkR k3 k4 #i. AcceptI( pkI, pkR, k3, k4 ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ pkI pkR k3 k4 #i. (AcceptI( pkI, pkR, k3, k4 ) @ #i)"
*/
by sorry

lemma secretR [reuse]:
  all-traces
  "∀ pkI pkR k4 #i #j #l.
    (((AcceptR( pkI, pkR, k4 ) @ #i) ∧ (!KU( k4 ) @ #j)) ∧
     (Honnest( pkI, 'Init' ) @ #l)) ⇒
    (∃ #t. (Compromise( pkI, 'Comp' ) @ #t) ∧ (#t < #i))"
/*
guarded formula characterizing all counter-examples:
"∃ pkI pkR k4 #i #j #l.
  (AcceptR( pkI, pkR, k4 ) @ #i) ∧
  (!KU( k4 ) @ #j) ∧
  (Honnest( pkI, 'Init' ) @ #l)
 ∧
  ∀ #t. (Compromise( pkI, 'Comp' ) @ #t) ⇒ ¬(#t < #i)"
*/
by sorry

lemma secretI [reuse]:
  all-traces
  "∀ pkI pkR k3 k4 #i #j #l.
    (((AcceptI( pkI, pkR, k3, k4 ) @ #i) ∧ (!KU( k4 ) @ #j)) ∧
     (Honnest( pkR, 'Resp' ) @ #l)) ⇒
    (∃ #t. (Compromise( pkR, 'Comp' ) @ #t) ∧ (#t < #i))"
/*
guarded formula characterizing all counter-examples:
"∃ pkI pkR k3 k4 #i #j #l.
  (AcceptI( pkI, pkR, k3, k4 ) @ #i) ∧
  (!KU( k4 ) @ #j) ∧
  (Honnest( pkR, 'Resp' ) @ #l)
 ∧
  ∀ #t. (Compromise( pkR, 'Comp' ) @ #t) ⇒ ¬(#t < #i)"
*/
by sorry

lemma honnestauthRI:
  all-traces
  "∀ pkI pkR k4 #i #l.
    ((AcceptR( pkI, pkR, k4 ) @ #i) ∧ (Honnest( pkI, 'Init' ) @ #l)) ⇒
    ((∃ #j k3. (#j < #i) ∧ (AcceptI( pkI, pkR, k3, k4 ) @ #j)) ∨
     (∃ #t. (Compromise( pkI, 'Comp' ) @ #t) ∧ (#t < #i)))"
/*
guarded formula characterizing all counter-examples:
"∃ pkI pkR k4 #i #l.
  (AcceptR( pkI, pkR, k4 ) @ #i) ∧ (Honnest( pkI, 'Init' ) @ #l)
 ∧
  (∀ #j k3. (AcceptI( pkI, pkR, k3, k4 ) @ #j) ⇒ ¬(#j < #i)) ∧
  (∀ #t. (Compromise( pkI, 'Comp' ) @ #t) ⇒ ¬(#t < #i))"
*/
by sorry

lemma honnestauthIR:
  all-traces
  "∀ pkI pkR k3 k4 #i #l.
    ((AcceptI( pkI, pkR, k3, k4 ) @ #i) ∧ (Honnest( pkR, 'Resp' ) @ #l)) ⇒
    ((∃ #j. (#j < #i) ∧ (DerivedR( pkR, k3 ) @ #j)) ∨
     (∃ #t. (Compromise( pkR, 'Comp' ) @ #t) ∧ (#t < #i)))"
/*
guarded formula characterizing all counter-examples:
"∃ pkI pkR k3 k4 #i #l.
  (AcceptI( pkI, pkR, k3, k4 ) @ #i) ∧ (Honnest( pkR, 'Resp' ) @ #l)
 ∧
  (∀ #j. (DerivedR( pkR, k3 ) @ #j) ⇒ ¬(#j < #i)) ∧
  (∀ #t. (Compromise( pkR, 'Comp' ) @ #t) ⇒ ¬(#t < #i))"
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

// process: new ~skR.1:skey;
rule (modulo E) newskRskey_0_1[color=#ffffff,
                               issapicrule, role='Process']:
   [ State_1( ), Fr( ~skR.1 ) ] --> [ State_11( ~skR.1 ) ]

// process: new ~skI.1:skey;
rule (modulo E) newskIskey_0_11[color=#ffffff, issapicrule, role='Process']:
   [ State_11( ~skR.1 ), Fr( ~skI.1 ) ] --> [ State_111( ~skI.1, ~skR.1 ) ]

// process: new ~kI.1;
rule (modulo E) newkI_0_111[color=#ffffff,
                            issapicrule, role='Process']:
   [ State_111( ~skI.1, ~skR.1 ), Fr( ~kI.1 ) ]
  -->
   [ State_1111( ~kI.1, ~skI.1, ~skR.1 ) ]

// process: new ~kR.1;
rule (modulo E) newkR_0_1111[color=#ffffff,
                             issapicrule, role='Process']:
   [ State_1111( ~kI.1, ~skI.1, ~skR.1 ), Fr( ~kR.1 ) ]
  -->
   [ State_11111( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ) ]

// process: out(<pk(~skR.1:skey), pk(~skI.1:skey), 'g'^~kI.1, 'g'^~kR.1>);
rule (modulo E) outpkskRskeypkskIskeygkIgkR_0_11111[color=#ffffff,
                                                    issapicrule, role='Process']:
   [ State_11111( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ) ]
  -->
   [
   State_111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ),
   Out( <pk(~skR.1), pk(~skI.1), 'g'^~kI.1, 'g'^~kR.1> )
   ]

// process: event Share( ~kI.1 );
rule (modulo E) eventSharekI_0_111111[color=#ffffff, issapicrule, role='Process']:
   [ State_111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ) ]
  --[ Share( ~kI.1 ) ]->
   [ State_1111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ) ]

// process: event Share( ~kR.1 );
rule (modulo E) eventSharekR_0_1111111[color=#ffffff, issapicrule, role='Process']:
   [ State_1111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ) ]
  --[ Share( ~kR.1 ) ]->
   [ State_11111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ) ]

// process: event Honnest( pk(~skR.1:skey), 'Resp' );
rule (modulo E) eventHonnestpkskRskeyResp_0_11111111[color=#ffffff,
                                                     issapicrule, role='Process']:
   [ State_11111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ) ]
  --[ Honnest( pk(~skR.1), 'Resp' ) ]->
   [ State_111111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ) ]

// process: event Honnest( pk(~skI.1:skey), 'Init' );
rule (modulo E) eventHonnestpkskIskeyInit_0_111111111[color=#ffffff,
                                                      issapicrule, role='Process']:
   [ State_111111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ) ]
  --[ Honnest( pk(~skI.1), 'Init' ) ]->
   [ State_1111111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ) ]

// process: event HonnestDH( 'g'^~kR.1, 'Resp' );
rule (modulo E) eventHonnestDHgkRResp_0_1111111111[color=#ffffff,
                                                   issapicrule, role='Process']:
   [ State_1111111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ) ]
  --[ HonnestDH( 'g'^~kR.1, 'Resp' ) ]->
   [ State_11111111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ) ]

// process: event HonnestDH( 'g'^~kI.1, 'Init' );
rule (modulo E) eventHonnestDHgkIInit_0_11111111111[color=#ffffff,
                                                    issapicrule, role='Process']:
   [ State_11111111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ) ]
  --[ HonnestDH( 'g'^~kI.1, 'Init' ) ]->
   [ State_111111111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ) ]

// process: !
rule (modulo E) p_0_111111111111[color=#ffffff, issapicrule,
                                 role='Process']:
   [ State_111111111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ) ]
  -->
   [ !Semistate_1111111111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ) ]

// process: !
rule (modulo E) p_1_111111111111[color=#ffffff, issapicrule,
                                 role='Process']:
   [ !Semistate_1111111111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ) ]
  -->
   [ State_1111111111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ) ]

// process: |
rule (modulo E) p_0_1111111111111[color=#ffffff,
                                  issapicrule, role='Process']:
   [ State_1111111111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ) ]
  -->
   [
   State_11111111111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ),
   State_11111111111112( ~kI.1, ~kR.1, ~skI.1, ~skR.1 )
   ]

// process: |
rule (modulo E) p_0_11111111111111[color=#ffffff,
                                   issapicrule, role='Process']:
   [ State_11111111111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ) ]
  -->
   [
   State_111111111111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ),
   State_111111111111112( ~kI.1, ~kR.1, ~skI.1, ~skR.1 )
   ]

// process: |
rule (modulo E) p_0_111111111111111[color=#ffffff,
                                    issapicrule, role='Process']:
   [ State_111111111111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ) ]
  -->
   [
   State_1111111111111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ),
   State_1111111111111112( ~kI.1, ~kR.1, ~skI.1, ~skR.1 )
   ]

// process: |
rule (modulo E) p_0_1111111111111111[color=#ffffff,
                                     issapicrule, role='Process']:
   [ State_1111111111111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ) ]
  -->
   [
   State_11111111111111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ),
   State_11111111111111112( ~kI.1, ~kR.1, ~skI.1, ~skR.1 )
   ]

// process: |
rule (modulo E) p_0_11111111111111111[color=#ffffff,
                                      issapicrule, role='Process']:
   [ State_11111111111111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ) ]
  -->
   [
   State_111111111111111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ),
   State_111111111111111112( ~kI.1, ~kR.1, ~skI.1, ~skR.1 )
   ]

// process: |
rule (modulo E) p_0_111111111111111111[color=#ffffff,
                                       issapicrule, role='Process']:
   [ State_111111111111111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ) ]
  -->
   [
   State_1111111111111111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ),
   State_1111111111111111112( ~kI.1, ~kR.1, ~skI.1, ~skR.1 )
   ]

// process: I2(~skI.1:skey);
rule (modulo E) IskIskey_0_1111111111111111111[color=#ffffff, issapicrule, role='Process']:
   [ State_1111111111111111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ) ]
  -->
   [ State_11111111111111111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ) ]

// process: new ~x2.1;
rule (modulo E) newx_0_11111111111111111111[color=#774080, issapicrule, role='I2']:
   [ State_11111111111111111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ), Fr( ~x2.1 )
   ]
  -->
   [ State_111111111111111111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~x2.1 ) ]

// process: event Share( ~x2.1 );
rule (modulo E) eventSharex_0_111111111111111111111[color=#774080, issapicrule, role='I2']:
   [ State_111111111111111111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~x2.1 ) ]
  --[ Share( ~x2.1 ) ]->
   [ State_1111111111111111111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~x2.1 ) ]

// process: out(<'m2', 'g'^~x2.1, 'C_I', 'AD'>);
rule (modulo E) outmgxCIAD_0_1111111111111111111111[color=#774080,
                                                    issapicrule, role='I2']:
   [ State_1111111111111111111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~x2.1 ) ]
  -->
   [
   State_11111111111111111111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~x2.1 ),
   Out( <'m2', 'g'^~x2.1, 'C_I', 'AD'> )
   ]

// process: in(<'C_I', gY.1, rC_R.1, cypher_2.1>);
rule (modulo E) inCIgYrCRcypher_0_11111111111111111111111[color=#774080,
                                                          issapicrule, role='I2']:
   [
   State_11111111111111111111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~x2.1 ),
   In( <'C_I', gY.1, rC_R.1, cypher_2.1> )
   ]
  -->
   [
   State_111111111111111111111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~x2.1,
                                   cypher_2.1, gY.1, rC_R.1
   )
   ]

// process: let plaintext_2.1=sdec(cypher_2.1, hkdfexpand(hkdfextract('null', gY.1^~x2.1), <hash(<'m2', 'g'^~x2.1, 'C_I', 'AD', 'C_I', gY.1, rC_R.1>), 'TagK_2e'>))
rule (modulo E) letplaintextsdeccypherhkdfexpandhkdfextractnullgYxhashmgxCIADCIgYrCRTagKe_0_111111111111111111111111[color=#774080,
                                                                                                                     issapicrule,
                                                                                                                     role='I2']:
   [
   State_111111111111111111111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~x2.1,
                                   cypher_2.1, gY.1, rC_R.1
   )
   ]
  -->
   [
   Let_1111111111111111111111111( <cypher_2.1, 
                                   hkdfexpand(hkdfextract('null', gY.1^~x2.1),
                                              <hash(<'m2', 'g'^~x2.1, 'C_I', 'AD', 'C_I', gY.1, rC_R.1>), 
                                               'TagK_2e'>)
                                  >,
                                  ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~x2.1, cypher_2.1, gY.1, rC_R.1
   )
   ]

// process: let plaintext_2.1=sdec(cypher_2.1, hkdfexpand(hkdfextract('null', gY.1^~x2.1), <hash(<'m2', 'g'^~x2.1, 'C_I', 'AD', 'C_I', gY.1, rC_R.1>), 'TagK_2e'>))
rule (modulo E) letplaintextsdeccypherhkdfexpandhkdfextractnullgYxhashmgxCIADCIgYrCRTagKe_1_111111111111111111111111[color=#774080,
                                                                                                                     no_derivcheck,
                                                                                                                     issapicrule,
                                                                                                                     role='I2']:
   [
   Let_1111111111111111111111111( <senc(x.5, x.6), x.6>, ~kI.1, ~kR.1,
                                  ~skI.1, ~skR.1, ~x2.1, cypher_2.1, gY.1, rC_R.1
   )
   ]
  -->
   [
   Let_11111111111111111111111101( x.5, ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~x2.1,
                                   cypher_2.1, gY.1, rC_R.1
   )
   ]

// process: let plaintext_2.1=sdec(cypher_2.1, hkdfexpand(hkdfextract('null', gY.1^~x2.1), <hash(<'m2', 'g'^~x2.1, 'C_I', 'AD', 'C_I', gY.1, rC_R.1>), 'TagK_2e'>))
rule (modulo E) letplaintextsdeccypherhkdfexpandhkdfextractnullgYxhashmgxCIADCIgYrCRTagKe_2_111111111111111111111111[color=#774080,
                                                                                                                     issapicrule,
                                                                                                                     role='I2']:
   [
   Let_11111111111111111111111101( plaintext_2.1, ~kI.1, ~kR.1, ~skI.1,
                                   ~skR.1, ~x2.1, cypher_2.1, gY.1, rC_R.1
   )
   ]
  -->
   [
   State_1111111111111111111111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~x2.1,
                                    cypher_2.1, gY.1, plaintext_2.1, rC_R.1
   )
   ]

// process: let <pkR.1, signed.1, rAD_2.1>=plaintext_2.1
rule (modulo E) letpkRsignedrADplaintext_0_1111111111111111111111111[color=#774080,
                                                                     issapicrule, role='I2']:
   [
   State_1111111111111111111111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~x2.1,
                                    cypher_2.1, gY.1, plaintext_2.1, rC_R.1
   )
   ]
  -->
   [
   Let_11111111111111111111111111( plaintext_2.1, ~kI.1, ~kR.1, ~skI.1,
                                   ~skR.1, ~x2.1, cypher_2.1, gY.1, plaintext_2.1, rC_R.1
   )
   ]

// process: let <pkR.1, signed.1, rAD_2.1>=plaintext_2.1
rule (modulo E) letpkRsignedrADplaintext_1_1111111111111111111111111[color=#774080,
                                                                     issapicrule, role='I2']:
   [
   Let_11111111111111111111111111( <pkR.1, signed.1, rAD_2.1>, ~kI.1, ~kR.1,
                                   ~skI.1, ~skR.1, ~x2.1, cypher_2.1, gY.1, plaintext_2.1, rC_R.1
   )
   ]
  -->
   [
   State_11111111111111111111111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~x2.1,
                                     cypher_2.1, gY.1, pkR.1, plaintext_2.1, rAD_2.1, rC_R.1, signed.1
   )
   ]

// process: if verify(signed.1, <pkR.1, hash(<'m2', 'g'^~x2.1, 'C_I', 'AD', 'C_I', gY.1, rC_R.1>), rAD_2.1, senc(<hash(<'m2', 'g'^~x2.1, 'C_I', 'AD', 'C_I', gY.1, rC_R.1>), pkR.1, rAD_2.1>, hkdfexpand(hkdfextract('null', gY.1^~x2.1), <hash(<'m2', 'g'^~x2.1, 'C_I', 'AD', 'C_I', gY.1, rC_R.1>), 'TagK_2m'>)) >, pkR.1)=true
rule (modulo E) ifverifysignedpkRhashmgxCIADCIgYrCRrADsenchashmgxCIADCIgYrCRpkRrADhkdfexpandhkdfextractnullgYxhashmgxCIADCIgYrCRTagKmpkRtrue_0_11111111111111111111111111[color=#774080,
                                                                                                                                                                          issapicrule,
                                                                                                                                                                          role='I2']:
   [
   State_11111111111111111111111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~x2.1,
                                     cypher_2.1, gY.1, pkR.1, plaintext_2.1, rAD_2.1, rC_R.1, signed.1
   )
   ]
  --[
  Pred_Eq( verify(signed.1,
                  <pkR.1, hash(<'m2', 'g'^~x2.1, 'C_I', 'AD', 'C_I', gY.1, rC_R.1>), 
                   rAD_2.1, 
                   senc(<hash(<'m2', 'g'^~x2.1, 'C_I', 'AD', 'C_I', gY.1, rC_R.1>), pkR.1, 
                         rAD_2.1>,
                        hkdfexpand(hkdfextract('null', gY.1^~x2.1),
                                   <hash(<'m2', 'g'^~x2.1, 'C_I', 'AD', 'C_I', gY.1, rC_R.1>), 'TagK_2m'>))
                  >,
                  pkR.1),
           true
  )
  ]->
   [
   State_111111111111111111111111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~x2.1,
                                      cypher_2.1, gY.1, pkR.1, plaintext_2.1, rAD_2.1, rC_R.1, signed.1
   )
   ]

// process: if verify(signed.1, <pkR.1, hash(<'m2', 'g'^~x2.1, 'C_I', 'AD', 'C_I', gY.1, rC_R.1>), rAD_2.1, senc(<hash(<'m2', 'g'^~x2.1, 'C_I', 'AD', 'C_I', gY.1, rC_R.1>), pkR.1, rAD_2.1>, hkdfexpand(hkdfextract('null', gY.1^~x2.1), <hash(<'m2', 'g'^~x2.1, 'C_I', 'AD', 'C_I', gY.1, rC_R.1>), 'TagK_2m'>)) >, pkR.1)=true
rule (modulo E) ifverifysignedpkRhashmgxCIADCIgYrCRrADsenchashmgxCIADCIgYrCRpkRrADhkdfexpandhkdfextractnullgYxhashmgxCIADCIgYrCRTagKmpkRtrue_1_11111111111111111111111111[color=#774080,
                                                                                                                                                                          issapicrule,
                                                                                                                                                                          role='I2']:
   [
   State_11111111111111111111111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~x2.1,
                                     cypher_2.1, gY.1, pkR.1, plaintext_2.1, rAD_2.1, rC_R.1, signed.1
   )
   ]
  --[
  Pred_Not_Eq( verify(signed.1,
                      <pkR.1, hash(<'m2', 'g'^~x2.1, 'C_I', 'AD', 'C_I', gY.1, rC_R.1>), 
                       rAD_2.1, 
                       senc(<hash(<'m2', 'g'^~x2.1, 'C_I', 'AD', 'C_I', gY.1, rC_R.1>), pkR.1, 
                             rAD_2.1>,
                            hkdfexpand(hkdfextract('null', gY.1^~x2.1),
                                       <hash(<'m2', 'g'^~x2.1, 'C_I', 'AD', 'C_I', gY.1, rC_R.1>), 'TagK_2m'
                                       >))
                      >,
                      pkR.1),
               true
  )
  ]->
   [
   State_111111111111111111111111112( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~x2.1,
                                      cypher_2.1, gY.1, pkR.1, plaintext_2.1, rAD_2.1, rC_R.1, signed.1
   )
   ]

// process: event AcceptI( pk(~skI.1:skey), pkR.1, hkdfextract('null', gY.1^~x2.1), hkdfextract('null', gY.1^~x2.1) );
rule (modulo E) eventAcceptIpkskIskeypkRhkdfextractnullgYxhkdfextractnullgYx_0_111111111111111111111111111[color=#774080,
                                                                                                           issapicrule,
                                                                                                           role='I2']:
   [
   State_111111111111111111111111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~x2.1,
                                      cypher_2.1, gY.1, pkR.1, plaintext_2.1, rAD_2.1, rC_R.1, signed.1
   )
   ]
  --[
  AcceptI( pk(~skI.1), pkR.1, hkdfextract('null', gY.1^~x2.1),
           hkdfextract('null', gY.1^~x2.1)
  )
  ]->
   [
   State_1111111111111111111111111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~x2.1,
                                       cypher_2.1, gY.1, pkR.1, plaintext_2.1, rAD_2.1, rC_R.1, signed.1
   )
   ]

// process: out(<rC_R.1, senc(<pk(~skI.1:skey), sign(<pk(~skI.1:skey), hash(<hash(<'m2', 'g'^~x2.1, 'C_I', 'AD', 'C_I', gY.1, rC_R.1>), cypher_2.1, rC_R.1>), 'AD_3', senc(< hash(<hash(<'m2', 'g'^~x2.1, 'C_I', 'AD', 'C_I', gY.1, rC_R.1>), cypher_2.1, rC_R.1>), pk(~skI.1:skey), 'AD_3'>, hkdfexpand(hkdfextract('null', gY.1^~x2.1), < hash(<hash(<'m2', 'g'^~x2.1, 'C_I', 'AD', 'C_I', gY.1, rC_R.1>), cypher_2.1, rC_R.1>), 'TagK_3m'>)) >, ~skI.1:skey), 'AD_3'>, hkdfexpand(hkdfextract('null', gY.1^~x2.1), < hash(<hash(<'m2', 'g'^~x2.1, 'C_I', 'AD', 'C_I', gY.1, rC_R.1>), cypher_2.1, rC_R.1>), 'TagK_3ae'>)), 'AD_3'>);
rule (modulo E) outrCRsencpkskIskeysignpkskIskeyhashhashmgxCIADCIgYrCRcypherrCRADsenchashhashmgxCIADCIgYrCRcypherrCRpkskIskeyADhkdfexpandhkdfextractnullgYxhashhashmgxCIADCIgYrCRcypherrCRTagKmskIskeyADhkdfexpandhkdfextractnullgYxhashhashmgxCIADCIgYrCRcypherrCRTagKaeAD_0_1111111111111111111111111111[color=#774080,
                                                                                                                                                                                                                                                                                                           issapicrule,
                                                                                                                                                                                                                                                                                                           role='I2']:
   [
   State_1111111111111111111111111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~x2.1,
                                       cypher_2.1, gY.1, pkR.1, plaintext_2.1, rAD_2.1, rC_R.1, signed.1
   )
   ]
  -->
   [
   State_11111111111111111111111111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~x2.1,
                                        cypher_2.1, gY.1, pkR.1, plaintext_2.1, rAD_2.1, rC_R.1, signed.1
   ),
   Out( <rC_R.1, 
         senc(<pk(~skI.1), 
               sign(<pk(~skI.1), 
                     hash(<hash(<'m2', 'g'^~x2.1, 'C_I', 'AD', 'C_I', gY.1, rC_R.1>), 
                           cypher_2.1, rC_R.1>), 
                     'AD_3', 
                     senc(<
                           hash(<hash(<'m2', 'g'^~x2.1, 'C_I', 'AD', 'C_I', gY.1, rC_R.1>), 
                                 cypher_2.1, rC_R.1>), 
                           pk(~skI.1), 'AD_3'>,
                          hkdfexpand(hkdfextract('null', gY.1^~x2.1),
                                     <
                                      hash(<hash(<'m2', 'g'^~x2.1, 'C_I', 'AD', 'C_I', gY.1, rC_R.1>), 
                                            cypher_2.1, rC_R.1>), 
                                      'TagK_3m'>))
                    >,
                    ~skI.1), 
               'AD_3'>,
              hkdfexpand(hkdfextract('null', gY.1^~x2.1),
                         <
                          hash(<hash(<'m2', 'g'^~x2.1, 'C_I', 'AD', 'C_I', gY.1, rC_R.1>), 
                                cypher_2.1, rC_R.1>), 
                          'TagK_3ae'>)), 
         'AD_3'>
   )
   ]

// process: 0
rule (modulo E) p_0_11111111111111111111111111111[color=#774080, issapicrule, role='I2']:
   [
   State_11111111111111111111111111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~x2.1,
                                        cypher_2.1, gY.1, pkR.1, plaintext_2.1, rAD_2.1, rC_R.1, signed.1
   )
   ]
  -->
   [ ]

// process: 0
rule (modulo E) p_0_111111111111111111111111112[color=#774080, issapicrule, role='I2']:
   [
   State_111111111111111111111111112( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~x2.1,
                                      cypher_2.1, gY.1, pkR.1, plaintext_2.1, rAD_2.1, rC_R.1, signed.1
   )
   ]
  -->
   [ ]

// process: I1(~kI.1);
rule (modulo E) IkI_0_1111111111111111112[color=#ffffff, issapicrule, role='Process']:
   [ State_1111111111111111112( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ) ]
  -->
   [ State_11111111111111111121( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ) ]

// process: new ~x1.1;
rule (modulo E) newx_0_11111111111111111121[color=#4e4080, issapicrule, role='I1']:
   [ State_11111111111111111121( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ), Fr( ~x1.1 )
   ]
  -->
   [ State_111111111111111111211( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~x1.1 ) ]

// process: event Share( ~x1.1 );
rule (modulo E) eventSharex_0_111111111111111111211[color=#4e4080, issapicrule, role='I1']:
   [ State_111111111111111111211( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~x1.1 ) ]
  --[ Share( ~x1.1 ) ]->
   [ State_1111111111111111112111( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~x1.1 ) ]

// process: out(<'m1', 'g'^~x1.1, 'C_I', 'AD'>);
rule (modulo E) outmgxCIAD_0_1111111111111111112111[color=#4e4080,
                                                    issapicrule, role='I1']:
   [ State_1111111111111111112111( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~x1.1 ) ]
  -->
   [
   State_11111111111111111121111( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~x1.1 ),
   Out( <'m1', 'g'^~x1.1, 'C_I', 'AD'> )
   ]

// process: in(<'C_I', gY.2, rC_R.2, cypher_2.2>);
rule (modulo E) inCIgYrCRcypher_0_11111111111111111121111[color=#4e4080,
                                                          issapicrule, role='I1']:
   [
   State_11111111111111111121111( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~x1.1 ),
   In( <'C_I', gY.2, rC_R.2, cypher_2.2> )
   ]
  -->
   [
   State_111111111111111111211111( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~x1.1,
                                   cypher_2.2, gY.2, rC_R.2
   )
   ]

// process: let plaintext_2.2=sdec(cypher_2.2, hkdfexpand(hkdfextract('null', gY.2^~x1.1), <hash(<'m1', 'g'^~x1.1, 'C_I', 'AD', 'C_I', gY.2, rC_R.2>), 'TagK_2e'>))
rule (modulo E) letplaintextsdeccypherhkdfexpandhkdfextractnullgYxhashmgxCIADCIgYrCRTagKe_0_111111111111111111211111[color=#4e4080,
                                                                                                                     issapicrule,
                                                                                                                     role='I1']:
   [
   State_111111111111111111211111( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~x1.1,
                                   cypher_2.2, gY.2, rC_R.2
   )
   ]
  -->
   [
   Let_1111111111111111112111111( <cypher_2.2, 
                                   hkdfexpand(hkdfextract('null', gY.2^~x1.1),
                                              <hash(<'m1', 'g'^~x1.1, 'C_I', 'AD', 'C_I', gY.2, rC_R.2>), 
                                               'TagK_2e'>)
                                  >,
                                  ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~x1.1, cypher_2.2, gY.2, rC_R.2
   )
   ]

// process: let plaintext_2.2=sdec(cypher_2.2, hkdfexpand(hkdfextract('null', gY.2^~x1.1), <hash(<'m1', 'g'^~x1.1, 'C_I', 'AD', 'C_I', gY.2, rC_R.2>), 'TagK_2e'>))
rule (modulo E) letplaintextsdeccypherhkdfexpandhkdfextractnullgYxhashmgxCIADCIgYrCRTagKe_1_111111111111111111211111[color=#4e4080,
                                                                                                                     no_derivcheck,
                                                                                                                     issapicrule,
                                                                                                                     role='I1']:
   [
   Let_1111111111111111112111111( <senc(x.5, x.6), x.6>, ~kI.1, ~kR.1,
                                  ~skI.1, ~skR.1, ~x1.1, cypher_2.2, gY.2, rC_R.2
   )
   ]
  -->
   [
   Let_11111111111111111121111101( x.5, ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~x1.1,
                                   cypher_2.2, gY.2, rC_R.2
   )
   ]

// process: let plaintext_2.2=sdec(cypher_2.2, hkdfexpand(hkdfextract('null', gY.2^~x1.1), <hash(<'m1', 'g'^~x1.1, 'C_I', 'AD', 'C_I', gY.2, rC_R.2>), 'TagK_2e'>))
rule (modulo E) letplaintextsdeccypherhkdfexpandhkdfextractnullgYxhashmgxCIADCIgYrCRTagKe_2_111111111111111111211111[color=#4e4080,
                                                                                                                     issapicrule,
                                                                                                                     role='I1']:
   [
   Let_11111111111111111121111101( plaintext_2.2, ~kI.1, ~kR.1, ~skI.1,
                                   ~skR.1, ~x1.1, cypher_2.2, gY.2, rC_R.2
   )
   ]
  -->
   [
   State_1111111111111111112111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~x1.1,
                                    cypher_2.2, gY.2, plaintext_2.2, rC_R.2
   )
   ]

// process: let <gR.1, mac.1, rAD_2.2>=plaintext_2.2
rule (modulo E) letgRmacrADplaintext_0_1111111111111111112111111[color=#4e4080,
                                                                 issapicrule, role='I1']:
   [
   State_1111111111111111112111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~x1.1,
                                    cypher_2.2, gY.2, plaintext_2.2, rC_R.2
   )
   ]
  -->
   [
   Let_11111111111111111121111111( plaintext_2.2, ~kI.1, ~kR.1, ~skI.1,
                                   ~skR.1, ~x1.1, cypher_2.2, gY.2, plaintext_2.2, rC_R.2
   )
   ]

// process: let <gR.1, mac.1, rAD_2.2>=plaintext_2.2
rule (modulo E) letgRmacrADplaintext_1_1111111111111111112111111[color=#4e4080,
                                                                 issapicrule, role='I1']:
   [
   Let_11111111111111111121111111( <gR.1, mac.1, rAD_2.2>, ~kI.1, ~kR.1,
                                   ~skI.1, ~skR.1, ~x1.1, cypher_2.2, gY.2, plaintext_2.2, rC_R.2
   )
   ]
  -->
   [
   State_11111111111111111121111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~x1.1,
                                     gR.1, mac.1, cypher_2.2, gY.2, plaintext_2.2, rAD_2.2, rC_R.2
   )
   ]

// process: if senc(<hash(<'m1', 'g'^~x1.1, 'C_I', 'AD', 'C_I', gY.2, rC_R.2>), gR.1, rAD_2.2>, hkdfexpand(hkdfextract(hkdfextract('null', gY.2^~x1.1), gR.1^~x1.1), <hash(<'m1', 'g'^~x1.1, 'C_I', 'AD', 'C_I', gY.2, rC_R.2>), 'TagK_2m'>))=mac.1
rule (modulo E) ifsenchashmgxCIADCIgYrCRgRrADhkdfexpandhkdfextracthkdfextractnullgYxgRxhashmgxCIADCIgYrCRTagKmmac_0_11111111111111111121111111[color=#4e4080,
                                                                                                                                               issapicrule,
                                                                                                                                               role='I1']:
   [
   State_11111111111111111121111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~x1.1,
                                     gR.1, mac.1, cypher_2.2, gY.2, plaintext_2.2, rAD_2.2, rC_R.2
   )
   ]
  --[
  Pred_Eq( senc(<
                 hash(<'m1', 'g'^~x1.1, 'C_I', 'AD', 'C_I', gY.2, rC_R.2>), gR.1, rAD_2.2
                >,
                hkdfexpand(hkdfextract(hkdfextract('null', gY.2^~x1.1), gR.1^~x1.1),
                           <hash(<'m1', 'g'^~x1.1, 'C_I', 'AD', 'C_I', gY.2, rC_R.2>), 'TagK_2m'>)),
           mac.1
  )
  ]->
   [
   State_111111111111111111211111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~x1.1,
                                      gR.1, mac.1, cypher_2.2, gY.2, plaintext_2.2, rAD_2.2, rC_R.2
   )
   ]

// process: if senc(<hash(<'m1', 'g'^~x1.1, 'C_I', 'AD', 'C_I', gY.2, rC_R.2>), gR.1, rAD_2.2>, hkdfexpand(hkdfextract(hkdfextract('null', gY.2^~x1.1), gR.1^~x1.1), <hash(<'m1', 'g'^~x1.1, 'C_I', 'AD', 'C_I', gY.2, rC_R.2>), 'TagK_2m'>))=mac.1
rule (modulo E) ifsenchashmgxCIADCIgYrCRgRrADhkdfexpandhkdfextracthkdfextractnullgYxgRxhashmgxCIADCIgYrCRTagKmmac_1_11111111111111111121111111[color=#4e4080,
                                                                                                                                               issapicrule,
                                                                                                                                               role='I1']:
   [
   State_11111111111111111121111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~x1.1,
                                     gR.1, mac.1, cypher_2.2, gY.2, plaintext_2.2, rAD_2.2, rC_R.2
   )
   ]
  --[
  Pred_Not_Eq( senc(<
                     hash(<'m1', 'g'^~x1.1, 'C_I', 'AD', 'C_I', gY.2, rC_R.2>), gR.1, rAD_2.2
                    >,
                    hkdfexpand(hkdfextract(hkdfextract('null', gY.2^~x1.1), gR.1^~x1.1),
                               <hash(<'m1', 'g'^~x1.1, 'C_I', 'AD', 'C_I', gY.2, rC_R.2>), 'TagK_2m'>)),
               mac.1
  )
  ]->
   [
   State_111111111111111111211111112( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~x1.1,
                                      gR.1, mac.1, cypher_2.2, gY.2, plaintext_2.2, rAD_2.2, rC_R.2
   )
   ]

// process: event AcceptI( 'g'^~kI.1, gR.1, hkdfextract(hkdfextract('null', gY.2^~x1.1), gR.1^~x1.1), hkdfextract(hkdfextract(hkdfextract('null', gY.2^~x1.1), gR.1^~x1.1), gY.2^~kI.1) );
rule (modulo E) eventAcceptIgkIgRhkdfextracthkdfextractnullgYxgRxhkdfextracthkdfextracthkdfextractnullgYxgRxgYkI_0_111111111111111111211111111[color=#4e4080,
                                                                                                                                               issapicrule,
                                                                                                                                               role='I1']:
   [
   State_111111111111111111211111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~x1.1,
                                      gR.1, mac.1, cypher_2.2, gY.2, plaintext_2.2, rAD_2.2, rC_R.2
   )
   ]
  --[
  AcceptI( 'g'^~kI.1, gR.1,
           hkdfextract(hkdfextract('null', gY.2^~x1.1), gR.1^~x1.1),
           hkdfextract(hkdfextract(hkdfextract('null', gY.2^~x1.1), gR.1^~x1.1),
                       gY.2^~kI.1)
  )
  ]->
   [
   State_1111111111111111112111111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~x1.1,
                                       gR.1, mac.1, cypher_2.2, gY.2, plaintext_2.2, rAD_2.2, rC_R.2
   )
   ]

// process: out(<rC_R.2, senc(<'g'^~kI.1, senc(< hash(<hash(<'m1', 'g'^~x1.1, 'C_I', 'AD', 'C_I', gY.2, rC_R.2>), cypher_2.2, rC_R.2>), 'g'^~kI.1, 'AD_3'>, hkdfexpand(hkdfextract(hkdfextract(hkdfextract('null', gY.2^~x1.1), gR.1^~x1.1), gY.2^~kI.1), < hash(<hash(<'m1', 'g'^~x1.1, 'C_I', 'AD', 'C_I', gY.2, rC_R.2>), cypher_2.2, rC_R.2>), 'TagK_3m'>)), 'AD_3'>, hkdfexpand(hkdfextract(hkdfextract('null', gY.2^~x1.1), gR.1^~x1.1), < hash(<hash(<'m1', 'g'^~x1.1, 'C_I', 'AD', 'C_I', gY.2, rC_R.2>), cypher_2.2, rC_R.2>), 'TagK_3ae'>)), 'AD_3'>);
rule (modulo E) outrCRsencgkIsenchashhashmgxCIADCIgYrCRcypherrCRgkIADhkdfexpandhkdfextracthkdfextracthkdfextractnullgYxgRxgYkIhashhashmgxCIADCIgYrCRcypherrCRTagKmADhkdfexpandhkdfextracthkdfextractnullgYxgRxhashhashmgxCIADCIgYrCRcypherrCRTagKaeAD_0_1111111111111111112111111111[color=#4e4080,
                                                                                                                                                                                                                                                                                     issapicrule,
                                                                                                                                                                                                                                                                                     role='I1']:
   [
   State_1111111111111111112111111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~x1.1,
                                       gR.1, mac.1, cypher_2.2, gY.2, plaintext_2.2, rAD_2.2, rC_R.2
   )
   ]
  -->
   [
   State_11111111111111111121111111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~x1.1,
                                        gR.1, mac.1, cypher_2.2, gY.2, plaintext_2.2, rAD_2.2, rC_R.2
   ),
   Out( <rC_R.2, 
         senc(<'g'^~kI.1, 
               senc(<
                     hash(<hash(<'m1', 'g'^~x1.1, 'C_I', 'AD', 'C_I', gY.2, rC_R.2>), 
                           cypher_2.2, rC_R.2>), 
                     'g'^~kI.1, 'AD_3'>,
                    hkdfexpand(hkdfextract(hkdfextract(hkdfextract('null', gY.2^~x1.1),
                                                       gR.1^~x1.1),
                                           gY.2^~kI.1),
                               <
                                hash(<hash(<'m1', 'g'^~x1.1, 'C_I', 'AD', 'C_I', gY.2, rC_R.2>), 
                                      cypher_2.2, rC_R.2>), 
                                'TagK_3m'>)), 
               'AD_3'>,
              hkdfexpand(hkdfextract(hkdfextract('null', gY.2^~x1.1), gR.1^~x1.1),
                         <
                          hash(<hash(<'m1', 'g'^~x1.1, 'C_I', 'AD', 'C_I', gY.2, rC_R.2>), 
                                cypher_2.2, rC_R.2>), 
                          'TagK_3ae'>)), 
         'AD_3'>
   )
   ]

// process: 0
rule (modulo E) p_0_11111111111111111121111111111[color=#4e4080, issapicrule, role='I1']:
   [
   State_11111111111111111121111111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~x1.1,
                                        gR.1, mac.1, cypher_2.2, gY.2, plaintext_2.2, rAD_2.2, rC_R.2
   )
   ]
  -->
   [ ]

// process: 0
rule (modulo E) p_0_111111111111111111211111112[color=#4e4080, issapicrule, role='I1']:
   [
   State_111111111111111111211111112( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~x1.1,
                                      gR.1, mac.1, cypher_2.2, gY.2, plaintext_2.2, rAD_2.2, rC_R.2
   )
   ]
  -->
   [ ]

// process: R(~skR.1:skey, ~kR.1);
rule (modulo E) RskRskeykR_0_111111111111111112[color=#ffffff, issapicrule,
                                                role='Process']:
   [ State_111111111111111112( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ) ]
  -->
   [ State_1111111111111111121( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ) ]

// process: in(<mcorr.1, gX.3, rC_I.1, rAD.1>);
rule (modulo E) inmcorrgXrCIrAD_0_1111111111111111121[color=#408073,
                                                      issapicrule, role='R']:
   [
   State_1111111111111111121( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ),
   In( <mcorr.1, gX.3, rC_I.1, rAD.1> )
   ]
  -->
   [
   State_11111111111111111211( ~kI.1, ~kR.1, ~skI.1, ~skR.1, mcorr.1, rAD.1,
                               rC_I.1, gX.3
   )
   ]

// process: new ~y.1;
rule (modulo E) newy_0_11111111111111111211[color=#408073, issapicrule, role='R']:
   [
   State_11111111111111111211( ~kI.1, ~kR.1, ~skI.1, ~skR.1, mcorr.1, rAD.1,
                               rC_I.1, gX.3
   ),
   Fr( ~y.1 )
   ]
  -->
   [
   State_111111111111111112111( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~y.1, mcorr.1,
                                rAD.1, rC_I.1, gX.3
   )
   ]

// process: event Share( ~y.1 );
rule (modulo E) eventSharey_0_111111111111111112111[color=#408073, issapicrule, role='R']:
   [
   State_111111111111111112111( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~y.1, mcorr.1,
                                rAD.1, rC_I.1, gX.3
   )
   ]
  --[ Share( ~y.1 ) ]->
   [
   State_1111111111111111121111( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~y.1,
                                 mcorr.1, rAD.1, rC_I.1, gX.3
   )
   ]

// process: if mcorr.1='m1'
rule (modulo E) ifmcorrm_0_1111111111111111121111[color=#408073, issapicrule, role='R']:
   [
   State_1111111111111111121111( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~y.1,
                                 mcorr.1, rAD.1, rC_I.1, gX.3
   )
   ]
  --[ Pred_Eq( mcorr.1, 'm1' ) ]->
   [
   State_11111111111111111211111( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~y.1,
                                  mcorr.1, rAD.1, rC_I.1, gX.3
   )
   ]

// process: if mcorr.1='m1'
rule (modulo E) ifmcorrm_1_1111111111111111121111[color=#408073, issapicrule, role='R']:
   [
   State_1111111111111111121111( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~y.1,
                                 mcorr.1, rAD.1, rC_I.1, gX.3
   )
   ]
  --[ Pred_Not_Eq( mcorr.1, 'm1' ) ]->
   [
   State_11111111111111111211112( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~y.1,
                                  mcorr.1, rAD.1, rC_I.1, gX.3
   )
   ]

// process: event DerivedR( 'g'^~kR.1, hkdfextract(hkdfextract('null', gX.3^~y.1), gX.3^~kR.1) );
rule (modulo E) eventDerivedRgkRhkdfextracthkdfextractnullgXygXkR_0_11111111111111111211111[color=#408073,
                                                                                            issapicrule,
                                                                                            role='R']:
   [
   State_11111111111111111211111( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~y.1,
                                  mcorr.1, rAD.1, rC_I.1, gX.3
   )
   ]
  --[
  DerivedR( 'g'^~kR.1,
            hkdfextract(hkdfextract('null', gX.3^~y.1), gX.3^~kR.1)
  )
  ]->
   [
   State_111111111111111112111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~y.1,
                                   mcorr.1, rAD.1, rC_I.1, gX.3
   )
   ]

// process: out(<rC_I.1, 'g'^~y.1, 'C_R', senc(<'g'^~kR.1, senc(< hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 'g'^~kR.1, 'AD_2'>, hkdfexpand(hkdfextract(hkdfextract('null', gX.3^~y.1), gX.3^~kR.1), <hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 'TagK_2m'>)), 'AD_2'>, hkdfexpand(hkdfextract('null', gX.3^~y.1), <hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 'TagK_2e'>)) >);
rule (modulo E) outrCIgyCRsencgkRsenchashmcorrgXrCIrADrCIgyCRgkRADhkdfexpandhkdfextracthkdfextractnullgXygXkRhashmcorrgXrCIrADrCIgyCRTagKmADhkdfexpandhkdfextractnullgXyhashmcorrgXrCIrADrCIgyCRTagKe_0_111111111111111112111111[color=#408073,
                                                                                                                                                                                                                                 issapicrule,
                                                                                                                                                                                                                                 role='R']:
   [
   State_111111111111111112111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~y.1,
                                   mcorr.1, rAD.1, rC_I.1, gX.3
   )
   ]
  -->
   [
   State_1111111111111111121111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~y.1,
                                    mcorr.1, rAD.1, rC_I.1, gX.3
   ),
   Out( <rC_I.1, 'g'^~y.1, 'C_R', 
         senc(<'g'^~kR.1, 
               senc(<hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 
                     'g'^~kR.1, 'AD_2'>,
                    hkdfexpand(hkdfextract(hkdfextract('null', gX.3^~y.1), gX.3^~kR.1),
                               <hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 'TagK_2m'
                               >)), 
               'AD_2'>,
              hkdfexpand(hkdfextract('null', gX.3^~y.1),
                         <hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 'TagK_2e'
                         >))
        >
   )
   ]

// process: in(<'C_R', cypher_3.1, rAD_3.1>);
rule (modulo E) inCRcypherrAD_0_1111111111111111121111111[color=#408073,
                                                          issapicrule, role='R']:
   [
   State_1111111111111111121111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~y.1,
                                    mcorr.1, rAD.1, rC_I.1, gX.3
   ),
   In( <'C_R', cypher_3.1, rAD_3.1> )
   ]
  -->
   [
   State_11111111111111111211111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~y.1,
                                     cypher_3.1, mcorr.1, rAD.1, rAD_3.1, rC_I.1, gX.3
   )
   ]

// process: let plaintext_3.1=sdec(cypher_3.1, hkdfexpand(hkdfextract(hkdfextract('null', gX.3^~y.1), gX.3^~kR.1), < hash(< hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), senc(<'g'^~kR.1, senc(< hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 'g'^~kR.1, 'AD_2'>, hkdfexpand(hkdfextract(hkdfextract('null', gX.3^~y.1), gX.3^~kR.1), < hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 'TagK_2m'>)), 'AD_2'>, hkdfexpand(hkdfextract('null', gX.3^~y.1), < hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R' >), 'TagK_2e'>)), 'C_R'>), 'TagK_3ae'>))
rule (modulo E) letplaintextsdeccypherhkdfexpandhkdfextracthkdfextractnullgXygXkRhashhashmcorrgXrCIrADrCIgyCRsencgkRsenchashmcorrgXrCIrADrCIgyCRgkRADhkdfexpandhkdfextracthkdfextractnullgXygXkRhashmcorrgXrCIrADrCIgyCRTagKmADhkdfexpandhkdfextractnullgXyhashmcorrgXrCIrADrCIgyCRTagKeCRTagKae_0_11111111111111111211111111[color=#408073,
                                                                                                                                                                                                                                                                                                                              issapicrule,
                                                                                                                                                                                                                                                                                                                              role='R']:
   [
   State_11111111111111111211111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~y.1,
                                     cypher_3.1, mcorr.1, rAD.1, rAD_3.1, rC_I.1, gX.3
   )
   ]
  -->
   [
   Let_111111111111111112111111111( <cypher_3.1, 
                                     hkdfexpand(hkdfextract(hkdfextract('null', gX.3^~y.1), gX.3^~kR.1),
                                                <
                                                 hash(<
                                                       hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 
                                                             'C_R'>), 
                                                       senc(<'g'^~kR.1, 
                                                             senc(<
                                                                   hash(<mcorr.1, gX.3, rC_I.1, rAD.1, 
                                                                         rC_I.1, 'g'^~y.1, 'C_R'>), 
                                                                   'g'^~kR.1, 'AD_2'>,
                                                                  hkdfexpand(hkdfextract(hkdfextract('null',
                                                                                                     gX.3^~y.1),
                                                                                         gX.3^~kR.1),
                                                                             <
                                                                              hash(<mcorr.1, gX.3, rC_I.1, 
                                                                                    rAD.1, rC_I.1, 'g'^~y.1, 
                                                                                    'C_R'>), 
                                                                              'TagK_2m'>)), 
                                                             'AD_2'>,
                                                            hkdfexpand(hkdfextract('null', gX.3^~y.1),
                                                                       <
                                                                        hash(<mcorr.1, gX.3, rC_I.1, rAD.1, 
                                                                              rC_I.1, 'g'^~y.1, 'C_R'>), 
                                                                        'TagK_2e'>)), 
                                                       'C_R'>), 
                                                 'TagK_3ae'>)
                                    >,
                                    ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~y.1, cypher_3.1, mcorr.1, rAD.1, rAD_3.1,
                                    rC_I.1, gX.3
   )
   ]

// process: let plaintext_3.1=sdec(cypher_3.1, hkdfexpand(hkdfextract(hkdfextract('null', gX.3^~y.1), gX.3^~kR.1), < hash(< hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), senc(<'g'^~kR.1, senc(< hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 'g'^~kR.1, 'AD_2'>, hkdfexpand(hkdfextract(hkdfextract('null', gX.3^~y.1), gX.3^~kR.1), < hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 'TagK_2m'>)), 'AD_2'>, hkdfexpand(hkdfextract('null', gX.3^~y.1), < hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R' >), 'TagK_2e'>)), 'C_R'>), 'TagK_3ae'>))
rule (modulo E) letplaintextsdeccypherhkdfexpandhkdfextracthkdfextractnullgXygXkRhashhashmcorrgXrCIrADrCIgyCRsencgkRsenchashmcorrgXrCIrADrCIgyCRgkRADhkdfexpandhkdfextracthkdfextractnullgXygXkRhashmcorrgXrCIrADrCIgyCRTagKmADhkdfexpandhkdfextractnullgXyhashmcorrgXrCIrADrCIgyCRTagKeCRTagKae_1_11111111111111111211111111[color=#408073,
                                                                                                                                                                                                                                                                                                                              no_derivcheck,
                                                                                                                                                                                                                                                                                                                              issapicrule,
                                                                                                                                                                                                                                                                                                                              role='R']:
   [
   Let_111111111111111112111111111( <senc(x.5, x.6), x.6>, ~kI.1, ~kR.1,
                                    ~skI.1, ~skR.1, ~y.1, cypher_3.1, mcorr.1, rAD.1, rAD_3.1, rC_I.1, gX.3
   )
   ]
  -->
   [
   Let_1111111111111111121111111101( x.5, ~kI.1, ~kR.1, ~skI.1, ~skR.1,
                                     ~y.1, cypher_3.1, mcorr.1, rAD.1, rAD_3.1, rC_I.1, gX.3
   )
   ]

// process: let plaintext_3.1=sdec(cypher_3.1, hkdfexpand(hkdfextract(hkdfextract('null', gX.3^~y.1), gX.3^~kR.1), < hash(< hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), senc(<'g'^~kR.1, senc(< hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 'g'^~kR.1, 'AD_2'>, hkdfexpand(hkdfextract(hkdfextract('null', gX.3^~y.1), gX.3^~kR.1), < hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 'TagK_2m'>)), 'AD_2'>, hkdfexpand(hkdfextract('null', gX.3^~y.1), < hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R' >), 'TagK_2e'>)), 'C_R'>), 'TagK_3ae'>))
rule (modulo E) letplaintextsdeccypherhkdfexpandhkdfextracthkdfextractnullgXygXkRhashhashmcorrgXrCIrADrCIgyCRsencgkRsenchashmcorrgXrCIrADrCIgyCRgkRADhkdfexpandhkdfextracthkdfextractnullgXygXkRhashmcorrgXrCIrADrCIgyCRTagKmADhkdfexpandhkdfextractnullgXyhashmcorrgXrCIrADrCIgyCRTagKeCRTagKae_2_11111111111111111211111111[color=#408073,
                                                                                                                                                                                                                                                                                                                              issapicrule,
                                                                                                                                                                                                                                                                                                                              role='R']:
   [
   Let_1111111111111111121111111101( plaintext_3.1, ~kI.1, ~kR.1, ~skI.1,
                                     ~skR.1, ~y.1, cypher_3.1, mcorr.1, rAD.1, rAD_3.1, rC_I.1, gX.3
   )
   ]
  -->
   [
   State_111111111111111112111111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~y.1,
                                      cypher_3.1, mcorr.1, plaintext_3.1, rAD.1, rAD_3.1, rC_I.1, gX.3
   )
   ]

// process: let <gI.2, mac3.1, =rAD_3.1>=plaintext_3.1
rule (modulo E) letgImacrADplaintext_0_111111111111111112111111111[color=#408073,
                                                                   issapicrule, role='R']:
   [
   State_111111111111111112111111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~y.1,
                                      cypher_3.1, mcorr.1, plaintext_3.1, rAD.1, rAD_3.1, rC_I.1, gX.3
   )
   ]
  -->
   [
   Let_1111111111111111121111111111( plaintext_3.1, ~kI.1, ~kR.1, ~skI.1,
                                     ~skR.1, ~y.1, cypher_3.1, mcorr.1, plaintext_3.1, rAD.1, rAD_3.1, rC_I.1,
                                     gX.3
   )
   ]

// process: let <gI.2, mac3.1, =rAD_3.1>=plaintext_3.1
rule (modulo E) letgImacrADplaintext_1_111111111111111112111111111[color=#408073,
                                                                   issapicrule, role='R']:
   [
   Let_1111111111111111121111111111( <gI.2, mac3.1, rAD_3.1>, ~kI.1, ~kR.1,
                                     ~skI.1, ~skR.1, ~y.1, cypher_3.1, mcorr.1, plaintext_3.1, rAD.1, rAD_3.1,
                                     rC_I.1, gX.3
   )
   ]
  -->
   [
   State_1111111111111111121111111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~y.1,
                                       cypher_3.1, mac3.1, mcorr.1, plaintext_3.1, rAD.1, rAD_3.1, rC_I.1,
                                       gI.2, gX.3
   )
   ]

// process: if senc(< hash(< hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), senc(<'g'^~kR.1, senc(< hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 'g'^~kR.1, 'AD_2'>, hkdfexpand(hkdfextract(hkdfextract('null', gX.3^~y.1), gX.3^~kR.1), <hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 'TagK_2m'>)), 'AD_2'>, hkdfexpand(hkdfextract('null', gX.3^~y.1), <hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 'TagK_2e'>)), 'C_R'>), gI.2, rAD_3.1>, hkdfexpand(hkdfextract(hkdfextract(hkdfextract('null', gX.3^~y.1), gX.3^~kR.1), gI.2^~y.1), < hash(< hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), senc(<'g'^~kR.1, senc(< hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 'g'^~kR.1, 'AD_2'>, hkdfexpand(hkdfextract(hkdfextract('null', gX.3^~y.1), gX.3^~kR.1), < hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 'TagK_2m'>)), 'AD_2'>, hkdfexpand(hkdfextract('null', gX.3^~y.1), < hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R' >), 'TagK_2e'>)), 'C_R'>), 'TagK_3m'>))=mac3.1
rule (modulo E) ifsenchashhashmcorrgXrCIrADrCIgyCRsencgkRsenchashmcorrgXrCIrADrCIgyCRgkRADhkdfexpandhkdfextracthkdfextractnullgXygXkRhashmcorrgXrCIrADrCIgyCRTagKmADhkdfexpandhkdfextractnullgXyhashmcorrgXrCIrADrCIgyCRTagKeCRgIrADhkdfexpandhkdfextracthkdfextracthkdfextractnullgXygXkRgIyhashhashmcorrgXrCIrADrCIgyCRsencgkRsenchashmcorrgXrCIrADrCIgyCRgkRADhkdfexpandhkdfextracthkdfextractnullgXygXkRhashmcorrgXrCIrADrCIgyCRTagKmADhkdfexpandhkdfextractnullgXyhashmcorrgXrCIrADrCIgyCRTagKeCRTagKmmac_0_1111111111111111121111111111[color=#408073,
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                              issapicrule,
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                              role='R']:
   [
   State_1111111111111111121111111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~y.1,
                                       cypher_3.1, mac3.1, mcorr.1, plaintext_3.1, rAD.1, rAD_3.1, rC_I.1,
                                       gI.2, gX.3
   )
   ]
  --[
  Pred_Eq( senc(<
                 hash(<hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 
                       senc(<'g'^~kR.1, 
                             senc(<hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 
                                   'g'^~kR.1, 'AD_2'>,
                                  hkdfexpand(hkdfextract(hkdfextract('null', gX.3^~y.1), gX.3^~kR.1),
                                             <hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 
                                              'TagK_2m'>)), 
                             'AD_2'>,
                            hkdfexpand(hkdfextract('null', gX.3^~y.1),
                                       <hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 
                                        'TagK_2e'>)), 
                       'C_R'>), 
                 gI.2, rAD_3.1>,
                hkdfexpand(hkdfextract(hkdfextract(hkdfextract('null', gX.3^~y.1),
                                                   gX.3^~kR.1),
                                       gI.2^~y.1),
                           <
                            hash(<hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 
                                  senc(<'g'^~kR.1, 
                                        senc(<hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 
                                              'g'^~kR.1, 'AD_2'>,
                                             hkdfexpand(hkdfextract(hkdfextract('null', gX.3^~y.1),
                                                                    gX.3^~kR.1),
                                                        <
                                                         hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 
                                                               'g'^~y.1, 'C_R'>), 
                                                         'TagK_2m'>)), 
                                        'AD_2'>,
                                       hkdfexpand(hkdfextract('null', gX.3^~y.1),
                                                  <
                                                   hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'
                                                        >), 
                                                   'TagK_2e'>)), 
                                  'C_R'>), 
                            'TagK_3m'>)),
           mac3.1
  )
  ]->
   [
   State_11111111111111111211111111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~y.1,
                                        cypher_3.1, mac3.1, mcorr.1, plaintext_3.1, rAD.1, rAD_3.1, rC_I.1,
                                        gI.2, gX.3
   )
   ]

// process: if senc(< hash(< hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), senc(<'g'^~kR.1, senc(< hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 'g'^~kR.1, 'AD_2'>, hkdfexpand(hkdfextract(hkdfextract('null', gX.3^~y.1), gX.3^~kR.1), <hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 'TagK_2m'>)), 'AD_2'>, hkdfexpand(hkdfextract('null', gX.3^~y.1), <hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 'TagK_2e'>)), 'C_R'>), gI.2, rAD_3.1>, hkdfexpand(hkdfextract(hkdfextract(hkdfextract('null', gX.3^~y.1), gX.3^~kR.1), gI.2^~y.1), < hash(< hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), senc(<'g'^~kR.1, senc(< hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 'g'^~kR.1, 'AD_2'>, hkdfexpand(hkdfextract(hkdfextract('null', gX.3^~y.1), gX.3^~kR.1), < hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 'TagK_2m'>)), 'AD_2'>, hkdfexpand(hkdfextract('null', gX.3^~y.1), < hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R' >), 'TagK_2e'>)), 'C_R'>), 'TagK_3m'>))=mac3.1
rule (modulo E) ifsenchashhashmcorrgXrCIrADrCIgyCRsencgkRsenchashmcorrgXrCIrADrCIgyCRgkRADhkdfexpandhkdfextracthkdfextractnullgXygXkRhashmcorrgXrCIrADrCIgyCRTagKmADhkdfexpandhkdfextractnullgXyhashmcorrgXrCIrADrCIgyCRTagKeCRgIrADhkdfexpandhkdfextracthkdfextracthkdfextractnullgXygXkRgIyhashhashmcorrgXrCIrADrCIgyCRsencgkRsenchashmcorrgXrCIrADrCIgyCRgkRADhkdfexpandhkdfextracthkdfextractnullgXygXkRhashmcorrgXrCIrADrCIgyCRTagKmADhkdfexpandhkdfextractnullgXyhashmcorrgXrCIrADrCIgyCRTagKeCRTagKmmac_1_1111111111111111121111111111[color=#408073,
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                              issapicrule,
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                              role='R']:
   [
   State_1111111111111111121111111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~y.1,
                                       cypher_3.1, mac3.1, mcorr.1, plaintext_3.1, rAD.1, rAD_3.1, rC_I.1,
                                       gI.2, gX.3
   )
   ]
  --[
  Pred_Not_Eq( senc(<
                     hash(<hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 
                           senc(<'g'^~kR.1, 
                                 senc(<hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 
                                       'g'^~kR.1, 'AD_2'>,
                                      hkdfexpand(hkdfextract(hkdfextract('null', gX.3^~y.1), gX.3^~kR.1),
                                                 <
                                                  hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'
                                                       >), 
                                                  'TagK_2m'>)), 
                                 'AD_2'>,
                                hkdfexpand(hkdfextract('null', gX.3^~y.1),
                                           <hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 
                                            'TagK_2e'>)), 
                           'C_R'>), 
                     gI.2, rAD_3.1>,
                    hkdfexpand(hkdfextract(hkdfextract(hkdfextract('null', gX.3^~y.1),
                                                       gX.3^~kR.1),
                                           gI.2^~y.1),
                               <
                                hash(<hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 
                                      senc(<'g'^~kR.1, 
                                            senc(<
                                                  hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'
                                                       >), 
                                                  'g'^~kR.1, 'AD_2'>,
                                                 hkdfexpand(hkdfextract(hkdfextract('null', gX.3^~y.1),
                                                                        gX.3^~kR.1),
                                                            <
                                                             hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 
                                                                   'g'^~y.1, 'C_R'>), 
                                                             'TagK_2m'>)), 
                                            'AD_2'>,
                                           hkdfexpand(hkdfextract('null', gX.3^~y.1),
                                                      <
                                                       hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 
                                                             'C_R'>), 
                                                       'TagK_2e'>)), 
                                      'C_R'>), 
                                'TagK_3m'>)),
               mac3.1
  )
  ]->
   [
   State_11111111111111111211111111112( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~y.1,
                                        cypher_3.1, mac3.1, mcorr.1, plaintext_3.1, rAD.1, rAD_3.1, rC_I.1,
                                        gI.2, gX.3
   )
   ]

// process: event AcceptR( gI.2, 'g'^~kR.1, hkdfextract(hkdfextract(hkdfextract('null', gX.3^~y.1), gX.3^~kR.1), gI.2^~y.1) );
rule (modulo E) eventAcceptRgIgkRhkdfextracthkdfextracthkdfextractnullgXygXkRgIy_0_11111111111111111211111111111[color=#408073,
                                                                                                                 issapicrule,
                                                                                                                 role='R']:
   [
   State_11111111111111111211111111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~y.1,
                                        cypher_3.1, mac3.1, mcorr.1, plaintext_3.1, rAD.1, rAD_3.1, rC_I.1,
                                        gI.2, gX.3
   )
   ]
  --[
  AcceptR( gI.2, 'g'^~kR.1,
           hkdfextract(hkdfextract(hkdfextract('null', gX.3^~y.1), gX.3^~kR.1),
                       gI.2^~y.1)
  )
  ]->
   [
   State_111111111111111112111111111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~y.1,
                                         cypher_3.1, mac3.1, mcorr.1, plaintext_3.1, rAD.1, rAD_3.1, rC_I.1,
                                         gI.2, gX.3
   )
   ]

// process: event AcceptR1( gI.2, 'g'^~kR.1, hkdfextract(hkdfextract(hkdfextract('null', gX.3^~y.1), gX.3^~kR.1), gI.2^~y.1) );
rule (modulo E) eventAcceptRgIgkRhkdfextracthkdfextracthkdfextractnullgXygXkRgIy_0_111111111111111112111111111111[color=#408073,
                                                                                                                  issapicrule,
                                                                                                                  role='R']:
   [
   State_111111111111111112111111111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~y.1,
                                         cypher_3.1, mac3.1, mcorr.1, plaintext_3.1, rAD.1, rAD_3.1, rC_I.1,
                                         gI.2, gX.3
   )
   ]
  --[
  AcceptR1( gI.2, 'g'^~kR.1,
            hkdfextract(hkdfextract(hkdfextract('null', gX.3^~y.1), gX.3^~kR.1),
                        gI.2^~y.1)
  )
  ]->
   [
   State_1111111111111111121111111111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1,
                                          ~y.1, cypher_3.1, mac3.1, mcorr.1, plaintext_3.1, rAD.1, rAD_3.1,
                                          rC_I.1, gI.2, gX.3
   )
   ]

// process: 0
rule (modulo E) p_0_1111111111111111121111111111111[color=#408073, issapicrule, role='R']:
   [
   State_1111111111111111121111111111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1,
                                          ~y.1, cypher_3.1, mac3.1, mcorr.1, plaintext_3.1, rAD.1, rAD_3.1,
                                          rC_I.1, gI.2, gX.3
   )
   ]
  -->
   [ ]

// process: 0
rule (modulo E) p_0_11111111111111111211111111112[color=#408073, issapicrule, role='R']:
   [
   State_11111111111111111211111111112( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~y.1,
                                        cypher_3.1, mac3.1, mcorr.1, plaintext_3.1, rAD.1, rAD_3.1, rC_I.1,
                                        gI.2, gX.3
   )
   ]
  -->
   [ ]

// process: event DerivedR( pk(~skR.1:skey), hkdfextract('null', gX.3^~y.1) );
rule (modulo E) eventDerivedRpkskRskeyhkdfextractnullgXy_0_11111111111111111211112[color=#408073,
                                                                                   issapicrule, role='R']:
   [
   State_11111111111111111211112( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~y.1,
                                  mcorr.1, rAD.1, rC_I.1, gX.3
   )
   ]
  --[ DerivedR( pk(~skR.1), hkdfextract('null', gX.3^~y.1) ) ]->
   [
   State_111111111111111112111121( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~y.1,
                                   mcorr.1, rAD.1, rC_I.1, gX.3
   )
   ]

// process: out(<rC_I.1, 'g'^~y.1, 'C_R', senc(<pk(~skR.1:skey), sign(<pk(~skR.1:skey), hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 'AD_2', senc(< hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), pk(~skR.1:skey), 'AD_2'>, hkdfexpand(hkdfextract('null', gX.3^~y.1), <hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 'TagK_2m'>)) >, ~skR.1:skey), 'AD_2'>, hkdfexpand(hkdfextract('null', gX.3^~y.1), <hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 'TagK_2e'>)) >);
rule (modulo E) outrCIgyCRsencpkskRskeysignpkskRskeyhashmcorrgXrCIrADrCIgyCRADsenchashmcorrgXrCIrADrCIgyCRpkskRskeyADhkdfexpandhkdfextractnullgXyhashmcorrgXrCIrADrCIgyCRTagKmskRskeyADhkdfexpandhkdfextractnullgXyhashmcorrgXrCIrADrCIgyCRTagKe_0_111111111111111112111121[color=#408073,
                                                                                                                                                                                                                                                                            issapicrule,
                                                                                                                                                                                                                                                                            role='R']:
   [
   State_111111111111111112111121( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~y.1,
                                   mcorr.1, rAD.1, rC_I.1, gX.3
   )
   ]
  -->
   [
   State_1111111111111111121111211( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~y.1,
                                    mcorr.1, rAD.1, rC_I.1, gX.3
   ),
   Out( <rC_I.1, 'g'^~y.1, 'C_R', 
         senc(<pk(~skR.1), 
               sign(<pk(~skR.1), 
                     hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 'AD_2', 
                     senc(<hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 
                           pk(~skR.1), 'AD_2'>,
                          hkdfexpand(hkdfextract('null', gX.3^~y.1),
                                     <hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 'TagK_2m'
                                     >))
                    >,
                    ~skR.1), 
               'AD_2'>,
              hkdfexpand(hkdfextract('null', gX.3^~y.1),
                         <hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 'TagK_2e'
                         >))
        >
   )
   ]

// process: in(<'C_R', cypher_3.2, rAD_3.2>);
rule (modulo E) inCRcypherrAD_0_1111111111111111121111211[color=#408073,
                                                          issapicrule, role='R']:
   [
   State_1111111111111111121111211( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~y.1,
                                    mcorr.1, rAD.1, rC_I.1, gX.3
   ),
   In( <'C_R', cypher_3.2, rAD_3.2> )
   ]
  -->
   [
   State_11111111111111111211112111( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~y.1,
                                     mcorr.1, rAD.1, rC_I.1, cypher_3.2, rAD_3.2, gX.3
   )
   ]

// process: let plaintext_3.2=sdec(cypher_3.2, hkdfexpand(hkdfextract('null', gX.3^~y.1), < hash(< hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), senc(<pk(~skR.1:skey), sign(<pk(~skR.1:skey), hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 'AD_2', senc(< hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R' >), pk(~skR.1:skey), 'AD_2'>, hkdfexpand(hkdfextract('null', gX.3^~y.1), < hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 'TagK_2m'>)) >, ~skR.1:skey), 'AD_2'>, hkdfexpand(hkdfextract('null', gX.3^~y.1), < hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R' >), 'TagK_2e'>)), 'C_R'>), 'TagK_3ae'>))
rule (modulo E) letplaintextsdeccypherhkdfexpandhkdfextractnullgXyhashhashmcorrgXrCIrADrCIgyCRsencpkskRskeysignpkskRskeyhashmcorrgXrCIrADrCIgyCRADsenchashmcorrgXrCIrADrCIgyCRpkskRskeyADhkdfexpandhkdfextractnullgXyhashmcorrgXrCIrADrCIgyCRTagKmskRskeyADhkdfexpandhkdfextractnullgXyhashmcorrgXrCIrADrCIgyCRTagKeCRTagKae_0_11111111111111111211112111[color=#408073,
                                                                                                                                                                                                                                                                                                                                                          issapicrule,
                                                                                                                                                                                                                                                                                                                                                          role='R']:
   [
   State_11111111111111111211112111( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~y.1,
                                     mcorr.1, rAD.1, rC_I.1, cypher_3.2, rAD_3.2, gX.3
   )
   ]
  -->
   [
   Let_111111111111111112111121111( <cypher_3.2, 
                                     hkdfexpand(hkdfextract('null', gX.3^~y.1),
                                                <
                                                 hash(<
                                                       hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 
                                                             'C_R'>), 
                                                       senc(<pk(~skR.1), 
                                                             sign(<pk(~skR.1), 
                                                                   hash(<mcorr.1, gX.3, rC_I.1, rAD.1, 
                                                                         rC_I.1, 'g'^~y.1, 'C_R'>), 
                                                                   'AD_2', 
                                                                   senc(<
                                                                         hash(<mcorr.1, gX.3, rC_I.1, rAD.1, 
                                                                               rC_I.1, 'g'^~y.1, 'C_R'>), 
                                                                         pk(~skR.1), 'AD_2'>,
                                                                        hkdfexpand(hkdfextract('null',
                                                                                               gX.3^~y.1),
                                                                                   <
                                                                                    hash(<mcorr.1, gX.3, 
                                                                                          rC_I.1, rAD.1, 
                                                                                          rC_I.1, 'g'^~y.1, 
                                                                                          'C_R'>), 
                                                                                    'TagK_2m'>))
                                                                  >,
                                                                  ~skR.1), 
                                                             'AD_2'>,
                                                            hkdfexpand(hkdfextract('null', gX.3^~y.1),
                                                                       <
                                                                        hash(<mcorr.1, gX.3, rC_I.1, rAD.1, 
                                                                              rC_I.1, 'g'^~y.1, 'C_R'>), 
                                                                        'TagK_2e'>)), 
                                                       'C_R'>), 
                                                 'TagK_3ae'>)
                                    >,
                                    ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~y.1, mcorr.1, rAD.1, rC_I.1, cypher_3.2,
                                    rAD_3.2, gX.3
   )
   ]

// process: let plaintext_3.2=sdec(cypher_3.2, hkdfexpand(hkdfextract('null', gX.3^~y.1), < hash(< hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), senc(<pk(~skR.1:skey), sign(<pk(~skR.1:skey), hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 'AD_2', senc(< hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R' >), pk(~skR.1:skey), 'AD_2'>, hkdfexpand(hkdfextract('null', gX.3^~y.1), < hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 'TagK_2m'>)) >, ~skR.1:skey), 'AD_2'>, hkdfexpand(hkdfextract('null', gX.3^~y.1), < hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R' >), 'TagK_2e'>)), 'C_R'>), 'TagK_3ae'>))
rule (modulo E) letplaintextsdeccypherhkdfexpandhkdfextractnullgXyhashhashmcorrgXrCIrADrCIgyCRsencpkskRskeysignpkskRskeyhashmcorrgXrCIrADrCIgyCRADsenchashmcorrgXrCIrADrCIgyCRpkskRskeyADhkdfexpandhkdfextractnullgXyhashmcorrgXrCIrADrCIgyCRTagKmskRskeyADhkdfexpandhkdfextractnullgXyhashmcorrgXrCIrADrCIgyCRTagKeCRTagKae_1_11111111111111111211112111[color=#408073,
                                                                                                                                                                                                                                                                                                                                                          no_derivcheck,
                                                                                                                                                                                                                                                                                                                                                          issapicrule,
                                                                                                                                                                                                                                                                                                                                                          role='R']:
   [
   Let_111111111111111112111121111( <senc(x.5, x.6), x.6>, ~kI.1, ~kR.1,
                                    ~skI.1, ~skR.1, ~y.1, mcorr.1, rAD.1, rC_I.1, cypher_3.2, rAD_3.2, gX.3
   )
   ]
  -->
   [
   Let_1111111111111111121111211101( x.5, ~kI.1, ~kR.1, ~skI.1, ~skR.1,
                                     ~y.1, mcorr.1, rAD.1, rC_I.1, cypher_3.2, rAD_3.2, gX.3
   )
   ]

// process: let plaintext_3.2=sdec(cypher_3.2, hkdfexpand(hkdfextract('null', gX.3^~y.1), < hash(< hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), senc(<pk(~skR.1:skey), sign(<pk(~skR.1:skey), hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 'AD_2', senc(< hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R' >), pk(~skR.1:skey), 'AD_2'>, hkdfexpand(hkdfextract('null', gX.3^~y.1), < hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 'TagK_2m'>)) >, ~skR.1:skey), 'AD_2'>, hkdfexpand(hkdfextract('null', gX.3^~y.1), < hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R' >), 'TagK_2e'>)), 'C_R'>), 'TagK_3ae'>))
rule (modulo E) letplaintextsdeccypherhkdfexpandhkdfextractnullgXyhashhashmcorrgXrCIrADrCIgyCRsencpkskRskeysignpkskRskeyhashmcorrgXrCIrADrCIgyCRADsenchashmcorrgXrCIrADrCIgyCRpkskRskeyADhkdfexpandhkdfextractnullgXyhashmcorrgXrCIrADrCIgyCRTagKmskRskeyADhkdfexpandhkdfextractnullgXyhashmcorrgXrCIrADrCIgyCRTagKeCRTagKae_2_11111111111111111211112111[color=#408073,
                                                                                                                                                                                                                                                                                                                                                          issapicrule,
                                                                                                                                                                                                                                                                                                                                                          role='R']:
   [
   Let_1111111111111111121111211101( plaintext_3.2, ~kI.1, ~kR.1, ~skI.1,
                                     ~skR.1, ~y.1, mcorr.1, rAD.1, rC_I.1, cypher_3.2, rAD_3.2, gX.3
   )
   ]
  -->
   [
   State_111111111111111112111121111( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~y.1,
                                      mcorr.1, rAD.1, rC_I.1, cypher_3.2, plaintext_3.2, rAD_3.2, gX.3
   )
   ]

// process: let <pkI.1, Signed3.2, =rAD_3.2>=plaintext_3.2
rule (modulo E) letpkISignedrADplaintext_0_111111111111111112111121111[color=#408073,
                                                                       issapicrule, role='R']:
   [
   State_111111111111111112111121111( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~y.1,
                                      mcorr.1, rAD.1, rC_I.1, cypher_3.2, plaintext_3.2, rAD_3.2, gX.3
   )
   ]
  -->
   [
   Let_1111111111111111121111211111( plaintext_3.2, ~kI.1, ~kR.1, ~skI.1,
                                     ~skR.1, ~y.1, mcorr.1, rAD.1, rC_I.1, cypher_3.2, plaintext_3.2, rAD_3.2,
                                     gX.3
   )
   ]

// process: let <pkI.1, Signed3.2, =rAD_3.2>=plaintext_3.2
rule (modulo E) letpkISignedrADplaintext_1_111111111111111112111121111[color=#408073,
                                                                       issapicrule, role='R']:
   [
   Let_1111111111111111121111211111( <pkI.1, Signed3.2, rAD_3.2>, ~kI.1,
                                     ~kR.1, ~skI.1, ~skR.1, ~y.1, mcorr.1, rAD.1, rC_I.1, cypher_3.2,
                                     plaintext_3.2, rAD_3.2, gX.3
   )
   ]
  -->
   [
   State_1111111111111111121111211111( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~y.1,
                                       mcorr.1, pkI.1, rAD.1, rC_I.1, Signed3.2, cypher_3.2, plaintext_3.2,
                                       rAD_3.2, gX.3
   )
   ]

// process: if verify(Signed3.2, <pkI.1, hash(< hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), senc(<pk(~skR.1:skey), sign(<pk(~skR.1:skey), hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 'AD_2', senc(< hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), pk(~skR.1:skey), 'AD_2'>, hkdfexpand(hkdfextract('null', gX.3^~y.1), < hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 'TagK_2m'>)) >, ~skR.1:skey), 'AD_2'>, hkdfexpand(hkdfextract('null', gX.3^~y.1), <hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 'TagK_2e'>)), 'C_R'>), rAD_3.2, senc(< hash(< hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), senc(<pk(~skR.1:skey), sign(<pk(~skR.1:skey), hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 'AD_2', senc(< hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R' >), pk(~skR.1:skey), 'AD_2'>, hkdfexpand(hkdfextract('null', gX.3^~y.1), < hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 'TagK_2m'>)) >, ~skR.1:skey), 'AD_2'>, hkdfexpand(hkdfextract('null', gX.3^~y.1), <hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 'TagK_2e'>)), 'C_R'>), pkI.1, rAD_3.2>, hkdfexpand(hkdfextract('null', gX.3^~y.1), < hash(< hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), senc(<pk(~skR.1:skey), sign(<pk(~skR.1:skey), hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 'AD_2', senc(< hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), pk(~skR.1:skey), 'AD_2'>, hkdfexpand(hkdfextract('null', gX.3^~y.1), < hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 'TagK_2m'>)) >, ~skR.1:skey), 'AD_2'>, hkdfexpand(hkdfextract('null', gX.3^~y.1), < hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 'TagK_2e'>)), 'C_R'>), 'TagK_3m'>)) >, pkI.1)=true
rule (modulo E) ifverifySignedpkIhashhashmcorrgXrCIrADrCIgyCRsencpkskRskeysignpkskRskeyhashmcorrgXrCIrADrCIgyCRADsenchashmcorrgXrCIrADrCIgyCRpkskRskeyADhkdfexpandhkdfextractnullgXyhashmcorrgXrCIrADrCIgyCRTagKmskRskeyADhkdfexpandhkdfextractnullgXyhashmcorrgXrCIrADrCIgyCRTagKeCRrADsenchashhashmcorrgXrCIrADrCIgyCRsencpkskRskeysignpkskRskeyhashmcorrgXrCIrADrCIgyCRADsenchashmcorrgXrCIrADrCIgyCRpkskRskeyADhkdfexpandhkdfextractnullgXyhashmcorrgXrCIrADrCIgyCRTagKmskRskeyADhkdfexpandhkdfextractnullgXyhashmcorrgXrCIrADrCIgyCRTagKeCRpkIrADhkdfexpandhkdfextractnullgXyhashhashmcorrgXrCIrADrCIgyCRsencpkskRskeysignpkskRskeyhashmcorrgXrCIrADrCIgyCRADsenchashmcorrgXrCIrADrCIgyCRpkskRskeyADhkdfexpandhkdfextractnullgXyhashmcorrgXrCIrADrCIgyCRTagKmskRskeyADhkdfexpandhkdfextractnullgXyhashmcorrgXrCIrADrCIgyCRTagKeCRTagKmpkItrue_0_1111111111111111121111211111[color=#408073,
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                  issapicrule,
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                  role='R']:
   [
   State_1111111111111111121111211111( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~y.1,
                                       mcorr.1, pkI.1, rAD.1, rC_I.1, Signed3.2, cypher_3.2, plaintext_3.2,
                                       rAD_3.2, gX.3
   )
   ]
  --[
  Pred_Eq( verify(Signed3.2,
                  <pkI.1, 
                   hash(<hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 
                         senc(<pk(~skR.1), 
                               sign(<pk(~skR.1), 
                                     hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 'AD_2', 
                                     senc(<hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 
                                           pk(~skR.1), 'AD_2'>,
                                          hkdfexpand(hkdfextract('null', gX.3^~y.1),
                                                     <
                                                      hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 
                                                            'C_R'>), 
                                                      'TagK_2m'>))
                                    >,
                                    ~skR.1), 
                               'AD_2'>,
                              hkdfexpand(hkdfextract('null', gX.3^~y.1),
                                         <hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 
                                          'TagK_2e'>)), 
                         'C_R'>), 
                   rAD_3.2, 
                   senc(<
                         hash(<hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 
                               senc(<pk(~skR.1), 
                                     sign(<pk(~skR.1), 
                                           hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 
                                           'AD_2', 
                                           senc(<
                                                 hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'
                                                      >), 
                                                 pk(~skR.1), 'AD_2'>,
                                                hkdfexpand(hkdfextract('null', gX.3^~y.1),
                                                           <
                                                            hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 
                                                                  'g'^~y.1, 'C_R'>), 
                                                            'TagK_2m'>))
                                          >,
                                          ~skR.1), 
                                     'AD_2'>,
                                    hkdfexpand(hkdfextract('null', gX.3^~y.1),
                                               <
                                                hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'
                                                     >), 
                                                'TagK_2e'>)), 
                               'C_R'>), 
                         pkI.1, rAD_3.2>,
                        hkdfexpand(hkdfextract('null', gX.3^~y.1),
                                   <
                                    hash(<hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 
                                          senc(<pk(~skR.1), 
                                                sign(<pk(~skR.1), 
                                                      hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 
                                                            'C_R'>), 
                                                      'AD_2', 
                                                      senc(<
                                                            hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 
                                                                  'g'^~y.1, 'C_R'>), 
                                                            pk(~skR.1), 'AD_2'>,
                                                           hkdfexpand(hkdfextract('null', gX.3^~y.1),
                                                                      <
                                                                       hash(<mcorr.1, gX.3, rC_I.1, rAD.1, 
                                                                             rC_I.1, 'g'^~y.1, 'C_R'>), 
                                                                       'TagK_2m'>))
                                                     >,
                                                     ~skR.1), 
                                                'AD_2'>,
                                               hkdfexpand(hkdfextract('null', gX.3^~y.1),
                                                          <
                                                           hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 
                                                                 'g'^~y.1, 'C_R'>), 
                                                           'TagK_2e'>)), 
                                          'C_R'>), 
                                    'TagK_3m'>))
                  >,
                  pkI.1),
           true
  )
  ]->
   [
   State_11111111111111111211112111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~y.1,
                                        mcorr.1, pkI.1, rAD.1, rC_I.1, Signed3.2, cypher_3.2, plaintext_3.2,
                                        rAD_3.2, gX.3
   )
   ]

// process: if verify(Signed3.2, <pkI.1, hash(< hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), senc(<pk(~skR.1:skey), sign(<pk(~skR.1:skey), hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 'AD_2', senc(< hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), pk(~skR.1:skey), 'AD_2'>, hkdfexpand(hkdfextract('null', gX.3^~y.1), < hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 'TagK_2m'>)) >, ~skR.1:skey), 'AD_2'>, hkdfexpand(hkdfextract('null', gX.3^~y.1), <hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 'TagK_2e'>)), 'C_R'>), rAD_3.2, senc(< hash(< hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), senc(<pk(~skR.1:skey), sign(<pk(~skR.1:skey), hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 'AD_2', senc(< hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R' >), pk(~skR.1:skey), 'AD_2'>, hkdfexpand(hkdfextract('null', gX.3^~y.1), < hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 'TagK_2m'>)) >, ~skR.1:skey), 'AD_2'>, hkdfexpand(hkdfextract('null', gX.3^~y.1), <hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 'TagK_2e'>)), 'C_R'>), pkI.1, rAD_3.2>, hkdfexpand(hkdfextract('null', gX.3^~y.1), < hash(< hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), senc(<pk(~skR.1:skey), sign(<pk(~skR.1:skey), hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 'AD_2', senc(< hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), pk(~skR.1:skey), 'AD_2'>, hkdfexpand(hkdfextract('null', gX.3^~y.1), < hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 'TagK_2m'>)) >, ~skR.1:skey), 'AD_2'>, hkdfexpand(hkdfextract('null', gX.3^~y.1), < hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 'TagK_2e'>)), 'C_R'>), 'TagK_3m'>)) >, pkI.1)=true
rule (modulo E) ifverifySignedpkIhashhashmcorrgXrCIrADrCIgyCRsencpkskRskeysignpkskRskeyhashmcorrgXrCIrADrCIgyCRADsenchashmcorrgXrCIrADrCIgyCRpkskRskeyADhkdfexpandhkdfextractnullgXyhashmcorrgXrCIrADrCIgyCRTagKmskRskeyADhkdfexpandhkdfextractnullgXyhashmcorrgXrCIrADrCIgyCRTagKeCRrADsenchashhashmcorrgXrCIrADrCIgyCRsencpkskRskeysignpkskRskeyhashmcorrgXrCIrADrCIgyCRADsenchashmcorrgXrCIrADrCIgyCRpkskRskeyADhkdfexpandhkdfextractnullgXyhashmcorrgXrCIrADrCIgyCRTagKmskRskeyADhkdfexpandhkdfextractnullgXyhashmcorrgXrCIrADrCIgyCRTagKeCRpkIrADhkdfexpandhkdfextractnullgXyhashhashmcorrgXrCIrADrCIgyCRsencpkskRskeysignpkskRskeyhashmcorrgXrCIrADrCIgyCRADsenchashmcorrgXrCIrADrCIgyCRpkskRskeyADhkdfexpandhkdfextractnullgXyhashmcorrgXrCIrADrCIgyCRTagKmskRskeyADhkdfexpandhkdfextractnullgXyhashmcorrgXrCIrADrCIgyCRTagKeCRTagKmpkItrue_1_1111111111111111121111211111[color=#408073,
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                  issapicrule,
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                  role='R']:
   [
   State_1111111111111111121111211111( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~y.1,
                                       mcorr.1, pkI.1, rAD.1, rC_I.1, Signed3.2, cypher_3.2, plaintext_3.2,
                                       rAD_3.2, gX.3
   )
   ]
  --[
  Pred_Not_Eq( verify(Signed3.2,
                      <pkI.1, 
                       hash(<hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 
                             senc(<pk(~skR.1), 
                                   sign(<pk(~skR.1), 
                                         hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 
                                         'AD_2', 
                                         senc(<hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 
                                               pk(~skR.1), 'AD_2'>,
                                              hkdfexpand(hkdfextract('null', gX.3^~y.1),
                                                         <
                                                          hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 
                                                                'g'^~y.1, 'C_R'>), 
                                                          'TagK_2m'>))
                                        >,
                                        ~skR.1), 
                                   'AD_2'>,
                                  hkdfexpand(hkdfextract('null', gX.3^~y.1),
                                             <hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 
                                              'TagK_2e'>)), 
                             'C_R'>), 
                       rAD_3.2, 
                       senc(<
                             hash(<hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 
                                   senc(<pk(~skR.1), 
                                         sign(<pk(~skR.1), 
                                               hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 
                                               'AD_2', 
                                               senc(<
                                                     hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 
                                                           'C_R'>), 
                                                     pk(~skR.1), 'AD_2'>,
                                                    hkdfexpand(hkdfextract('null', gX.3^~y.1),
                                                               <
                                                                hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 
                                                                      'g'^~y.1, 'C_R'>), 
                                                                'TagK_2m'>))
                                              >,
                                              ~skR.1), 
                                         'AD_2'>,
                                        hkdfexpand(hkdfextract('null', gX.3^~y.1),
                                                   <
                                                    hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 
                                                          'C_R'>), 
                                                    'TagK_2e'>)), 
                                   'C_R'>), 
                             pkI.1, rAD_3.2>,
                            hkdfexpand(hkdfextract('null', gX.3^~y.1),
                                       <
                                        hash(<hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 'g'^~y.1, 'C_R'>), 
                                              senc(<pk(~skR.1), 
                                                    sign(<pk(~skR.1), 
                                                          hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 
                                                                'g'^~y.1, 'C_R'>), 
                                                          'AD_2', 
                                                          senc(<
                                                                hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 
                                                                      'g'^~y.1, 'C_R'>), 
                                                                pk(~skR.1), 'AD_2'>,
                                                               hkdfexpand(hkdfextract('null', gX.3^~y.1),
                                                                          <
                                                                           hash(<mcorr.1, gX.3, rC_I.1, 
                                                                                 rAD.1, rC_I.1, 'g'^~y.1, 
                                                                                 'C_R'>), 
                                                                           'TagK_2m'>))
                                                         >,
                                                         ~skR.1), 
                                                    'AD_2'>,
                                                   hkdfexpand(hkdfextract('null', gX.3^~y.1),
                                                              <
                                                               hash(<mcorr.1, gX.3, rC_I.1, rAD.1, rC_I.1, 
                                                                     'g'^~y.1, 'C_R'>), 
                                                               'TagK_2e'>)), 
                                              'C_R'>), 
                                        'TagK_3m'>))
                      >,
                      pkI.1),
               true
  )
  ]->
   [
   State_11111111111111111211112111112( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~y.1,
                                        mcorr.1, pkI.1, rAD.1, rC_I.1, Signed3.2, cypher_3.2, plaintext_3.2,
                                        rAD_3.2, gX.3
   )
   ]

// process: event AcceptR( pkI.1, pk(~skR.1:skey), hkdfextract('null', gX.3^~y.1) );
rule (modulo E) eventAcceptRpkIpkskRskeyhkdfextractnullgXy_0_11111111111111111211112111111[color=#408073,
                                                                                           issapicrule,
                                                                                           role='R']:
   [
   State_11111111111111111211112111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~y.1,
                                        mcorr.1, pkI.1, rAD.1, rC_I.1, Signed3.2, cypher_3.2, plaintext_3.2,
                                        rAD_3.2, gX.3
   )
   ]
  --[ AcceptR( pkI.1, pk(~skR.1), hkdfextract('null', gX.3^~y.1) ) ]->
   [
   State_111111111111111112111121111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~y.1,
                                         mcorr.1, pkI.1, rAD.1, rC_I.1, Signed3.2, cypher_3.2, plaintext_3.2,
                                         rAD_3.2, gX.3
   )
   ]

// process: event AcceptR2( pkI.1, pk(~skR.1:skey), hkdfextract('null', gX.3^~y.1) );
rule (modulo E) eventAcceptRpkIpkskRskeyhkdfextractnullgXy_0_111111111111111112111121111111[color=#408073,
                                                                                            issapicrule,
                                                                                            role='R']:
   [
   State_111111111111111112111121111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~y.1,
                                         mcorr.1, pkI.1, rAD.1, rC_I.1, Signed3.2, cypher_3.2, plaintext_3.2,
                                         rAD_3.2, gX.3
   )
   ]
  --[ AcceptR2( pkI.1, pk(~skR.1), hkdfextract('null', gX.3^~y.1) ) ]->
   [
   State_1111111111111111121111211111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1,
                                          ~y.1, mcorr.1, pkI.1, rAD.1, rC_I.1, Signed3.2, cypher_3.2,
                                          plaintext_3.2, rAD_3.2, gX.3
   )
   ]

// process: 0
rule (modulo E) p_0_1111111111111111121111211111111[color=#408073, issapicrule, role='R']:
   [
   State_1111111111111111121111211111111( ~kI.1, ~kR.1, ~skI.1, ~skR.1,
                                          ~y.1, mcorr.1, pkI.1, rAD.1, rC_I.1, Signed3.2, cypher_3.2,
                                          plaintext_3.2, rAD_3.2, gX.3
   )
   ]
  -->
   [ ]

// process: 0
rule (modulo E) p_0_11111111111111111211112111112[color=#408073, issapicrule, role='R']:
   [
   State_11111111111111111211112111112( ~kI.1, ~kR.1, ~skI.1, ~skR.1, ~y.1,
                                        mcorr.1, pkI.1, rAD.1, rC_I.1, Signed3.2, cypher_3.2, plaintext_3.2,
                                        rAD_3.2, gX.3
   )
   ]
  -->
   [ ]

// process: compromise(~skR.1:skey);
rule (modulo E) compromiseskRskey_0_11111111111111112[color=#ffffff, issapicrule,
                                                      role='Process']:
   [ State_11111111111111112( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ) ]
  -->
   [ State_111111111111111121( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ) ]

// process: in('Comp');
rule (modulo E) inComp_0_111111111111111121[color=#5a4080, issapicrule, role='compromise']:
   [ State_111111111111111121( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ), In( 'Comp' )
   ]
  -->
   [ State_1111111111111111211( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ) ]

// process: event Compromise( pk(~skR.1:skey), 'Comp' );
rule (modulo E) eventCompromisepkskRskeyComp_0_1111111111111111211[color=#5a4080,
                                                                   issapicrule, role='compromise']:
   [ State_1111111111111111211( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ) ]
  --[ Compromise( pk(~skR.1), 'Comp' ) ]->
   [ State_11111111111111112111( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ) ]

// process: out(~skR.1:skey);
rule (modulo E) outskRskey_0_11111111111111112111[color=#5a4080, issapicrule,
                                                  role='compromise']:
   [ State_11111111111111112111( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ) ]
  -->
   [
   State_111111111111111121111( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ),
   Out( ~skR.1 )
   ]

// process: 0
rule (modulo E) p_0_111111111111111121111[color=#5a4080,
                                          issapicrule, role='compromise']:
   [ State_111111111111111121111( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ) ] --> [ ]

// process: compromiseDH(~kR.1);
rule (modulo E) compromiseDHkR_0_1111111111111112[color=#ffffff, issapicrule,
                                                  role='Process']:
   [ State_1111111111111112( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ) ]
  -->
   [ State_11111111111111121( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ) ]

// process: in('Comp');
rule (modulo E) inComp_0_11111111111111121[color=#464080, issapicrule, role='compromiseDH']:
   [ State_11111111111111121( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ), In( 'Comp' ) ]
  -->
   [ State_111111111111111211( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ) ]

// process: event Compromise( 'g'^~kR.1, 'Comp' );
rule (modulo E) eventCompromisegkRComp_0_111111111111111211[color=#464080,
                                                            issapicrule, role='compromiseDH']:
   [ State_111111111111111211( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ) ]
  --[ Compromise( 'g'^~kR.1, 'Comp' ) ]->
   [ State_1111111111111112111( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ) ]

// process: event Leak( ~kR.1 );
rule (modulo E) eventLeakkR_0_1111111111111112111[color=#464080, issapicrule,
                                                  role='compromiseDH']:
   [ State_1111111111111112111( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ) ]
  --[ Leak( ~kR.1 ) ]->
   [ State_11111111111111121111( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ) ]

// process: out(~kR.1);
rule (modulo E) outkR_0_11111111111111121111[color=#464080, issapicrule, role='compromiseDH']:
   [ State_11111111111111121111( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ) ]
  -->
   [
   State_111111111111111211111( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ), Out( ~kR.1 )
   ]

// process: 0
rule (modulo E) p_0_111111111111111211111[color=#464080,
                                          issapicrule, role='compromiseDH']:
   [ State_111111111111111211111( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ) ] --> [ ]

// process: compromise(~skI.1:skey);
rule (modulo E) compromiseskIskey_0_111111111111112[color=#ffffff, issapicrule,
                                                    role='Process']:
   [ State_111111111111112( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ) ]
  -->
   [ State_1111111111111121( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ) ]

// process: in('Comp');
rule (modulo E) inComp_0_1111111111111121[color=#5a4080, issapicrule, role='compromise']:
   [ State_1111111111111121( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ), In( 'Comp' ) ]
  -->
   [ State_11111111111111211( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ) ]

// process: event Compromise( pk(~skI.1:skey), 'Comp' );
rule (modulo E) eventCompromisepkskIskeyComp_0_11111111111111211[color=#5a4080,
                                                                 issapicrule, role='compromise']:
   [ State_11111111111111211( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ) ]
  --[ Compromise( pk(~skI.1), 'Comp' ) ]->
   [ State_111111111111112111( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ) ]

// process: out(~skI.1:skey);
rule (modulo E) outskIskey_0_111111111111112111[color=#5a4080, issapicrule, role='compromise']:
   [ State_111111111111112111( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ) ]
  -->
   [
   State_1111111111111121111( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ), Out( ~skI.1 )
   ]

// process: 0
rule (modulo E) p_0_1111111111111121111[color=#5a4080,
                                        issapicrule, role='compromise']:
   [ State_1111111111111121111( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ) ] --> [ ]

// process: compromiseDH(~kI.1);
rule (modulo E) compromiseDHkI_0_11111111111112[color=#ffffff, issapicrule, role='Process']:
   [ State_11111111111112( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ) ]
  -->
   [ State_111111111111121( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ) ]

// process: in('Comp');
rule (modulo E) inComp_0_111111111111121[color=#464080, issapicrule, role='compromiseDH']:
   [ State_111111111111121( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ), In( 'Comp' ) ]
  -->
   [ State_1111111111111211( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ) ]

// process: event Compromise( 'g'^~kI.1, 'Comp' );
rule (modulo E) eventCompromisegkIComp_0_1111111111111211[color=#464080,
                                                          issapicrule, role='compromiseDH']:
   [ State_1111111111111211( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ) ]
  --[ Compromise( 'g'^~kI.1, 'Comp' ) ]->
   [ State_11111111111112111( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ) ]

// process: event Leak( ~kI.1 );
rule (modulo E) eventLeakkI_0_11111111111112111[color=#464080, issapicrule,
                                                role='compromiseDH']:
   [ State_11111111111112111( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ) ]
  --[ Leak( ~kI.1 ) ]->
   [ State_111111111111121111( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ) ]

// process: out(~kI.1);
rule (modulo E) outkI_0_111111111111121111[color=#464080, issapicrule, role='compromiseDH']:
   [ State_111111111111121111( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ) ]
  -->
   [ State_1111111111111211111( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ), Out( ~kI.1 )
   ]

// process: 0
rule (modulo E) p_0_1111111111111211111[color=#464080,
                                        issapicrule, role='compromiseDH']:
   [ State_1111111111111211111( ~kI.1, ~kR.1, ~skI.1, ~skR.1 ) ] --> [ ]

restriction predicate_eq:
  "∀ #i a b. (Pred_Eq( a, b ) @ #i) ⇒ (a = b)"
  // safety formula

restriction predicate_not_eq:
  "∀ #i a b. (Pred_Not_Eq( a, b ) @ #i) ⇒ (¬(a = b))"
  // safety formula

restriction single_session:
  "∀ #i #j. ((Init( ) @ #i) ∧ (Init( ) @ #j)) ⇒ (#i = #j)"
  // safety formula

/* All wellformedness checks were successful. */


end
#end_spthy
