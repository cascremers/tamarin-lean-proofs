-- The theory of `examples/sapic/export/LAKE/lake-edhoc.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `lake-edhoc.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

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

lemma secretR [reuse]:
  all-traces
  "¬(∃ pkI pkR k4 #i #j #l.
      ((AcceptR( pkI, pkR, k4 ) @ #i) ∧ (!KU( k4 ) @ #j)) ∧
      (Honnest( pkI, 'Init' ) @ #l))"
/*
guarded formula characterizing all counter-examples:
"∃ pkI pkR k4 #i #j #l.
  (AcceptR( pkI, pkR, k4 ) @ #i) ∧
  (!KU( k4 ) @ #j) ∧
  (Honnest( pkI, 'Init' ) @ #l)"
*/
by sorry

lemma secretI [reuse]:
  all-traces
  "¬(∃ pkI pkR k3 k4 #i #j #l.
      ((AcceptI( pkI, pkR, k3, k4 ) @ #i) ∧ (!KU( k4 ) @ #j)) ∧
      (Honnest( pkR, 'Resp' ) @ #l))"
/*
guarded formula characterizing all counter-examples:
"∃ pkI pkR k3 k4 #i #j #l.
  (AcceptI( pkI, pkR, k3, k4 ) @ #i) ∧
  (!KU( k4 ) @ #j) ∧
  (Honnest( pkR, 'Resp' ) @ #l)"
*/
by sorry

lemma executableR:
  exists-trace "∃ pkI pkR k3 #i. AcceptR( pkI, pkR, k3 ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ pkI pkR k3 #i. (AcceptR( pkI, pkR, k3 ) @ #i)"
*/
by sorry

lemma executableI:
  exists-trace "∃ pkI pkR k3 k4 #i. AcceptI( pkI, pkR, k3, k4 ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ pkI pkR k3 k4 #i. (AcceptI( pkI, pkR, k3, k4 ) @ #i)"
*/
by sorry

lemma executableIhonnest:
  exists-trace
  "∃ pkI pkR k3 k4 #i #l.
    (AcceptI( pkI, pkR, k3, k4 ) @ #i) ∧ (Honnest( pkR, 'Resp' ) @ #l)"
/*
guarded formula characterizing all satisfying traces:
"∃ pkI pkR k3 k4 #i #l.
  (AcceptI( pkI, pkR, k3, k4 ) @ #i) ∧ (Honnest( pkR, 'Resp' ) @ #l)"
*/
by sorry

lemma executableRhonnest:
  exists-trace
  "∃ pkI pkR k4 #i #l.
    (AcceptR( pkI, pkR, k4 ) @ #i) ∧ (Honnest( pkI, 'Init' ) @ #l)"
/*
guarded formula characterizing all satisfying traces:
"∃ pkI pkR k4 #i #l.
  (AcceptR( pkI, pkR, k4 ) @ #i) ∧ (Honnest( pkI, 'Init' ) @ #l)"
*/
by sorry

lemma false_dishonnestnoauthRI:
  all-traces
  "∀ pkI pkR k4 #i.
    (AcceptR( pkI, pkR, k4 ) @ #i) ⇒
    (∃ #j k3. (#j < #i) ∧ (AcceptI( pkI, pkR, k3, k4 ) @ #j))"
/*
guarded formula characterizing all counter-examples:
"∃ pkI pkR k4 #i.
  (AcceptR( pkI, pkR, k4 ) @ #i)
 ∧
  ∀ #j k3. (AcceptI( pkI, pkR, k3, k4 ) @ #j) ⇒ ¬(#j < #i)"
*/
by sorry

lemma false_dishonnestnoauthIR:
  all-traces
  "∀ pkI pkR k3 k4 #i.
    (AcceptI( pkI, pkR, k3, k4 ) @ #i) ⇒
    (∃ #j. (#j < #i) ∧ (DerivedR( pkR, k3 ) @ #j))"
/*
guarded formula characterizing all counter-examples:
"∃ pkI pkR k3 k4 #i.
  (AcceptI( pkI, pkR, k3, k4 ) @ #i)
 ∧
  ∀ #j. (DerivedR( pkR, k3 ) @ #j) ⇒ ¬(#j < #i)"
*/
by sorry

lemma honnestauthRI:
  all-traces
  "∀ pkI pkR k4 #i #l.
    ((AcceptR( pkI, pkR, k4 ) @ #i) ∧ (Honnest( pkI, 'Init' ) @ #l)) ⇒
    (∃ #j k3. (#j < #i) ∧ (AcceptI( pkI, pkR, k3, k4 ) @ #j))"
/*
guarded formula characterizing all counter-examples:
"∃ pkI pkR k4 #i #l.
  (AcceptR( pkI, pkR, k4 ) @ #i) ∧ (Honnest( pkI, 'Init' ) @ #l)
 ∧
  ∀ #j k3. (AcceptI( pkI, pkR, k3, k4 ) @ #j) ⇒ ¬(#j < #i)"
*/
by sorry

lemma honnestauthIR:
  all-traces
  "∀ pkI pkR k3 k4 #i #l.
    ((AcceptI( pkI, pkR, k3, k4 ) @ #i) ∧ (Honnest( pkR, 'Resp' ) @ #l)) ⇒
    (∃ #j. (#j < #i) ∧ (DerivedR( pkR, k3 ) @ #j))"
/*
guarded formula characterizing all counter-examples:
"∃ pkI pkR k3 k4 #i #l.
  (AcceptI( pkI, pkR, k3, k4 ) @ #i) ∧ (Honnest( pkR, 'Resp' ) @ #l)
 ∧
  ∀ #j. (DerivedR( pkR, k3 ) @ #j) ⇒ ¬(#j < #i)"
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

// process: out(<pk(~skR.1:skey), pk(~skI.1:skey)>);
rule (modulo E) outpkskRskeypkskIskey_0_111[color=#ffffff, issapicrule,
                                            role='Process']:
   [ State_111( ~skI.1, ~skR.1 ) ]
  -->
   [ State_1111( ~skI.1, ~skR.1 ), Out( <pk(~skR.1), pk(~skI.1)> ) ]

// process: event Honnest( pk(~skR.1:skey), 'Resp' );
rule (modulo E) eventHonnestpkskRskeyResp_0_1111[color=#ffffff,
                                                 issapicrule, role='Process']:
   [ State_1111( ~skI.1, ~skR.1 ) ]
  --[ Honnest( pk(~skR.1), 'Resp' ) ]->
   [ State_11111( ~skI.1, ~skR.1 ) ]

// process: event Honnest( pk(~skI.1:skey), 'Init' );
rule (modulo E) eventHonnestpkskIskeyInit_0_11111[color=#ffffff,
                                                  issapicrule, role='Process']:
   [ State_11111( ~skI.1, ~skR.1 ) ]
  --[ Honnest( pk(~skI.1), 'Init' ) ]->
   [ State_111111( ~skI.1, ~skR.1 ) ]

// process: !
rule (modulo E) p_0_111111[color=#ffffff, issapicrule,
                           role='Process']:
   [ State_111111( ~skI.1, ~skR.1 ) ]
  -->
   [ !Semistate_1111111( ~skI.1, ~skR.1 ) ]

// process: !
rule (modulo E) p_1_111111[color=#ffffff, issapicrule,
                           role='Process']:
   [ !Semistate_1111111( ~skI.1, ~skR.1 ) ]
  -->
   [ State_1111111( ~skI.1, ~skR.1 ) ]

// process: |
rule (modulo E) p_0_1111111[color=#ffffff, issapicrule,
                            role='Process']:
   [ State_1111111( ~skI.1, ~skR.1 ) ]
  -->
   [ State_11111111( ~skI.1, ~skR.1 ), State_11111112( ~skI.1, ~skR.1 ) ]

// process: I2(~skI.1:skey);
rule (modulo E) IskIskey_0_11111111[color=#ffffff, issapicrule, role='Process']:
   [ State_11111111( ~skI.1, ~skR.1 ) ]
  -->
   [ State_111111111( ~skI.1, ~skR.1 ) ]

// process: new ~a.1;
rule (modulo E) newa_0_111111111[color=#774080,
                                 issapicrule, role='I2']:
   [ State_111111111( ~skI.1, ~skR.1 ), Fr( ~a.1 ) ]
  -->
   [ State_1111111111( ~a.1, ~skI.1, ~skR.1 ) ]

// process: out(<'m2', 'g'^~a.1, 'C_I', 'AD'>);
rule (modulo E) outmgaCIAD_0_1111111111[color=#774080, issapicrule,
                                        role='I2']:
   [ State_1111111111( ~a.1, ~skI.1, ~skR.1 ) ]
  -->
   [
   State_11111111111( ~a.1, ~skI.1, ~skR.1 ),
   Out( <'m2', 'g'^~a.1, 'C_I', 'AD'> )
   ]

// process: in(<'C_I', gB.1, rC_R.1, cypher_2.1>);
rule (modulo E) inCIgBrCRcypher_0_11111111111[color=#774080, issapicrule,
                                              role='I2']:
   [
   State_11111111111( ~a.1, ~skI.1, ~skR.1 ),
   In( <'C_I', gB.1, rC_R.1, cypher_2.1> )
   ]
  -->
   [ State_111111111111( ~a.1, ~skI.1, ~skR.1, cypher_2.1, gB.1, rC_R.1 ) ]

// process: let plaintext_2.1=sdec(cypher_2.1, hkdfexpand(hkdfextract('null', gB.1^~a.1), <hash(<'m2', 'g'^~a.1, 'C_I', 'AD', 'C_I', gB.1, rC_R.1>), 'TagK_2e'>))
rule (modulo E) letplaintextsdeccypherhkdfexpandhkdfextractnullgBahashmgaCIADCIgBrCRTagKe_0_111111111111[color=#774080,
                                                                                                         issapicrule,
                                                                                                         role='I2']:
   [ State_111111111111( ~a.1, ~skI.1, ~skR.1, cypher_2.1, gB.1, rC_R.1 ) ]
  -->
   [
   Let_1111111111111( <cypher_2.1, 
                       hkdfexpand(hkdfextract('null', gB.1^~a.1),
                                  <hash(<'m2', 'g'^~a.1, 'C_I', 'AD', 'C_I', gB.1, rC_R.1>), 'TagK_2e'>)
                      >,
                      ~a.1, ~skI.1, ~skR.1, cypher_2.1, gB.1, rC_R.1
   )
   ]

// process: let plaintext_2.1=sdec(cypher_2.1, hkdfexpand(hkdfextract('null', gB.1^~a.1), <hash(<'m2', 'g'^~a.1, 'C_I', 'AD', 'C_I', gB.1, rC_R.1>), 'TagK_2e'>))
rule (modulo E) letplaintextsdeccypherhkdfexpandhkdfextractnullgBahashmgaCIADCIgBrCRTagKe_1_111111111111[color=#774080,
                                                                                                         no_derivcheck,
                                                                                                         issapicrule,
                                                                                                         role='I2']:
   [
   Let_1111111111111( <senc(x.3, x.4), x.4>, ~a.1, ~skI.1, ~skR.1,
                      cypher_2.1, gB.1, rC_R.1
   )
   ]
  -->
   [
   Let_11111111111101( x.3, ~a.1, ~skI.1, ~skR.1, cypher_2.1, gB.1, rC_R.1 )
   ]

// process: let plaintext_2.1=sdec(cypher_2.1, hkdfexpand(hkdfextract('null', gB.1^~a.1), <hash(<'m2', 'g'^~a.1, 'C_I', 'AD', 'C_I', gB.1, rC_R.1>), 'TagK_2e'>))
rule (modulo E) letplaintextsdeccypherhkdfexpandhkdfextractnullgBahashmgaCIADCIgBrCRTagKe_2_111111111111[color=#774080,
                                                                                                         issapicrule,
                                                                                                         role='I2']:
   [
   Let_11111111111101( plaintext_2.1, ~a.1, ~skI.1, ~skR.1, cypher_2.1,
                       gB.1, rC_R.1
   )
   ]
  -->
   [
   State_1111111111111( ~a.1, ~skI.1, ~skR.1, cypher_2.1, gB.1,
                        plaintext_2.1, rC_R.1
   )
   ]

// process: let <pkR.1, signed.1, rAD_2.1>=plaintext_2.1
rule (modulo E) letpkRsignedrADplaintext_0_1111111111111[color=#774080,
                                                         issapicrule, role='I2']:
   [
   State_1111111111111( ~a.1, ~skI.1, ~skR.1, cypher_2.1, gB.1,
                        plaintext_2.1, rC_R.1
   )
   ]
  -->
   [
   Let_11111111111111( plaintext_2.1, ~a.1, ~skI.1, ~skR.1, cypher_2.1,
                       gB.1, plaintext_2.1, rC_R.1
   )
   ]

// process: let <pkR.1, signed.1, rAD_2.1>=plaintext_2.1
rule (modulo E) letpkRsignedrADplaintext_1_1111111111111[color=#774080,
                                                         issapicrule, role='I2']:
   [
   Let_11111111111111( <pkR.1, signed.1, rAD_2.1>, ~a.1, ~skI.1, ~skR.1,
                       cypher_2.1, gB.1, plaintext_2.1, rC_R.1
   )
   ]
  -->
   [
   State_11111111111111( ~a.1, ~skI.1, ~skR.1, cypher_2.1, gB.1, pkR.1,
                         plaintext_2.1, rAD_2.1, rC_R.1, signed.1
   )
   ]

// process: if verify(signed.1, <pkR.1, hash(<'m2', 'g'^~a.1, 'C_I', 'AD', 'C_I', gB.1, rC_R.1>), rAD_2.1, senc(<hash(<'m2', 'g'^~a.1, 'C_I', 'AD', 'C_I', gB.1, rC_R.1>), pkR.1, rAD_2.1>, hkdfexpand(hkdfextract('null', gB.1^~a.1), <hash(<'m2', 'g'^~a.1, 'C_I', 'AD', 'C_I', gB.1, rC_R.1>), 'TagK_2m'>)) >, pkR.1)=true
rule (modulo E) ifverifysignedpkRhashmgaCIADCIgBrCRrADsenchashmgaCIADCIgBrCRpkRrADhkdfexpandhkdfextractnullgBahashmgaCIADCIgBrCRTagKmpkRtrue_0_11111111111111[color=#774080,
                                                                                                                                                              issapicrule,
                                                                                                                                                              role='I2']:
   [
   State_11111111111111( ~a.1, ~skI.1, ~skR.1, cypher_2.1, gB.1, pkR.1,
                         plaintext_2.1, rAD_2.1, rC_R.1, signed.1
   )
   ]
  --[
  Pred_Eq( verify(signed.1,
                  <pkR.1, hash(<'m2', 'g'^~a.1, 'C_I', 'AD', 'C_I', gB.1, rC_R.1>), 
                   rAD_2.1, 
                   senc(<hash(<'m2', 'g'^~a.1, 'C_I', 'AD', 'C_I', gB.1, rC_R.1>), pkR.1, 
                         rAD_2.1>,
                        hkdfexpand(hkdfextract('null', gB.1^~a.1),
                                   <hash(<'m2', 'g'^~a.1, 'C_I', 'AD', 'C_I', gB.1, rC_R.1>), 'TagK_2m'>))
                  >,
                  pkR.1),
           true
  )
  ]->
   [
   State_111111111111111( ~a.1, ~skI.1, ~skR.1, cypher_2.1, gB.1, pkR.1,
                          plaintext_2.1, rAD_2.1, rC_R.1, signed.1
   )
   ]

// process: if verify(signed.1, <pkR.1, hash(<'m2', 'g'^~a.1, 'C_I', 'AD', 'C_I', gB.1, rC_R.1>), rAD_2.1, senc(<hash(<'m2', 'g'^~a.1, 'C_I', 'AD', 'C_I', gB.1, rC_R.1>), pkR.1, rAD_2.1>, hkdfexpand(hkdfextract('null', gB.1^~a.1), <hash(<'m2', 'g'^~a.1, 'C_I', 'AD', 'C_I', gB.1, rC_R.1>), 'TagK_2m'>)) >, pkR.1)=true
rule (modulo E) ifverifysignedpkRhashmgaCIADCIgBrCRrADsenchashmgaCIADCIgBrCRpkRrADhkdfexpandhkdfextractnullgBahashmgaCIADCIgBrCRTagKmpkRtrue_1_11111111111111[color=#774080,
                                                                                                                                                              issapicrule,
                                                                                                                                                              role='I2']:
   [
   State_11111111111111( ~a.1, ~skI.1, ~skR.1, cypher_2.1, gB.1, pkR.1,
                         plaintext_2.1, rAD_2.1, rC_R.1, signed.1
   )
   ]
  --[
  Pred_Not_Eq( verify(signed.1,
                      <pkR.1, hash(<'m2', 'g'^~a.1, 'C_I', 'AD', 'C_I', gB.1, rC_R.1>), 
                       rAD_2.1, 
                       senc(<hash(<'m2', 'g'^~a.1, 'C_I', 'AD', 'C_I', gB.1, rC_R.1>), pkR.1, 
                             rAD_2.1>,
                            hkdfexpand(hkdfextract('null', gB.1^~a.1),
                                       <hash(<'m2', 'g'^~a.1, 'C_I', 'AD', 'C_I', gB.1, rC_R.1>), 'TagK_2m'>))
                      >,
                      pkR.1),
               true
  )
  ]->
   [
   State_111111111111112( ~a.1, ~skI.1, ~skR.1, cypher_2.1, gB.1, pkR.1,
                          plaintext_2.1, rAD_2.1, rC_R.1, signed.1
   )
   ]

// process: event AcceptI( pk(~skI.1:skey), pkR.1, hkdfextract('null', gB.1^~a.1), hkdfextract('null', gB.1^~a.1) );
rule (modulo E) eventAcceptIpkskIskeypkRhkdfextractnullgBahkdfextractnullgBa_0_111111111111111[color=#774080,
                                                                                               issapicrule,
                                                                                               role='I2']:
   [
   State_111111111111111( ~a.1, ~skI.1, ~skR.1, cypher_2.1, gB.1, pkR.1,
                          plaintext_2.1, rAD_2.1, rC_R.1, signed.1
   )
   ]
  --[
  AcceptI( pk(~skI.1), pkR.1, hkdfextract('null', gB.1^~a.1),
           hkdfextract('null', gB.1^~a.1)
  )
  ]->
   [
   State_1111111111111111( ~a.1, ~skI.1, ~skR.1, cypher_2.1, gB.1, pkR.1,
                           plaintext_2.1, rAD_2.1, rC_R.1, signed.1
   )
   ]

// process: out(<rC_R.1, senc(<pk(~skI.1:skey), sign(<pk(~skI.1:skey), hash(<hash(<'m2', 'g'^~a.1, 'C_I', 'AD', 'C_I', gB.1, rC_R.1>), cypher_2.1, rC_R.1>), 'AD_3', senc(< hash(<hash(<'m2', 'g'^~a.1, 'C_I', 'AD', 'C_I', gB.1, rC_R.1>), cypher_2.1, rC_R.1>), pk(~skI.1:skey), 'AD_3'>, hkdfexpand(hkdfextract('null', gB.1^~a.1), < hash(<hash(<'m2', 'g'^~a.1, 'C_I', 'AD', 'C_I', gB.1, rC_R.1>), cypher_2.1, rC_R.1>), 'TagK_3m'>)) >, ~skI.1:skey), 'AD_3'>, hkdfexpand(hkdfextract('null', gB.1^~a.1), < hash(<hash(<'m2', 'g'^~a.1, 'C_I', 'AD', 'C_I', gB.1, rC_R.1>), cypher_2.1, rC_R.1>), 'TagK_3ae'>)), 'AD_3'>);
rule (modulo E) outrCRsencpkskIskeysignpkskIskeyhashhashmgaCIADCIgBrCRcypherrCRADsenchashhashmgaCIADCIgBrCRcypherrCRpkskIskeyADhkdfexpandhkdfextractnullgBahashhashmgaCIADCIgBrCRcypherrCRTagKmskIskeyADhkdfexpandhkdfextractnullgBahashhashmgaCIADCIgBrCRcypherrCRTagKaeAD_0_1111111111111111[color=#774080,
                                                                                                                                                                                                                                                                                               issapicrule,
                                                                                                                                                                                                                                                                                               role='I2']:
   [
   State_1111111111111111( ~a.1, ~skI.1, ~skR.1, cypher_2.1, gB.1, pkR.1,
                           plaintext_2.1, rAD_2.1, rC_R.1, signed.1
   )
   ]
  -->
   [
   State_11111111111111111( ~a.1, ~skI.1, ~skR.1, cypher_2.1, gB.1, pkR.1,
                            plaintext_2.1, rAD_2.1, rC_R.1, signed.1
   ),
   Out( <rC_R.1, 
         senc(<pk(~skI.1), 
               sign(<pk(~skI.1), 
                     hash(<hash(<'m2', 'g'^~a.1, 'C_I', 'AD', 'C_I', gB.1, rC_R.1>), 
                           cypher_2.1, rC_R.1>), 
                     'AD_3', 
                     senc(<
                           hash(<hash(<'m2', 'g'^~a.1, 'C_I', 'AD', 'C_I', gB.1, rC_R.1>), 
                                 cypher_2.1, rC_R.1>), 
                           pk(~skI.1), 'AD_3'>,
                          hkdfexpand(hkdfextract('null', gB.1^~a.1),
                                     <
                                      hash(<hash(<'m2', 'g'^~a.1, 'C_I', 'AD', 'C_I', gB.1, rC_R.1>), 
                                            cypher_2.1, rC_R.1>), 
                                      'TagK_3m'>))
                    >,
                    ~skI.1), 
               'AD_3'>,
              hkdfexpand(hkdfextract('null', gB.1^~a.1),
                         <
                          hash(<hash(<'m2', 'g'^~a.1, 'C_I', 'AD', 'C_I', gB.1, rC_R.1>), 
                                cypher_2.1, rC_R.1>), 
                          'TagK_3ae'>)), 
         'AD_3'>
   )
   ]

// process: 0
rule (modulo E) p_0_11111111111111111[color=#774080,
                                      issapicrule, role='I2']:
   [
   State_11111111111111111( ~a.1, ~skI.1, ~skR.1, cypher_2.1, gB.1, pkR.1,
                            plaintext_2.1, rAD_2.1, rC_R.1, signed.1
   )
   ]
  -->
   [ ]

// process: 0
rule (modulo E) p_0_111111111111112[color=#774080,
                                    issapicrule, role='I2']:
   [
   State_111111111111112( ~a.1, ~skI.1, ~skR.1, cypher_2.1, gB.1, pkR.1,
                          plaintext_2.1, rAD_2.1, rC_R.1, signed.1
   )
   ]
  -->
   [ ]

// process: R(~skR.1:skey);
rule (modulo E) RskRskey_0_11111112[color=#ffffff, issapicrule, role='Process']:
   [ State_11111112( ~skI.1, ~skR.1 ) ]
  -->
   [ State_111111121( ~skI.1, ~skR.1 ) ]

// process: in(<mcorr.1, gA.2, rC_I.1, rAD.1>);
rule (modulo E) inmcorrgArCIrAD_0_111111121[color=#408073, issapicrule,
                                            role='R']:
   [ State_111111121( ~skI.1, ~skR.1 ), In( <mcorr.1, gA.2, rC_I.1, rAD.1> )
   ]
  -->
   [ State_1111111211( ~skI.1, ~skR.1, mcorr.1, rAD.1, rC_I.1, gA.2 ) ]

// process: new ~b.1;
rule (modulo E) newb_0_1111111211[color=#408073,
                                  issapicrule, role='R']:
   [
   State_1111111211( ~skI.1, ~skR.1, mcorr.1, rAD.1, rC_I.1, gA.2 ),
   Fr( ~b.1 )
   ]
  -->
   [ State_11111112111( ~b.1, ~skI.1, ~skR.1, mcorr.1, rAD.1, rC_I.1, gA.2 )
   ]

// process: if mcorr.1='m1'
rule (modulo E) ifmcorrm_0_11111112111[color=#408073, issapicrule, role='R']:
   [ State_11111112111( ~b.1, ~skI.1, ~skR.1, mcorr.1, rAD.1, rC_I.1, gA.2 )
   ]
  --[ Pred_Eq( mcorr.1, 'm1' ) ]->
   [
   State_111111121111( ~b.1, ~skI.1, ~skR.1, mcorr.1, rAD.1, rC_I.1, gA.2 )
   ]

// process: if mcorr.1='m1'
rule (modulo E) ifmcorrm_1_11111112111[color=#408073, issapicrule, role='R']:
   [ State_11111112111( ~b.1, ~skI.1, ~skR.1, mcorr.1, rAD.1, rC_I.1, gA.2 )
   ]
  --[ Pred_Not_Eq( mcorr.1, 'm1' ) ]->
   [
   State_111111121112( ~b.1, ~skI.1, ~skR.1, mcorr.1, rAD.1, rC_I.1, gA.2 )
   ]

// process: out('notimplementedyet');
rule (modulo E) outnotimplementedyet_0_111111121111[color=#408073, issapicrule,
                                                    role='R']:
   [
   State_111111121111( ~b.1, ~skI.1, ~skR.1, mcorr.1, rAD.1, rC_I.1, gA.2 )
   ]
  -->
   [
   State_1111111211111( ~b.1, ~skI.1, ~skR.1, mcorr.1, rAD.1, rC_I.1, gA.2
   ),
   Out( 'notimplementedyet' )
   ]

// process: 0
rule (modulo E) p_0_1111111211111[color=#408073,
                                  issapicrule, role='R']:
   [
   State_1111111211111( ~b.1, ~skI.1, ~skR.1, mcorr.1, rAD.1, rC_I.1, gA.2 )
   ]
  -->
   [ ]

// process: event DerivedR( pk(~skR.1:skey), hkdfextract('null', gA.2^~b.1) );
rule (modulo E) eventDerivedRpkskRskeyhkdfextractnullgAb_0_111111121112[color=#408073,
                                                                        issapicrule, role='R']:
   [
   State_111111121112( ~b.1, ~skI.1, ~skR.1, mcorr.1, rAD.1, rC_I.1, gA.2 )
   ]
  --[ DerivedR( pk(~skR.1), hkdfextract('null', gA.2^~b.1) ) ]->
   [
   State_1111111211121( ~b.1, ~skI.1, ~skR.1, mcorr.1, rAD.1, rC_I.1, gA.2 )
   ]

// process: out(<rC_I.1, 'g'^~b.1, 'C_R', senc(<pk(~skR.1:skey), sign(<pk(~skR.1:skey), hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 'g'^~b.1, 'C_R'>), 'AD_2', senc(< hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 'g'^~b.1, 'C_R'>), pk(~skR.1:skey), 'AD_2'>, hkdfexpand(hkdfextract('null', gA.2^~b.1), <hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 'g'^~b.1, 'C_R'>), 'TagK_2m'>)) >, ~skR.1:skey), 'AD_2'>, hkdfexpand(hkdfextract('null', gA.2^~b.1), <hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 'g'^~b.1, 'C_R'>), 'TagK_2e'>)) >);
rule (modulo E) outrCIgbCRsencpkskRskeysignpkskRskeyhashmcorrgArCIrADrCIgbCRADsenchashmcorrgArCIrADrCIgbCRpkskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKmskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKe_0_1111111211121[color=#408073,
                                                                                                                                                                                                                                                                 issapicrule,
                                                                                                                                                                                                                                                                 role='R']:
   [
   State_1111111211121( ~b.1, ~skI.1, ~skR.1, mcorr.1, rAD.1, rC_I.1, gA.2 )
   ]
  -->
   [
   State_11111112111211( ~b.1, ~skI.1, ~skR.1, mcorr.1, rAD.1, rC_I.1, gA.2
   ),
   Out( <rC_I.1, 'g'^~b.1, 'C_R', 
         senc(<pk(~skR.1), 
               sign(<pk(~skR.1), 
                     hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 'g'^~b.1, 'C_R'>), 'AD_2', 
                     senc(<hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 'g'^~b.1, 'C_R'>), 
                           pk(~skR.1), 'AD_2'>,
                          hkdfexpand(hkdfextract('null', gA.2^~b.1),
                                     <hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 'g'^~b.1, 'C_R'>), 'TagK_2m'
                                     >))
                    >,
                    ~skR.1), 
               'AD_2'>,
              hkdfexpand(hkdfextract('null', gA.2^~b.1),
                         <hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 'g'^~b.1, 'C_R'>), 'TagK_2e'
                         >))
        >
   )
   ]

// process: in(<'C_R', cypher_3.1, rAD_3.1>);
rule (modulo E) inCRcypherrAD_0_11111112111211[color=#408073, issapicrule,
                                               role='R']:
   [
   State_11111112111211( ~b.1, ~skI.1, ~skR.1, mcorr.1, rAD.1, rC_I.1, gA.2
   ),
   In( <'C_R', cypher_3.1, rAD_3.1> )
   ]
  -->
   [
   State_111111121112111( ~b.1, ~skI.1, ~skR.1, cypher_3.1, mcorr.1, rAD.1,
                          rAD_3.1, rC_I.1, gA.2
   )
   ]

// process: let plaintext_3.1=sdec(cypher_3.1, hkdfexpand(hkdfextract('null', gA.2^~b.1), < hash(< hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 'g'^~b.1, 'C_R'>), senc(<pk(~skR.1:skey), sign(<pk(~skR.1:skey), hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 'g'^~b.1, 'C_R'>), 'AD_2', senc(< hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 'g'^~b.1, 'C_R' >), pk(~skR.1:skey), 'AD_2'>, hkdfexpand(hkdfextract('null', gA.2^~b.1), < hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 'g'^~b.1, 'C_R'>), 'TagK_2m'>)) >, ~skR.1:skey), 'AD_2'>, hkdfexpand(hkdfextract('null', gA.2^~b.1), < hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 'g'^~b.1, 'C_R' >), 'TagK_2e'>)), 'C_R'>), 'TagK_3ae'>))
rule (modulo E) letplaintextsdeccypherhkdfexpandhkdfextractnullgAbhashhashmcorrgArCIrADrCIgbCRsencpkskRskeysignpkskRskeyhashmcorrgArCIrADrCIgbCRADsenchashmcorrgArCIrADrCIgbCRpkskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKmskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKeCRTagKae_0_111111121112111[color=#408073,
                                                                                                                                                                                                                                                                                                                                               issapicrule,
                                                                                                                                                                                                                                                                                                                                               role='R']:
   [
   State_111111121112111( ~b.1, ~skI.1, ~skR.1, cypher_3.1, mcorr.1, rAD.1,
                          rAD_3.1, rC_I.1, gA.2
   )
   ]
  -->
   [
   Let_1111111211121111( <cypher_3.1, 
                          hkdfexpand(hkdfextract('null', gA.2^~b.1),
                                     <
                                      hash(<hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 'g'^~b.1, 'C_R'>), 
                                            senc(<pk(~skR.1), 
                                                  sign(<pk(~skR.1), 
                                                        hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 'g'^~b.1, 
                                                              'C_R'>), 
                                                        'AD_2', 
                                                        senc(<
                                                              hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 
                                                                    'g'^~b.1, 'C_R'>), 
                                                              pk(~skR.1), 'AD_2'>,
                                                             hkdfexpand(hkdfextract('null', gA.2^~b.1),
                                                                        <
                                                                         hash(<mcorr.1, gA.2, rC_I.1, rAD.1, 
                                                                               rC_I.1, 'g'^~b.1, 'C_R'>), 
                                                                         'TagK_2m'>))
                                                       >,
                                                       ~skR.1), 
                                                  'AD_2'>,
                                                 hkdfexpand(hkdfextract('null', gA.2^~b.1),
                                                            <
                                                             hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 
                                                                   'g'^~b.1, 'C_R'>), 
                                                             'TagK_2e'>)), 
                                            'C_R'>), 
                                      'TagK_3ae'>)
                         >,
                         ~b.1, ~skI.1, ~skR.1, cypher_3.1, mcorr.1, rAD.1, rAD_3.1, rC_I.1, gA.2
   )
   ]

// process: let plaintext_3.1=sdec(cypher_3.1, hkdfexpand(hkdfextract('null', gA.2^~b.1), < hash(< hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 'g'^~b.1, 'C_R'>), senc(<pk(~skR.1:skey), sign(<pk(~skR.1:skey), hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 'g'^~b.1, 'C_R'>), 'AD_2', senc(< hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 'g'^~b.1, 'C_R' >), pk(~skR.1:skey), 'AD_2'>, hkdfexpand(hkdfextract('null', gA.2^~b.1), < hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 'g'^~b.1, 'C_R'>), 'TagK_2m'>)) >, ~skR.1:skey), 'AD_2'>, hkdfexpand(hkdfextract('null', gA.2^~b.1), < hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 'g'^~b.1, 'C_R' >), 'TagK_2e'>)), 'C_R'>), 'TagK_3ae'>))
rule (modulo E) letplaintextsdeccypherhkdfexpandhkdfextractnullgAbhashhashmcorrgArCIrADrCIgbCRsencpkskRskeysignpkskRskeyhashmcorrgArCIrADrCIgbCRADsenchashmcorrgArCIrADrCIgbCRpkskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKmskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKeCRTagKae_1_111111121112111[color=#408073,
                                                                                                                                                                                                                                                                                                                                               no_derivcheck,
                                                                                                                                                                                                                                                                                                                                               issapicrule,
                                                                                                                                                                                                                                                                                                                                               role='R']:
   [
   Let_1111111211121111( <senc(x.3, x.4), x.4>, ~b.1, ~skI.1, ~skR.1,
                         cypher_3.1, mcorr.1, rAD.1, rAD_3.1, rC_I.1, gA.2
   )
   ]
  -->
   [
   Let_11111112111211101( x.3, ~b.1, ~skI.1, ~skR.1, cypher_3.1, mcorr.1,
                          rAD.1, rAD_3.1, rC_I.1, gA.2
   )
   ]

// process: let plaintext_3.1=sdec(cypher_3.1, hkdfexpand(hkdfextract('null', gA.2^~b.1), < hash(< hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 'g'^~b.1, 'C_R'>), senc(<pk(~skR.1:skey), sign(<pk(~skR.1:skey), hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 'g'^~b.1, 'C_R'>), 'AD_2', senc(< hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 'g'^~b.1, 'C_R' >), pk(~skR.1:skey), 'AD_2'>, hkdfexpand(hkdfextract('null', gA.2^~b.1), < hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 'g'^~b.1, 'C_R'>), 'TagK_2m'>)) >, ~skR.1:skey), 'AD_2'>, hkdfexpand(hkdfextract('null', gA.2^~b.1), < hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 'g'^~b.1, 'C_R' >), 'TagK_2e'>)), 'C_R'>), 'TagK_3ae'>))
rule (modulo E) letplaintextsdeccypherhkdfexpandhkdfextractnullgAbhashhashmcorrgArCIrADrCIgbCRsencpkskRskeysignpkskRskeyhashmcorrgArCIrADrCIgbCRADsenchashmcorrgArCIrADrCIgbCRpkskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKmskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKeCRTagKae_2_111111121112111[color=#408073,
                                                                                                                                                                                                                                                                                                                                               issapicrule,
                                                                                                                                                                                                                                                                                                                                               role='R']:
   [
   Let_11111112111211101( plaintext_3.1, ~b.1, ~skI.1, ~skR.1, cypher_3.1,
                          mcorr.1, rAD.1, rAD_3.1, rC_I.1, gA.2
   )
   ]
  -->
   [
   State_1111111211121111( ~b.1, ~skI.1, ~skR.1, cypher_3.1, mcorr.1,
                           plaintext_3.1, rAD.1, rAD_3.1, rC_I.1, gA.2
   )
   ]

// process: let <pkI.1, Signed3.2, =rAD_3.1>=plaintext_3.1
rule (modulo E) letpkISignedrADplaintext_0_1111111211121111[color=#408073,
                                                            issapicrule, role='R']:
   [
   State_1111111211121111( ~b.1, ~skI.1, ~skR.1, cypher_3.1, mcorr.1,
                           plaintext_3.1, rAD.1, rAD_3.1, rC_I.1, gA.2
   )
   ]
  -->
   [
   Let_11111112111211111( plaintext_3.1, ~b.1, ~skI.1, ~skR.1, cypher_3.1,
                          mcorr.1, plaintext_3.1, rAD.1, rAD_3.1, rC_I.1, gA.2
   )
   ]

// process: let <pkI.1, Signed3.2, =rAD_3.1>=plaintext_3.1
rule (modulo E) letpkISignedrADplaintext_1_1111111211121111[color=#408073,
                                                            issapicrule, role='R']:
   [
   Let_11111112111211111( <pkI.1, Signed3.2, rAD_3.1>, ~b.1, ~skI.1, ~skR.1,
                          cypher_3.1, mcorr.1, plaintext_3.1, rAD.1, rAD_3.1, rC_I.1, gA.2
   )
   ]
  -->
   [
   State_11111112111211111( ~b.1, ~skI.1, ~skR.1, cypher_3.1, mcorr.1,
                            pkI.1, plaintext_3.1, rAD.1, rAD_3.1, rC_I.1, Signed3.2, gA.2
   )
   ]

// process: if verify(Signed3.2, <pkI.1, hash(< hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 'g'^~b.1, 'C_R'>), senc(<pk(~skR.1:skey), sign(<pk(~skR.1:skey), hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 'g'^~b.1, 'C_R'>), 'AD_2', senc(< hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 'g'^~b.1, 'C_R'>), pk(~skR.1:skey), 'AD_2'>, hkdfexpand(hkdfextract('null', gA.2^~b.1), < hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 'g'^~b.1, 'C_R'>), 'TagK_2m'>)) >, ~skR.1:skey), 'AD_2'>, hkdfexpand(hkdfextract('null', gA.2^~b.1), <hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 'g'^~b.1, 'C_R'>), 'TagK_2e'>)), 'C_R'>), rAD_3.1, senc(< hash(< hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 'g'^~b.1, 'C_R'>), senc(<pk(~skR.1:skey), sign(<pk(~skR.1:skey), hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 'g'^~b.1, 'C_R'>), 'AD_2', senc(< hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 'g'^~b.1, 'C_R' >), pk(~skR.1:skey), 'AD_2'>, hkdfexpand(hkdfextract('null', gA.2^~b.1), < hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 'g'^~b.1, 'C_R'>), 'TagK_2m'>)) >, ~skR.1:skey), 'AD_2'>, hkdfexpand(hkdfextract('null', gA.2^~b.1), <hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 'g'^~b.1, 'C_R'>), 'TagK_2e'>)), 'C_R'>), pkI.1, rAD_3.1>, hkdfexpand(hkdfextract('null', gA.2^~b.1), < hash(< hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 'g'^~b.1, 'C_R'>), senc(<pk(~skR.1:skey), sign(<pk(~skR.1:skey), hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 'g'^~b.1, 'C_R'>), 'AD_2', senc(< hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 'g'^~b.1, 'C_R'>), pk(~skR.1:skey), 'AD_2'>, hkdfexpand(hkdfextract('null', gA.2^~b.1), < hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 'g'^~b.1, 'C_R'>), 'TagK_2m'>)) >, ~skR.1:skey), 'AD_2'>, hkdfexpand(hkdfextract('null', gA.2^~b.1), < hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 'g'^~b.1, 'C_R'>), 'TagK_2e'>)), 'C_R'>), 'TagK_3m'>)) >, pkI.1)=true
rule (modulo E) ifverifySignedpkIhashhashmcorrgArCIrADrCIgbCRsencpkskRskeysignpkskRskeyhashmcorrgArCIrADrCIgbCRADsenchashmcorrgArCIrADrCIgbCRpkskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKmskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKeCRrADsenchashhashmcorrgArCIrADrCIgbCRsencpkskRskeysignpkskRskeyhashmcorrgArCIrADrCIgbCRADsenchashmcorrgArCIrADrCIgbCRpkskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKmskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKeCRpkIrADhkdfexpandhkdfextractnullgAbhashhashmcorrgArCIrADrCIgbCRsencpkskRskeysignpkskRskeyhashmcorrgArCIrADrCIgbCRADsenchashmcorrgArCIrADrCIgbCRpkskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKmskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKeCRTagKmpkItrue_0_11111112111211111[color=#408073,
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                       issapicrule,
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                       role='R']:
   [
   State_11111112111211111( ~b.1, ~skI.1, ~skR.1, cypher_3.1, mcorr.1,
                            pkI.1, plaintext_3.1, rAD.1, rAD_3.1, rC_I.1, Signed3.2, gA.2
   )
   ]
  --[
  Pred_Eq( verify(Signed3.2,
                  <pkI.1, 
                   hash(<hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 'g'^~b.1, 'C_R'>), 
                         senc(<pk(~skR.1), 
                               sign(<pk(~skR.1), 
                                     hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 'g'^~b.1, 'C_R'>), 'AD_2', 
                                     senc(<hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 'g'^~b.1, 'C_R'>), 
                                           pk(~skR.1), 'AD_2'>,
                                          hkdfexpand(hkdfextract('null', gA.2^~b.1),
                                                     <
                                                      hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 'g'^~b.1, 
                                                            'C_R'>), 
                                                      'TagK_2m'>))
                                    >,
                                    ~skR.1), 
                               'AD_2'>,
                              hkdfexpand(hkdfextract('null', gA.2^~b.1),
                                         <hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 'g'^~b.1, 'C_R'>), 
                                          'TagK_2e'>)), 
                         'C_R'>), 
                   rAD_3.1, 
                   senc(<
                         hash(<hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 'g'^~b.1, 'C_R'>), 
                               senc(<pk(~skR.1), 
                                     sign(<pk(~skR.1), 
                                           hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 'g'^~b.1, 'C_R'>), 
                                           'AD_2', 
                                           senc(<
                                                 hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 'g'^~b.1, 'C_R'
                                                      >), 
                                                 pk(~skR.1), 'AD_2'>,
                                                hkdfexpand(hkdfextract('null', gA.2^~b.1),
                                                           <
                                                            hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 
                                                                  'g'^~b.1, 'C_R'>), 
                                                            'TagK_2m'>))
                                          >,
                                          ~skR.1), 
                                     'AD_2'>,
                                    hkdfexpand(hkdfextract('null', gA.2^~b.1),
                                               <
                                                hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 'g'^~b.1, 'C_R'
                                                     >), 
                                                'TagK_2e'>)), 
                               'C_R'>), 
                         pkI.1, rAD_3.1>,
                        hkdfexpand(hkdfextract('null', gA.2^~b.1),
                                   <
                                    hash(<hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 'g'^~b.1, 'C_R'>), 
                                          senc(<pk(~skR.1), 
                                                sign(<pk(~skR.1), 
                                                      hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 'g'^~b.1, 
                                                            'C_R'>), 
                                                      'AD_2', 
                                                      senc(<
                                                            hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 
                                                                  'g'^~b.1, 'C_R'>), 
                                                            pk(~skR.1), 'AD_2'>,
                                                           hkdfexpand(hkdfextract('null', gA.2^~b.1),
                                                                      <
                                                                       hash(<mcorr.1, gA.2, rC_I.1, rAD.1, 
                                                                             rC_I.1, 'g'^~b.1, 'C_R'>), 
                                                                       'TagK_2m'>))
                                                     >,
                                                     ~skR.1), 
                                                'AD_2'>,
                                               hkdfexpand(hkdfextract('null', gA.2^~b.1),
                                                          <
                                                           hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 
                                                                 'g'^~b.1, 'C_R'>), 
                                                           'TagK_2e'>)), 
                                          'C_R'>), 
                                    'TagK_3m'>))
                  >,
                  pkI.1),
           true
  )
  ]->
   [
   State_111111121112111111( ~b.1, ~skI.1, ~skR.1, cypher_3.1, mcorr.1,
                             pkI.1, plaintext_3.1, rAD.1, rAD_3.1, rC_I.1, Signed3.2, gA.2
   )
   ]

// process: if verify(Signed3.2, <pkI.1, hash(< hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 'g'^~b.1, 'C_R'>), senc(<pk(~skR.1:skey), sign(<pk(~skR.1:skey), hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 'g'^~b.1, 'C_R'>), 'AD_2', senc(< hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 'g'^~b.1, 'C_R'>), pk(~skR.1:skey), 'AD_2'>, hkdfexpand(hkdfextract('null', gA.2^~b.1), < hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 'g'^~b.1, 'C_R'>), 'TagK_2m'>)) >, ~skR.1:skey), 'AD_2'>, hkdfexpand(hkdfextract('null', gA.2^~b.1), <hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 'g'^~b.1, 'C_R'>), 'TagK_2e'>)), 'C_R'>), rAD_3.1, senc(< hash(< hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 'g'^~b.1, 'C_R'>), senc(<pk(~skR.1:skey), sign(<pk(~skR.1:skey), hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 'g'^~b.1, 'C_R'>), 'AD_2', senc(< hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 'g'^~b.1, 'C_R' >), pk(~skR.1:skey), 'AD_2'>, hkdfexpand(hkdfextract('null', gA.2^~b.1), < hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 'g'^~b.1, 'C_R'>), 'TagK_2m'>)) >, ~skR.1:skey), 'AD_2'>, hkdfexpand(hkdfextract('null', gA.2^~b.1), <hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 'g'^~b.1, 'C_R'>), 'TagK_2e'>)), 'C_R'>), pkI.1, rAD_3.1>, hkdfexpand(hkdfextract('null', gA.2^~b.1), < hash(< hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 'g'^~b.1, 'C_R'>), senc(<pk(~skR.1:skey), sign(<pk(~skR.1:skey), hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 'g'^~b.1, 'C_R'>), 'AD_2', senc(< hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 'g'^~b.1, 'C_R'>), pk(~skR.1:skey), 'AD_2'>, hkdfexpand(hkdfextract('null', gA.2^~b.1), < hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 'g'^~b.1, 'C_R'>), 'TagK_2m'>)) >, ~skR.1:skey), 'AD_2'>, hkdfexpand(hkdfextract('null', gA.2^~b.1), < hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 'g'^~b.1, 'C_R'>), 'TagK_2e'>)), 'C_R'>), 'TagK_3m'>)) >, pkI.1)=true
rule (modulo E) ifverifySignedpkIhashhashmcorrgArCIrADrCIgbCRsencpkskRskeysignpkskRskeyhashmcorrgArCIrADrCIgbCRADsenchashmcorrgArCIrADrCIgbCRpkskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKmskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKeCRrADsenchashhashmcorrgArCIrADrCIgbCRsencpkskRskeysignpkskRskeyhashmcorrgArCIrADrCIgbCRADsenchashmcorrgArCIrADrCIgbCRpkskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKmskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKeCRpkIrADhkdfexpandhkdfextractnullgAbhashhashmcorrgArCIrADrCIgbCRsencpkskRskeysignpkskRskeyhashmcorrgArCIrADrCIgbCRADsenchashmcorrgArCIrADrCIgbCRpkskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKmskRskeyADhkdfexpandhkdfextractnullgAbhashmcorrgArCIrADrCIgbCRTagKeCRTagKmpkItrue_1_11111112111211111[color=#408073,
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                       issapicrule,
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                       role='R']:
   [
   State_11111112111211111( ~b.1, ~skI.1, ~skR.1, cypher_3.1, mcorr.1,
                            pkI.1, plaintext_3.1, rAD.1, rAD_3.1, rC_I.1, Signed3.2, gA.2
   )
   ]
  --[
  Pred_Not_Eq( verify(Signed3.2,
                      <pkI.1, 
                       hash(<hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 'g'^~b.1, 'C_R'>), 
                             senc(<pk(~skR.1), 
                                   sign(<pk(~skR.1), 
                                         hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 'g'^~b.1, 'C_R'>), 
                                         'AD_2', 
                                         senc(<hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 'g'^~b.1, 'C_R'>), 
                                               pk(~skR.1), 'AD_2'>,
                                              hkdfexpand(hkdfextract('null', gA.2^~b.1),
                                                         <
                                                          hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 
                                                                'g'^~b.1, 'C_R'>), 
                                                          'TagK_2m'>))
                                        >,
                                        ~skR.1), 
                                   'AD_2'>,
                                  hkdfexpand(hkdfextract('null', gA.2^~b.1),
                                             <hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 'g'^~b.1, 'C_R'>), 
                                              'TagK_2e'>)), 
                             'C_R'>), 
                       rAD_3.1, 
                       senc(<
                             hash(<hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 'g'^~b.1, 'C_R'>), 
                                   senc(<pk(~skR.1), 
                                         sign(<pk(~skR.1), 
                                               hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 'g'^~b.1, 'C_R'>), 
                                               'AD_2', 
                                               senc(<
                                                     hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 'g'^~b.1, 
                                                           'C_R'>), 
                                                     pk(~skR.1), 'AD_2'>,
                                                    hkdfexpand(hkdfextract('null', gA.2^~b.1),
                                                               <
                                                                hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 
                                                                      'g'^~b.1, 'C_R'>), 
                                                                'TagK_2m'>))
                                              >,
                                              ~skR.1), 
                                         'AD_2'>,
                                        hkdfexpand(hkdfextract('null', gA.2^~b.1),
                                                   <
                                                    hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 'g'^~b.1, 
                                                          'C_R'>), 
                                                    'TagK_2e'>)), 
                                   'C_R'>), 
                             pkI.1, rAD_3.1>,
                            hkdfexpand(hkdfextract('null', gA.2^~b.1),
                                       <
                                        hash(<hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 'g'^~b.1, 'C_R'>), 
                                              senc(<pk(~skR.1), 
                                                    sign(<pk(~skR.1), 
                                                          hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 
                                                                'g'^~b.1, 'C_R'>), 
                                                          'AD_2', 
                                                          senc(<
                                                                hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 
                                                                      'g'^~b.1, 'C_R'>), 
                                                                pk(~skR.1), 'AD_2'>,
                                                               hkdfexpand(hkdfextract('null', gA.2^~b.1),
                                                                          <
                                                                           hash(<mcorr.1, gA.2, rC_I.1, 
                                                                                 rAD.1, rC_I.1, 'g'^~b.1, 
                                                                                 'C_R'>), 
                                                                           'TagK_2m'>))
                                                         >,
                                                         ~skR.1), 
                                                    'AD_2'>,
                                                   hkdfexpand(hkdfextract('null', gA.2^~b.1),
                                                              <
                                                               hash(<mcorr.1, gA.2, rC_I.1, rAD.1, rC_I.1, 
                                                                     'g'^~b.1, 'C_R'>), 
                                                               'TagK_2e'>)), 
                                              'C_R'>), 
                                        'TagK_3m'>))
                      >,
                      pkI.1),
               true
  )
  ]->
   [
   State_111111121112111112( ~b.1, ~skI.1, ~skR.1, cypher_3.1, mcorr.1,
                             pkI.1, plaintext_3.1, rAD.1, rAD_3.1, rC_I.1, Signed3.2, gA.2
   )
   ]

// process: event AcceptR( pkI.1, pk(~skR.1:skey), hkdfextract('null', gA.2^~b.1) );
rule (modulo E) eventAcceptRpkIpkskRskeyhkdfextractnullgAb_0_111111121112111111[color=#408073,
                                                                                issapicrule, role='R']:
   [
   State_111111121112111111( ~b.1, ~skI.1, ~skR.1, cypher_3.1, mcorr.1,
                             pkI.1, plaintext_3.1, rAD.1, rAD_3.1, rC_I.1, Signed3.2, gA.2
   )
   ]
  --[ AcceptR( pkI.1, pk(~skR.1), hkdfextract('null', gA.2^~b.1) ) ]->
   [
   State_1111111211121111111( ~b.1, ~skI.1, ~skR.1, cypher_3.1, mcorr.1,
                              pkI.1, plaintext_3.1, rAD.1, rAD_3.1, rC_I.1, Signed3.2, gA.2
   )
   ]

// process: 0
rule (modulo E) p_0_1111111211121111111[color=#408073,
                                        issapicrule, role='R']:
   [
   State_1111111211121111111( ~b.1, ~skI.1, ~skR.1, cypher_3.1, mcorr.1,
                              pkI.1, plaintext_3.1, rAD.1, rAD_3.1, rC_I.1, Signed3.2, gA.2
   )
   ]
  -->
   [ ]

// process: 0
rule (modulo E) p_0_111111121112111112[color=#408073,
                                       issapicrule, role='R']:
   [
   State_111111121112111112( ~b.1, ~skI.1, ~skR.1, cypher_3.1, mcorr.1,
                             pkI.1, plaintext_3.1, rAD.1, rAD_3.1, rC_I.1, Signed3.2, gA.2
   )
   ]
  -->
   [ ]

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

#tamarin_dylean edhoc.deep as edhoc.Replay
