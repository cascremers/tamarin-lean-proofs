-- The theory of `examples/sapic/fast/SCADA/opc_ua_secure_conversation.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `opc_ua_secure_conversation.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory OPC_UA_Secure_Communication

begin

// Function signature and definition of the equational theory E

builtins: multiset
functions: fst/1, h/1, mac/2, pair/2, sdec/2, senc/2, snd/1, true/0,
           verifyMac/3
equations:
    fst(<x.1, x.2>) = x.1,
    sdec(senc(x.1, x.2), x.2) = x.1,
    snd(<x.1, x.2>) = x.2,
    verifyMac(mac(m, sk), m, sk) = true

heuristic: p

section{* The OPC UA Secure Conversation protocol *}

restriction A_Counter_Increases:
  "∀ A B seq1 seq2 #i #j.
    (((Seq_Sent( A, B, seq1 ) @ #i) ∧ (Seq_Sent( A, B, seq2 ) @ #j)) ∧
     (#i < #j)) ⇒
    (∃ dif. seq2 = (dif++seq1))"

restriction A_Counter_No_Reuse:
  "∀ A B seq #i #j.
    ((Seq_Sent( A, B, seq ) @ #i) ∧ (Seq_Sent( A, B, seq ) @ #j)) ⇒
    (#i = #j)"
  // safety formula

restriction B_Counter_Counter_Increases:
  "∀ A B seq1 seq2 #i #j.
    (((Seq_Recv( A, B, seq1 ) @ #i) ∧ (Seq_Recv( A, B, seq2 ) @ #j)) ∧
     (#i < #j)) ⇒
    (∃ dif. seq2 = (dif++seq1))"

restriction B_Counter_No_Reuse:
  "∀ A B seq #i #j.
    ((Seq_Recv( A, B, seq ) @ #i) ∧ (Seq_Recv( A, B, seq ) @ #j)) ⇒
    (#i = #j)"
  // safety formula

lemma Executable:
  exists-trace "∃ A B m #i. Recv( A, B, m ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ A B m #i. (Recv( A, B, m ) @ #i)"
*/
by sorry

lemma all_received_were_sent:
  all-traces
  "∀ A B m #i.
    (Recv( A, B, m ) @ #i) ⇒ (∃ #k. (Sent( A, B, m ) @ #k) ∧ (#k < #i))"
/*
guarded formula characterizing all counter-examples:
"∃ A B m #i.
  (Recv( A, B, m ) @ #i) ∧ ∀ #k. (Sent( A, B, m ) @ #k) ⇒ ¬(#k < #i)"
*/
by sorry

lemma all_received_were_sent_injective:
  all-traces
  "∀ A B t #i.
    (Recv( A, B, t ) @ #i) ⇒
    (∃ #j.
      ((Sent( A, B, t ) @ #j) ∧ (#j < #i)) ∧
      (¬(∃ A2 B2 #i2. (Recv( A2, B2, t ) @ #i2) ∧ (¬(#i2 = #i)))))"
/*
guarded formula characterizing all counter-examples:
"∃ A B t #i.
  (Recv( A, B, t ) @ #i)
 ∧
  ∀ #j.
   (Sent( A, B, t ) @ #j)
  ⇒
   ((¬(#j < #i)) ∨ (∃ A2 B2 #i2. (Recv( A2, B2, t ) @ #i2) ∧ ¬(#i2 = #i)))"
*/
by sorry

lemma order:
  all-traces
  "∀ A B m m2 #i #j.
    (((Recv( A, B, m ) @ #i) ∧ (Recv( A, B, m2 ) @ #j)) ∧ (#i < #j)) ⇒
    (∃ #k #l.
      ((Sent( A, B, m ) @ #k) ∧ (Sent( A, B, m2 ) @ #l)) ∧ (#k < #l))"
/*
guarded formula characterizing all counter-examples:
"∃ A B m m2 #i #j.
  (Recv( A, B, m ) @ #i) ∧ (Recv( A, B, m2 ) @ #j)
 ∧
  (#i < #j) ∧
  (∀ #k #l. (Sent( A, B, m ) @ #k) ∧ (Sent( A, B, m2 ) @ #l) ⇒ ¬(#k < #l))"
*/
by sorry

lemma delivery_wo_order:
  all-traces
  "∀ A B m #i.
    (Sent( A, B, m ) @ #i) ⇒ (∃ #k. (Recv( A, B, m ) @ #k) ∧ (#i < #k))"
/*
guarded formula characterizing all counter-examples:
"∃ A B m #i.
  (Sent( A, B, m ) @ #i) ∧ ∀ #k. (Recv( A, B, m ) @ #k) ⇒ ¬(#i < #k)"
*/
by sorry

lemma delivery_order:
  all-traces
  "∀ A B m m2 #i #j.
    (((Sent( A, B, m ) @ #i) ∧ (Sent( A, B, m2 ) @ #j)) ∧ (#i < #j)) ⇒
    (∃ #k #l.
      ((Recv( A, B, m ) @ #k) ∧ (Recv( A, B, m2 ) @ #l)) ∧ (#k < #l))"
/*
guarded formula characterizing all counter-examples:
"∃ A B m m2 #i #j.
  (Sent( A, B, m ) @ #i) ∧ (Sent( A, B, m2 ) @ #j)
 ∧
  (#i < #j) ∧
  (∀ #k #l. (Recv( A, B, m ) @ #k) ∧ (Recv( A, B, m2 ) @ #l) ⇒ ¬(#k < #l))"
*/
by sorry

// process: !
rule (modulo E) MessageIDRule[color=#ffffff, issapicrule,
                              role='Process']:
   [ Fr( ~mid_ ) ] --> [ MID_Receiver( ~mid_ ), MID_Sender( ~mid_ ) ]

// process: !
rule (modulo E) Init[color=#ffffff, issapicrule,
                     role='Process']:
   [ ] --[ Init( ) ]-> [ !Semistate_1( ) ]

// process: !
rule (modulo E) A_0_111111[color=#804046, issapicrule,
                           role='A']:
   [ State_111111( ~prog_1, a.1, b.1, kEnc.1, kSign.1 ) ]
  --[ ProgressTo_1111111( ~prog_1 ) ]->
   [ !Semistate_11111111( ~prog_1, a.1, b.1, kEnc.1, kSign.1 ) ]

// process: !
rule (modulo E) p_1_1111111[color=#804046, issapicrule,
                            role='A']:
   [
   Fr( ~prog_11111111 ),
   !Semistate_11111111( ~prog_1, a.1, b.1, kEnc.1, kSign.1 )
   ]
  --[ ProgressFrom_11111111( ~prog_11111111 ) ]->
   [ State_11111111( ~prog_1, ~prog_11111111, a.1, b.1, kEnc.1, kSign.1 ) ]

// process: lock <a.1, b.1>;
rule (modulo E) lockab_0_11111111[color=#804046, issapicrule, role='A']:
   [
   State_11111111( ~prog_1, ~prog_11111111, a.1, b.1, kEnc.1, kSign.1 ),
   Fr( lock )
   ]
  --[
  ProgressTo_111111111( ~prog_11111111 ), Lock_0( '0', lock, <a.1, b.1> ),
  Lock( '0', lock, <a.1, b.1> )
  ]->
   [
   State_111111111( ~prog_1, ~prog_11111111, lock, a.1, b.1, kEnc.1, kSign.1
   )
   ]

// process: in('c',seq.1);
rule (modulo E) incseq_0_111111111[color=#804046, issapicrule, role='A']:
   [
   Fr( ~prog_1111111111 ),
   State_111111111( ~prog_1, ~prog_11111111, lock, a.1, b.1, kEnc.1, kSign.1
   ),
   In( <'c', seq.1> )
   ]
  --[
  ProgressFrom_1111111111( ~prog_1111111111 ), ChannelIn( <'c', seq.1> )
  ]->
   [
   State_1111111111( ~prog_1, ~prog_11111111, ~prog_1111111111, lock, a.1,
                     b.1, kEnc.1, kSign.1, seq.1
   )
   ]

// process: new m.1;
rule (modulo E) eventSeqSentabseq_0_1111111111[color=#804046, issapicrule, role='A']:
   [
   State_1111111111( ~prog_1, ~prog_11111111, ~prog_1111111111, lock, a.1,
                     b.1, kEnc.1, kSign.1, seq.1
   ),
   Fr( m.1 )
   ]
  --[ Seq_Sent( a.1, b.1, seq.1 ) ]->
   [
   State_111111111111( ~prog_1, ~prog_11111111, ~prog_1111111111, lock, a.1,
                       b.1, kEnc.1, kSign.1, m.1, seq.1
   )
   ]

// process: event Sent( a.1, b.1, m.1 );
rule (modulo E) eventSentabm_0_111111111111[color=#804046, issapicrule, role='A']:
   [
   State_111111111111( ~prog_1, ~prog_11111111, ~prog_1111111111, lock, a.1,
                       b.1, kEnc.1, kSign.1, m.1, seq.1
   )
   ]
  --[ Sent( a.1, b.1, m.1 ) ]->
   [
   State_1111111111111( ~prog_1, ~prog_11111111, ~prog_1111111111, lock,
                        a.1, b.1, kEnc.1, kSign.1, m.1, seq.1
   )
   ]

// process: out('r',<$MH, $SH, senc(<seq.1, m.1, $pad, mac(<$MH, $SH, seq.1, m.1, $pad>, kSign.1) >, kEnc.1) >);
rule (modulo E) outrMHSHsencseqmpadmacMHSHseqmpadkSignkEnc_0_1111111111111[color=#804046,
                                                                           issapicrule, role='A']:
   [
   MID_Sender( ~mid_1111111111111 ),
   State_1111111111111( ~prog_1, ~prog_11111111, ~prog_1111111111, lock,
                        a.1, b.1, kEnc.1, kSign.1, m.1, seq.1
   )
   ]
  --[
  Send( ~mid_1111111111111,
        <$MH, $SH, 
         senc(<seq.1, m.1, $pad, mac(<$MH, $SH, seq.1, m.1, $pad>, kSign.1)>,
              kEnc.1)
        >
  )
  ]->
   [
   Out( <$MH, $SH, 
         senc(<seq.1, m.1, $pad, mac(<$MH, $SH, seq.1, m.1, $pad>, kSign.1)>,
              kEnc.1)
        >
   ),
   State_11111111111111( $MH, $SH, $pad, ~prog_1, ~prog_11111111,
                         ~prog_1111111111, lock, a.1, b.1, kEnc.1, kSign.1, m.1, seq.1
   )
   ]

// process: 0
rule (modulo E) unlockab_0_11111111111111[color=#804046,
                                          issapicrule, role='A']:
   [
   State_11111111111111( $MH, $SH, $pad, ~prog_1, ~prog_11111111,
                         ~prog_1111111111, lock, a.1, b.1, kEnc.1, kSign.1, m.1, seq.1
   )
   ]
  --[
  ProgressTo_111111111111111( ~prog_1111111111 ),
  Unlock_0( '0', lock, <a.1, b.1> ), Unlock( '0', lock, <a.1, b.1> )
  ]->
   [ ]

// process: |
rule (modulo E) p_1_[color=#ffffff, issapicrule,
                     role='Process']:
   [
   Fr( ~prog_1 ), !Semistate_1( ), Fr( a.1 ), Fr( b.1 ), Fr( kSign.1 ),
   Fr( kEnc.1 )
   ]
  --[ ProgressFrom_1( ~prog_1 ) ]->
   [
   State_111111( ~prog_1, a.1, b.1, kEnc.1, kSign.1 ),
   State_111112( ~prog_1, a.1, b.1, kEnc.1, kSign.1 )
   ]

// process: !
rule (modulo E) B_0_111112[color=#628040, issapicrule,
                           role='B']:
   [ State_111112( ~prog_1, a.1, b.1, kEnc.1, kSign.1 ) ]
  --[ ProgressTo_1111121( ~prog_1 ) ]->
   [ !Semistate_11111211( ~prog_1, a.1, b.1, kEnc.1, kSign.1 ) ]

// process: !
rule (modulo E) p_1_1111121[color=#628040, issapicrule,
                            role='B']:
   [
   Fr( ~prog_11111211 ),
   !Semistate_11111211( ~prog_1, a.1, b.1, kEnc.1, kSign.1 )
   ]
  --[ ProgressFrom_11111211( ~prog_11111211 ) ]->
   [ State_11111211( ~prog_1, ~prog_11111211, a.1, b.1, kEnc.1, kSign.1 ) ]

// process: lock <b.1, a.1>;
rule (modulo E) lockba_0_11111211[color=#628040, issapicrule, role='B']:
   [
   State_11111211( ~prog_1, ~prog_11111211, a.1, b.1, kEnc.1, kSign.1 ),
   Fr( lock.1 )
   ]
  --[
  ProgressTo_111112111( ~prog_11111211 ),
  Lock_1( '1', lock.1, <b.1, a.1> ), Lock( '1', lock.1, <b.1, a.1> )
  ]->
   [
   State_111112111( ~prog_1, ~prog_11111211, a.1, b.1, kEnc.1, kSign.1,
                    lock.1
   )
   ]

// process: in('r',<MH.1, SH.1, senc(<seq.2, m.2, pad.1, xmac.1>, =kEnc.1)>);
rule (modulo E) inrMHSHsencseqmpadxmackEnc_0_111112111[color=#628040,
                                                       issapicrule, role='B']:
   [
   Fr( ~prog_1111121111 ),
   State_111112111( ~prog_1, ~prog_11111211, a.1, b.1, kEnc.1, kSign.1,
                    lock.1
   ),
   In( <MH.1, SH.1, senc(<seq.2, m.2, pad.1, xmac.1>, kEnc.1)> ),
   MID_Receiver( ~mid_111112111 )
   ]
  --[
  ProgressFrom_1111121111( ~prog_1111121111 ),
  Receive( ~mid_111112111,
           <MH.1, SH.1, senc(<seq.2, m.2, pad.1, xmac.1>, kEnc.1)>
  )
  ]->
   [
   State_1111121111( ~prog_1, ~prog_11111211, ~prog_1111121111, MH.1, SH.1,
                     a.1, b.1, kEnc.1, kSign.1, lock.1, pad.1, xmac.1, m.2, seq.2
   )
   ]

// process: if xmac.1=mac(<MH.1, SH.1, seq.2, m.2, pad.1>, kSign.1)
rule (modulo E) ifxmacmacMHSHseqmpadkSign_0_1111121111[color=#628040,
                                                       issapicrule, role='B']:
   [
   State_1111121111( ~prog_1, ~prog_11111211, ~prog_1111121111, MH.1, SH.1,
                     a.1, b.1, kEnc.1, kSign.1, lock.1, pad.1, xmac.1, m.2, seq.2
   )
   ]
  --[ Pred_Eq( xmac.1, mac(<MH.1, SH.1, seq.2, m.2, pad.1>, kSign.1) ) ]->
   [
   State_11111211111( ~prog_1, ~prog_11111211, ~prog_1111121111, MH.1, SH.1,
                      a.1, b.1, kEnc.1, kSign.1, lock.1, pad.1, xmac.1, m.2, seq.2
   )
   ]

// process: event Seq_Recv( a.1, b.1, seq.2 );
rule (modulo E) eventSeqRecvabseq_0_11111211111[color=#628040, issapicrule,
                                                role='B']:
   [
   State_11111211111( ~prog_1, ~prog_11111211, ~prog_1111121111, MH.1, SH.1,
                      a.1, b.1, kEnc.1, kSign.1, lock.1, pad.1, xmac.1, m.2, seq.2
   )
   ]
  --[ Seq_Recv( a.1, b.1, seq.2 ) ]->
   [
   State_111112111111( ~prog_1, ~prog_11111211, ~prog_1111121111, MH.1,
                       SH.1, a.1, b.1, kEnc.1, kSign.1, lock.1, pad.1, xmac.1, m.2, seq.2
   )
   ]

// process: event Recv( a.1, b.1, m.2 );
rule (modulo E) eventRecvabm_0_111112111111[color=#628040, issapicrule, role='B']:
   [
   State_111112111111( ~prog_1, ~prog_11111211, ~prog_1111121111, MH.1,
                       SH.1, a.1, b.1, kEnc.1, kSign.1, lock.1, pad.1, xmac.1, m.2, seq.2
   )
   ]
  --[ Recv( a.1, b.1, m.2 ) ]->
   [
   State_1111121111111( ~prog_1, ~prog_11111211, ~prog_1111121111, MH.1,
                        SH.1, a.1, b.1, kEnc.1, kSign.1, lock.1, pad.1, xmac.1, m.2, seq.2
   )
   ]

// process: 0
rule (modulo E) unlockba_0_1111121111111[color=#628040,
                                         issapicrule, role='B']:
   [
   State_1111121111111( ~prog_1, ~prog_11111211, ~prog_1111121111, MH.1,
                        SH.1, a.1, b.1, kEnc.1, kSign.1, lock.1, pad.1, xmac.1, m.2, seq.2
   )
   ]
  --[
  ProgressTo_11111211111111( ~prog_1111121111 ),
  Unlock_1( '1', lock.1, <b.1, a.1> ), Unlock( '1', lock.1, <b.1, a.1> )
  ]->
   [ ]

// process: 0
rule (modulo E) ifxmacmacMHSHseqmpadkSign_1_1111121111[color=#628040, issapicrule, role='B']:
   [
   State_1111121111( ~prog_1, ~prog_11111211, ~prog_1111121111, MH.1, SH.1,
                     a.1, b.1, kEnc.1, kSign.1, lock.1, pad.1, xmac.1, m.2, seq.2
   )
   ]
  --[
  ProgressTo_11111211112( ~prog_1111121111 ),
  Pred_Not_Eq( xmac.1, mac(<MH.1, SH.1, seq.2, m.2, pad.1>, kSign.1) )
  ]->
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

restriction Progress_1_to_1111111:
  "∀ prog_1 #t.
    (ProgressFrom_1( prog_1 ) @ #t) ⇒
    (∃ #t.1. ProgressTo_1111111( prog_1 ) @ #t.1)"

restriction Progress_1_to_1111121:
  "∀ prog_1 #t.
    (ProgressFrom_1( prog_1 ) @ #t) ⇒
    (∃ #t.1. ProgressTo_1111121( prog_1 ) @ #t.1)"

restriction Progress_11111111_to_111111111:
  "∀ prog_11111111 #t.
    (ProgressFrom_11111111( prog_11111111 ) @ #t) ⇒
    (∃ #t.1. ProgressTo_111111111( prog_11111111 ) @ #t.1)"

restriction Progress_1111111111_to_111111111111111:
  "∀ prog_1111111111 #t.
    (ProgressFrom_1111111111( prog_1111111111 ) @ #t) ⇒
    (∃ #t.1. ProgressTo_111111111111111( prog_1111111111 ) @ #t.1)"

restriction Progress_11111211_to_111112111:
  "∀ prog_11111211 #t.
    (ProgressFrom_11111211( prog_11111211 ) @ #t) ⇒
    (∃ #t.1. ProgressTo_111112111( prog_11111211 ) @ #t.1)"

restriction Progress_1111121111_to_11111211111111_or_11111211112:
  "∀ prog_1111121111 #t.
    (ProgressFrom_1111121111( prog_1111121111 ) @ #t) ⇒
    ((∃ #t.1. ProgressTo_11111211111111( prog_1111121111 ) @ #t.1) ∨
     (∃ #t.1. ProgressTo_11111211112( prog_1111121111 ) @ #t.1))"

restriction progressInit:
  "∃ #t. Init( ) @ #t"

restriction reliable:
  "∀ #i x y.
    (Send( x, y ) @ #i) ⇒ (∃ #j. (Receive( x, y ) @ #j) ∧ (#i < #j))"

/* All wellformedness checks were successful. */


end
#end_spthy

#tamarin_dylean OPC_UA_Secure_Communication.deep as OPC_UA_Secure_Communication.Replay
