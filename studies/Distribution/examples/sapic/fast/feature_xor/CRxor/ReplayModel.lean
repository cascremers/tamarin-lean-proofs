-- The theory of `examples/sapic/fast/feature-xor/CRxor.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `CRxor.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory CRXOR

begin

// Function signature and definition of the equational theory E

builtins: xor
functions: fst/1, h/1, pair/2, snd/1
equations: fst(<x.1, x.2>) = x.1, snd(<x.1, x.2>) = x.2

heuristic: p

lemma alive:
  all-traces "∀ x y #i. (Alive( x, y ) @ #i) ⇒ (∃ #j. Response( y ) @ #j)"
/*
guarded formula characterizing all counter-examples:
"∃ x y #i. (Alive( x, y ) @ #i) ∧ ∀ #j. (Response( y ) @ #j) ⇒ ⊥"
*/
by sorry

lemma recentalive_tag:
  exists-trace
  "¬(∀ x y #i.
      (Alive( x, y ) @ #i) ⇒
      (∃ #j #k.
        (((Challenge( x ) @ #k) ∧ (Response( y ) @ #j)) ∧ (#k < #j)) ∧
        (#j < #i)))"
/*
guarded formula characterizing all satisfying traces:
"∃ x y #i.
  (Alive( x, y ) @ #i)
 ∧
  ∀ #j #k.
   (Challenge( x ) @ #k) ∧ (Response( y ) @ #j)
  ⇒
   ((¬(#k < #j)) ∨ (¬(#j < #i)))"
*/
by sorry

lemma executable:
  exists-trace
  "∃ x y #i #j.
    (((Alive( x, y ) @ #i) ∧ (Response( y ) @ #j)) ∧
     (¬(∃ #k. (Response( y ) @ #k) ∧ (¬(#j = #k))))) ∧
    (¬(∃ #l. NeqForExec( x, x ) @ #l))"
/*
guarded formula characterizing all satisfying traces:
"∃ x y #i #j.
  (Alive( x, y ) @ #i) ∧ (Response( y ) @ #j)
 ∧
  (∀ #k. (Response( y ) @ #k) ⇒ #j = #k) ∧
  (∀ #l. (NeqForExec( x, x ) @ #l) ⇒ ⊥)"
*/
by sorry

// process: new ~k.1;
rule (modulo E) Init[color=#ffffff, issapicrule,
                     role='Process']:
   [ ] --[ Init( ) ]-> [ State_( ) ]

// process: new ~k.1;
rule (modulo E) newk_0_[color=#ffffff, issapicrule,
                        role='Process']:
   [ State_( ), Fr( ~k.1 ) ] --> [ State_1( ~k.1 ) ]

// process: !
rule (modulo E) p_0_1[color=#ffffff, issapicrule,
                      role='Process']:
   [ State_1( ~k.1 ) ] --> [ !Semistate_11( ~k.1 ) ]

// process: !
rule (modulo E) p_1_1[color=#ffffff, issapicrule,
                      role='Process']:
   [ !Semistate_11( ~k.1 ) ] --> [ State_11( ~k.1 ) ]

// process: |
rule (modulo E) p_0_11[color=#ffffff, issapicrule,
                       role='Process']:
   [ State_11( ~k.1 ) ] --> [ State_111( ~k.1 ), State_112( ~k.1 ) ]

// process: Initiator();
rule (modulo E) Initiator_0_111[color=#ffffff,
                                issapicrule, role='Process']:
   [ State_111( ~k.1 ) ] --> [ State_1111( ~k.1 ) ]

// process: new ~na.1;
rule (modulo E) newna_0_1111[color=#80404f,
                             issapicrule, role='Initiator']:
   [ State_1111( ~k.1 ), Fr( ~na.1 ) ] --> [ State_11111( ~k.1, ~na.1 ) ]

// process: event Challenge( ~na.1 );
rule (modulo E) eventChallengena_0_11111[color=#80404f, issapicrule, role='Initiator']:
   [ State_11111( ~k.1, ~na.1 ) ]
  --[ Challenge( ~na.1 ) ]->
   [ State_111111( ~k.1, ~na.1 ) ]

// process: out(~na.1);
rule (modulo E) outna_0_111111[color=#80404f,
                               issapicrule, role='Initiator']:
   [ State_111111( ~k.1, ~na.1 ) ]
  -->
   [ State_1111111( ~k.1, ~na.1 ), Out( ~na.1 ) ]

// process: in(<m.1, nb.1>);
rule (modulo E) inmnb_0_1111111[color=#80404f, issapicrule, role='Initiator']:
   [ State_1111111( ~k.1, ~na.1 ), In( <m.1, nb.1> ) ]
  -->
   [ State_11111111( ~k.1, ~na.1, m.1, nb.1 ) ]

// process: if h((~k.1⊕~na.1⊕nb.1))=m.1
rule (modulo E) ifhknanbm_0_11111111[color=#80404f, issapicrule, role='Initiator']:
   [ State_11111111( ~k.1, ~na.1, m.1, nb.1 ) ]
  --[ Pred_Eq( h((~k.1⊕~na.1⊕nb.1)), m.1 ) ]->
   [ State_111111111( ~k.1, ~na.1, m.1, nb.1 ) ]

// process: if h((~k.1⊕~na.1⊕nb.1))=m.1
rule (modulo E) ifhknanbm_1_11111111[color=#80404f, issapicrule, role='Initiator']:
   [ State_11111111( ~k.1, ~na.1, m.1, nb.1 ) ]
  --[ Pred_Not_Eq( h((~k.1⊕~na.1⊕nb.1)), m.1 ) ]->
   [ State_111111112( ~k.1, ~na.1, m.1, nb.1 ) ]

// process: event Alive( ~na.1, ~k.1 );
rule (modulo E) eventAlivenak_0_111111111[color=#80404f, issapicrule,
                                          role='Initiator']:
   [ State_111111111( ~k.1, ~na.1, m.1, nb.1 ) ]
  --[ Alive( ~na.1, ~k.1 ) ]->
   [ State_1111111111( ~k.1, ~na.1, m.1, nb.1 ) ]

// process: 0
rule (modulo E) p_0_1111111111[color=#80404f, issapicrule,
                               role='Initiator']:
   [ State_1111111111( ~k.1, ~na.1, m.1, nb.1 ) ] --> [ ]

// process: 0
rule (modulo E) p_0_111111112[color=#80404f, issapicrule,
                              role='Initiator']:
   [ State_111111112( ~k.1, ~na.1, m.1, nb.1 ) ] --> [ ]

// process: Responder();
rule (modulo E) Responder_0_112[color=#ffffff,
                                issapicrule, role='Process']:
   [ State_112( ~k.1 ) ] --> [ State_1121( ~k.1 ) ]

// process: in(na.2);
rule (modulo E) inna_0_1121[color=#805d40,
                            issapicrule, role='Responder']:
   [ State_1121( ~k.1 ), In( na.2 ) ] --> [ State_11211( ~k.1, na.2 ) ]

// process: new ~nb.2;
rule (modulo E) newnb_0_11211[color=#805d40,
                              issapicrule, role='Responder']:
   [ State_11211( ~k.1, na.2 ), Fr( ~nb.2 ) ]
  -->
   [ State_112111( ~k.1, ~nb.2, na.2 ) ]

// process: if na.2=zero
rule (modulo E) ifnazero_0_112111[color=#805d40,
                                  issapicrule, role='Responder']:
   [ State_112111( ~k.1, ~nb.2, na.2 ) ]
  --[ Pred_Eq( na.2, zero ) ]->
   [ State_1121111( ~k.1, ~nb.2, na.2 ) ]

// process: if na.2=zero
rule (modulo E) ifnazero_1_112111[color=#805d40,
                                  issapicrule, role='Responder']:
   [ State_112111( ~k.1, ~nb.2, na.2 ) ]
  --[ Pred_Not_Eq( na.2, zero ) ]->
   [ State_1121112( ~k.1, ~nb.2, na.2 ) ]

// process: 0
rule (modulo E) p_0_1121111[color=#805d40, issapicrule,
                            role='Responder']:
   [ State_1121111( ~k.1, ~nb.2, na.2 ) ] --> [ ]

// process: event NeqForExec( na.2, zero );
rule (modulo E) eventNeqForExecnazero_0_1121112[color=#805d40, issapicrule,
                                                role='Responder']:
   [ State_1121112( ~k.1, ~nb.2, na.2 ) ]
  --[ NeqForExec( na.2, zero ) ]->
   [ State_11211121( ~k.1, ~nb.2, na.2 ) ]

// process: event Response( ~k.1 );
rule (modulo E) eventResponsek_0_11211121[color=#805d40, issapicrule, role='Responder']:
   [ State_11211121( ~k.1, ~nb.2, na.2 ) ]
  --[ Response( ~k.1 ) ]->
   [ State_112111211( ~k.1, ~nb.2, na.2 ) ]

// process: out(<h((~k.1⊕~nb.2⊕na.2)), ~nb.2>);
rule (modulo E) outhknbnanb_0_112111211[color=#805d40, issapicrule,
                                        role='Responder']:
   [ State_112111211( ~k.1, ~nb.2, na.2 ) ]
  -->
   [
   State_1121112111( ~k.1, ~nb.2, na.2 ),
   Out( <h((~k.1⊕~nb.2⊕na.2)), ~nb.2> )
   ]

// process: 0
rule (modulo E) p_0_1121112111[color=#805d40, issapicrule,
                               role='Responder']:
   [ State_1121112111( ~k.1, ~nb.2, na.2 ) ] --> [ ]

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

#tamarin_dylean CRXOR.deep as CRXOR.Replay
