-- The theory of `examples/sapic/fast/feature-xor/CH07.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `CH07.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory CH07

begin

// Function signature and definition of the equational theory E

builtins: xor
functions: fst/1, h/1, lh/1, pair/2, rh/1, rot/2, snd/1
equations: fst(<x.1, x.2>) = x.1, snd(<x.1, x.2>) = x.2

heuristic: p

lemma recentalive_tag_attack:
  exists-trace
  "¬(∀ x #i.
      (Alive( x, 'Tag' ) @ #i) ⇒
      (∃ y #j #k.
        (((Challenge( y, 'Reader' ) @ #k) ∧ (Response( x, 'Tag' ) @ #j)) ∧
         (#k < #j)) ∧
        (#j < #i)))"
/*
guarded formula characterizing all satisfying traces:
"∃ x #i.
  (Alive( x, 'Tag' ) @ #i)
 ∧
  ∀ y #j #k.
   (Challenge( y, 'Reader' ) @ #k) ∧ (Response( x, 'Tag' ) @ #j)
  ⇒
   ((¬(#k < #j)) ∨ (¬(#j < #i)))"
*/
by sorry

lemma recentalive_reader:
  all-traces
  "∀ x #i.
    (Alive( x, 'Reader' ) @ #i) ⇒
    (∃ y #j #k.
      (((Challenge( y, 'Tag' ) @ #k) ∧ (Response( x, 'Reader' ) @ #j)) ∧
       (#k < #j)) ∧
      (#j < #i))"
/*
guarded formula characterizing all counter-examples:
"∃ x #i.
  (Alive( x, 'Reader' ) @ #i)
 ∧
  ∀ y #j #k.
   (Challenge( y, 'Tag' ) @ #k) ∧ (Response( x, 'Reader' ) @ #j)
  ⇒
   ((¬(#k < #j)) ∨ (¬(#j < #i)))"
*/
by sorry

lemma noninjectiveagreement_tag:
  all-traces
  "∀ t #i.
    (Commit( <'T', 'R', t> ) @ #i) ⇒ (∃ #j. Running( <'T', 'R', t> ) @ #j)"
/*
guarded formula characterizing all counter-examples:
"∃ t #i.
  (Commit( <'T', 'R', t> ) @ #i)
 ∧
  ∀ #j. (Running( <'T', 'R', t> ) @ #j) ⇒ ⊥"
*/
by sorry

lemma noninjectiveagreement_reader:
  all-traces
  "∀ t #i.
    (Commit( <'R', 'T', t> ) @ #i) ⇒ (∃ #j. Running( <'R', 'T', t> ) @ #j)"
/*
guarded formula characterizing all counter-examples:
"∃ t #i.
  (Commit( <'R', 'T', t> ) @ #i)
 ∧
  ∀ #j. (Running( <'R', 'T', t> ) @ #j) ⇒ ⊥"
*/
by sorry

lemma executable:
  exists-trace
  "∃ x #i #j.
    ((Alive( x, 'Reader' ) @ #i) ∧ (Response( x, 'Tag' ) @ #j)) ∧
    (¬(∃ #k. (Response( x, 'Tag' ) @ #k) ∧ (¬(#j = #k))))"
/*
guarded formula characterizing all satisfying traces:
"∃ x #i #j.
  (Alive( x, 'Reader' ) @ #i) ∧ (Response( x, 'Tag' ) @ #j)
 ∧
  ∀ #k. (Response( x, 'Tag' ) @ #k) ⇒ #j = #k"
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

// process: new ~k.1;
rule (modulo E) newk_0_1[color=#ffffff, issapicrule,
                         role='Process']:
   [ State_1( ), Fr( ~k.1 ) ] --> [ State_11( ~k.1 ) ]

// process: new ~id.1;
rule (modulo E) newid_0_11[color=#ffffff,
                           issapicrule, role='Process']:
   [ State_11( ~k.1 ), Fr( ~id.1 ) ] --> [ State_111( ~id.1, ~k.1 ) ]

// process: !
rule (modulo E) p_0_111[color=#ffffff, issapicrule,
                        role='Process']:
   [ State_111( ~id.1, ~k.1 ) ] --> [ !Semistate_1111( ~id.1, ~k.1 ) ]

// process: !
rule (modulo E) p_1_111[color=#ffffff, issapicrule,
                        role='Process']:
   [ !Semistate_1111( ~id.1, ~k.1 ) ] --> [ State_1111( ~id.1, ~k.1 ) ]

// process: |
rule (modulo E) p_0_1111[color=#ffffff, issapicrule,
                         role='Process']:
   [ State_1111( ~id.1, ~k.1 ) ]
  -->
   [ State_11111( ~id.1, ~k.1 ), State_11112( ~id.1, ~k.1 ) ]

// process: Reader();
rule (modulo E) Reader_0_11111[color=#ffffff,
                               issapicrule, role='Process']:
   [ State_11111( ~id.1, ~k.1 ) ] --> [ State_111111( ~id.1, ~k.1 ) ]

// process: new ~r1.1;
rule (modulo E) newr_0_111111[color=#404480,
                              issapicrule, role='Reader']:
   [ State_111111( ~id.1, ~k.1 ), Fr( ~r1.1 ) ]
  -->
   [ State_1111111( ~id.1, ~k.1, ~r1.1 ) ]

// process: event Challenge( ~r1.1, 'Reader' );
rule (modulo E) eventChallengerReader_0_1111111[color=#404480, issapicrule,
                                                role='Reader']:
   [ State_1111111( ~id.1, ~k.1, ~r1.1 ) ]
  --[ Challenge( ~r1.1, 'Reader' ) ]->
   [ State_11111111( ~id.1, ~k.1, ~r1.1 ) ]

// process: out(~r1.1);
rule (modulo E) outr_0_11111111[color=#404480,
                                issapicrule, role='Reader']:
   [ State_11111111( ~id.1, ~k.1, ~r1.1 ) ]
  -->
   [ State_111111111( ~id.1, ~k.1, ~r1.1 ), Out( ~r1.1 ) ]

// process: in(<r2.1, x.1>);
rule (modulo E) inrx_0_111111111[color=#404480, issapicrule, role='Reader']:
   [ State_111111111( ~id.1, ~k.1, ~r1.1 ), In( <r2.1, x.1> ) ]
  -->
   [ State_1111111111( ~id.1, ~k.1, ~r1.1, r2.1, x.1 ) ]

// process: if x.1=lh((h((~k.1⊕~r1.1⊕r2.1))⊕rot(~id.1, h((~k.1⊕~r1.1⊕r2.1)))))
rule (modulo E) ifxlhhkrrrotidhkrr_0_1111111111[color=#404480,
                                                issapicrule, role='Reader']:
   [ State_1111111111( ~id.1, ~k.1, ~r1.1, r2.1, x.1 ) ]
  --[
  Pred_Eq( x.1, lh((h((~k.1⊕~r1.1⊕r2.1))⊕rot(~id.1, h((~k.1⊕~r1.1⊕r2.1)))))
  )
  ]->
   [ State_11111111111( ~id.1, ~k.1, ~r1.1, r2.1, x.1 ) ]

// process: if x.1=lh((h((~k.1⊕~r1.1⊕r2.1))⊕rot(~id.1, h((~k.1⊕~r1.1⊕r2.1)))))
rule (modulo E) ifxlhhkrrrotidhkrr_1_1111111111[color=#404480,
                                                issapicrule, role='Reader']:
   [ State_1111111111( ~id.1, ~k.1, ~r1.1, r2.1, x.1 ) ]
  --[
  Pred_Not_Eq( x.1,
               lh((h((~k.1⊕~r1.1⊕r2.1))⊕rot(~id.1, h((~k.1⊕~r1.1⊕r2.1)))))
  )
  ]->
   [ State_11111111112( ~id.1, ~k.1, ~r1.1, r2.1, x.1 ) ]

// process: event Alive( ~k.1, 'Tag' );
rule (modulo E) eventAlivekTag_0_11111111111[color=#404480, issapicrule,
                                             role='Reader']:
   [ State_11111111111( ~id.1, ~k.1, ~r1.1, r2.1, x.1 ) ]
  --[ Alive( ~k.1, 'Tag' ) ]->
   [ State_111111111111( ~id.1, ~k.1, ~r1.1, r2.1, x.1 ) ]

// process: event Response( ~k.1, 'Reader' );
rule (modulo E) eventResponsekReader_0_111111111111[color=#404480, issapicrule,
                                                    role='Reader']:
   [ State_111111111111( ~id.1, ~k.1, ~r1.1, r2.1, x.1 ) ]
  --[ Response( ~k.1, 'Reader' ) ]->
   [ State_1111111111111( ~id.1, ~k.1, ~r1.1, r2.1, x.1 ) ]

// process: event Running( <'T', 'R', (~k.1⊕~r1.1⊕r2.1)> );
rule (modulo E) eventRunningTRkrr_0_1111111111111[color=#404480,
                                                  issapicrule, role='Reader']:
   [ State_1111111111111( ~id.1, ~k.1, ~r1.1, r2.1, x.1 ) ]
  --[ Running( <'T', 'R', (~k.1⊕~r1.1⊕r2.1)> ) ]->
   [ State_11111111111111( ~id.1, ~k.1, ~r1.1, r2.1, x.1 ) ]

// process: event Commit( <'R', 'T', (~k.1⊕~r1.1⊕r2.1)> );
rule (modulo E) eventCommitRTkrr_0_11111111111111[color=#404480,
                                                  issapicrule, role='Reader']:
   [ State_11111111111111( ~id.1, ~k.1, ~r1.1, r2.1, x.1 ) ]
  --[ Commit( <'R', 'T', (~k.1⊕~r1.1⊕r2.1)> ) ]->
   [ State_111111111111111( ~id.1, ~k.1, ~r1.1, r2.1, x.1 ) ]

// process: out(rh((h((~k.1⊕~r1.1⊕r2.1))⊕rot(~id.1, h((~k.1⊕~r1.1⊕r2.1))))));
rule (modulo E) outrhhkrrrotidhkrr_0_111111111111111[color=#404480,
                                                     issapicrule, role='Reader']:
   [ State_111111111111111( ~id.1, ~k.1, ~r1.1, r2.1, x.1 ) ]
  -->
   [
   State_1111111111111111( ~id.1, ~k.1, ~r1.1, r2.1, x.1 ),
   Out( rh((h((~k.1⊕~r1.1⊕r2.1))⊕rot(~id.1, h((~k.1⊕~r1.1⊕r2.1))))) )
   ]

// process: 0
rule (modulo E) p_0_1111111111111111[color=#404480,
                                     issapicrule, role='Reader']:
   [ State_1111111111111111( ~id.1, ~k.1, ~r1.1, r2.1, x.1 ) ] --> [ ]

// process: 0
rule (modulo E) p_0_11111111112[color=#404480, issapicrule,
                                role='Reader']:
   [ State_11111111112( ~id.1, ~k.1, ~r1.1, r2.1, x.1 ) ] --> [ ]

// process: Tag();
rule (modulo E) Tag_0_11112[color=#ffffff, issapicrule,
                            role='Process']:
   [ State_11112( ~id.1, ~k.1 ) ] --> [ State_111121( ~id.1, ~k.1 ) ]

// process: in(r1.2);
rule (modulo E) inr_0_111121[color=#40807c,
                             issapicrule, role='Tag']:
   [ State_111121( ~id.1, ~k.1 ), In( r1.2 ) ]
  -->
   [ State_1111211( ~id.1, ~k.1, r1.2 ) ]

// process: new ~r2.2;
rule (modulo E) newr_0_1111211[color=#40807c,
                               issapicrule, role='Tag']:
   [ State_1111211( ~id.1, ~k.1, r1.2 ), Fr( ~r2.2 ) ]
  -->
   [ State_11112111( ~id.1, ~k.1, ~r2.2, r1.2 ) ]

// process: event Response( ~k.1, 'Tag' );
rule (modulo E) eventResponsekTag_0_11112111[color=#40807c, issapicrule,
                                             role='Tag']:
   [ State_11112111( ~id.1, ~k.1, ~r2.2, r1.2 ) ]
  --[ Response( ~k.1, 'Tag' ) ]->
   [ State_111121111( ~id.1, ~k.1, ~r2.2, r1.2 ) ]

// process: event Challenge( ~r2.2, 'Tag' );
rule (modulo E) eventChallengerTag_0_111121111[color=#40807c, issapicrule,
                                               role='Tag']:
   [ State_111121111( ~id.1, ~k.1, ~r2.2, r1.2 ) ]
  --[ Challenge( ~r2.2, 'Tag' ) ]->
   [ State_1111211111( ~id.1, ~k.1, ~r2.2, r1.2 ) ]

// process: event Running( <'R', 'T', (~k.1⊕~r2.2⊕r1.2)> );
rule (modulo E) eventRunningRTkrr_0_1111211111[color=#40807c,
                                               issapicrule, role='Tag']:
   [ State_1111211111( ~id.1, ~k.1, ~r2.2, r1.2 ) ]
  --[ Running( <'R', 'T', (~k.1⊕~r2.2⊕r1.2)> ) ]->
   [ State_11112111111( ~id.1, ~k.1, ~r2.2, r1.2 ) ]

// process: out(<~r2.2, lh((h((~k.1⊕~r2.2⊕r1.2))⊕rot(~id.1, h((~k.1⊕~r2.2⊕r1.2))))) >);
rule (modulo E) outrlhhkrrrotidhkrr_0_11112111111[color=#40807c,
                                                  issapicrule, role='Tag']:
   [ State_11112111111( ~id.1, ~k.1, ~r2.2, r1.2 ) ]
  -->
   [
   State_111121111111( ~id.1, ~k.1, ~r2.2, r1.2 ),
   Out( <~r2.2, lh((h((~k.1⊕~r2.2⊕r1.2))⊕rot(~id.1, h((~k.1⊕~r2.2⊕r1.2)))))>
   )
   ]

// process: in(rh((h((=~k.1⊕=~r2.2⊕=r1.2))⊕rot(=~id.1, h((=~k.1⊕=~r2.2⊕=r1.2))))));
rule (modulo E) inrhhkrrrotidhkrr_0_111121111111[color=#40807c,
                                                 issapicrule, role='Tag']:
   [
   State_111121111111( ~id.1, ~k.1, ~r2.2, r1.2 ),
   In( rh((h((~k.1⊕~r2.2⊕r1.2))⊕rot(~id.1, h((~k.1⊕~r2.2⊕r1.2))))) )
   ]
  -->
   [ State_1111211111111( ~id.1, ~k.1, ~r2.2, r1.2 ) ]

// process: event Alive( ~k.1, 'Reader' );
rule (modulo E) eventAlivekReader_0_1111211111111[color=#40807c, issapicrule,
                                                  role='Tag']:
   [ State_1111211111111( ~id.1, ~k.1, ~r2.2, r1.2 ) ]
  --[ Alive( ~k.1, 'Reader' ) ]->
   [ State_11112111111111( ~id.1, ~k.1, ~r2.2, r1.2 ) ]

// process: event Commit( <'T', 'R', (~k.1⊕~r2.2⊕r1.2)> );
rule (modulo E) eventCommitTRkrr_0_11112111111111[color=#40807c,
                                                  issapicrule, role='Tag']:
   [ State_11112111111111( ~id.1, ~k.1, ~r2.2, r1.2 ) ]
  --[ Commit( <'T', 'R', (~k.1⊕~r2.2⊕r1.2)> ) ]->
   [ State_111121111111111( ~id.1, ~k.1, ~r2.2, r1.2 ) ]

// process: 0
rule (modulo E) p_0_111121111111111[color=#40807c,
                                    issapicrule, role='Tag']:
   [ State_111121111111111( ~id.1, ~k.1, ~r2.2, r1.2 ) ] --> [ ]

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

#tamarin_dylean CH07.deep as CH07.Replay
