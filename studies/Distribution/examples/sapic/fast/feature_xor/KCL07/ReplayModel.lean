-- The theory of `examples/sapic/fast/feature-xor/KCL07.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `KCL07.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory KCL07

begin

// Function signature and definition of the equational theory E

builtins: xor
functions: fst/1, h/1, pair/2, snd/1
equations: fst(<x.1, x.2>) = x.1, snd(<x.1, x.2>) = x.2

heuristic: p

lemma recentalive_tag:
  all-traces
  "∀ x #i.
    (Alive( x, 'Tag' ) @ #i) ⇒
    (∃ y #j #k.
      (((Challenge( y, 'Reader' ) @ #k) ∧ (Response( x, 'Tag' ) @ #j)) ∧
       (#k < #j)) ∧
      (#j < #i))"
/*
guarded formula characterizing all counter-examples:
"∃ x #i.
  (Alive( x, 'Tag' ) @ #i)
 ∧
  ∀ y #j #k.
   (Challenge( y, 'Reader' ) @ #k) ∧ (Response( x, 'Tag' ) @ #j)
  ⇒
   ((¬(#k < #j)) ∨ (¬(#j < #i)))"
*/
by sorry

lemma executable:
  exists-trace
  "∃ x #i #j.
    ((Alive( x, 'Tag' ) @ #i) ∧ (Response( x, 'Tag' ) @ #j)) ∧
    (¬(∃ #k. (Response( x, 'Tag' ) @ #k) ∧ (¬(#j = #k))))"
/*
guarded formula characterizing all satisfying traces:
"∃ x #i #j.
  (Alive( x, 'Tag' ) @ #i) ∧ (Response( x, 'Tag' ) @ #j)
 ∧
  ∀ #k. (Response( x, 'Tag' ) @ #k) ⇒ #j = #k"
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

// process: new ~id.1;
rule (modulo E) newid_0_1[color=#ffffff,
                          issapicrule, role='Process']:
   [ State_1( ~k.1 ), Fr( ~id.1 ) ] --> [ State_11( ~id.1, ~k.1 ) ]

// process: !
rule (modulo E) p_0_11[color=#ffffff, issapicrule,
                       role='Process']:
   [ State_11( ~id.1, ~k.1 ) ] --> [ !Semistate_111( ~id.1, ~k.1 ) ]

// process: !
rule (modulo E) p_1_11[color=#ffffff, issapicrule,
                       role='Process']:
   [ !Semistate_111( ~id.1, ~k.1 ) ] --> [ State_111( ~id.1, ~k.1 ) ]

// process: |
rule (modulo E) p_0_111[color=#ffffff, issapicrule,
                        role='Process']:
   [ State_111( ~id.1, ~k.1 ) ]
  -->
   [ State_1111( ~id.1, ~k.1 ), State_1112( ~id.1, ~k.1 ) ]

// process: Reader();
rule (modulo E) Reader_0_1111[color=#ffffff,
                              issapicrule, role='Process']:
   [ State_1111( ~id.1, ~k.1 ) ] --> [ State_11111( ~id.1, ~k.1 ) ]

// process: new ~r1.1;
rule (modulo E) newr_0_11111[color=#404480,
                             issapicrule, role='Reader']:
   [ State_11111( ~id.1, ~k.1 ), Fr( ~r1.1 ) ]
  -->
   [ State_111111( ~id.1, ~k.1, ~r1.1 ) ]

// process: event Challenge( ~r1.1, 'Reader' );
rule (modulo E) eventChallengerReader_0_111111[color=#404480, issapicrule,
                                               role='Reader']:
   [ State_111111( ~id.1, ~k.1, ~r1.1 ) ]
  --[ Challenge( ~r1.1, 'Reader' ) ]->
   [ State_1111111( ~id.1, ~k.1, ~r1.1 ) ]

// process: out(~r1.1);
rule (modulo E) outr_0_1111111[color=#404480,
                               issapicrule, role='Reader']:
   [ State_1111111( ~id.1, ~k.1, ~r1.1 ) ]
  -->
   [ State_11111111( ~id.1, ~k.1, ~r1.1 ), Out( ~r1.1 ) ]

// process: in(xoredhash.1);
rule (modulo E) inxoredhash_0_11111111[color=#404480, issapicrule, role='Reader']:
   [ State_11111111( ~id.1, ~k.1, ~r1.1 ), In( xoredhash.1 ) ]
  -->
   [ State_111111111( ~id.1, ~k.1, ~r1.1, xoredhash.1 ) ]

// process: if xoredhash.1=(~id.1⊕h(<~r1.1, ~k.1>))
rule (modulo E) ifxoredhashidhrk_0_111111111[color=#404480, issapicrule,
                                             role='Reader']:
   [ State_111111111( ~id.1, ~k.1, ~r1.1, xoredhash.1 ) ]
  --[ Pred_Eq( xoredhash.1, (~id.1⊕h(<~r1.1, ~k.1>)) ) ]->
   [ State_1111111111( ~id.1, ~k.1, ~r1.1, xoredhash.1 ) ]

// process: if xoredhash.1=(~id.1⊕h(<~r1.1, ~k.1>))
rule (modulo E) ifxoredhashidhrk_1_111111111[color=#404480, issapicrule,
                                             role='Reader']:
   [ State_111111111( ~id.1, ~k.1, ~r1.1, xoredhash.1 ) ]
  --[ Pred_Not_Eq( xoredhash.1, (~id.1⊕h(<~r1.1, ~k.1>)) ) ]->
   [ State_1111111112( ~id.1, ~k.1, ~r1.1, xoredhash.1 ) ]

// process: event Alive( ~k.1, 'Tag' );
rule (modulo E) eventAlivekTag_0_1111111111[color=#404480, issapicrule,
                                            role='Reader']:
   [ State_1111111111( ~id.1, ~k.1, ~r1.1, xoredhash.1 ) ]
  --[ Alive( ~k.1, 'Tag' ) ]->
   [ State_11111111111( ~id.1, ~k.1, ~r1.1, xoredhash.1 ) ]

// process: 0
rule (modulo E) p_0_11111111111[color=#404480, issapicrule,
                                role='Reader']:
   [ State_11111111111( ~id.1, ~k.1, ~r1.1, xoredhash.1 ) ] --> [ ]

// process: 0
rule (modulo E) p_0_1111111112[color=#404480, issapicrule,
                               role='Reader']:
   [ State_1111111112( ~id.1, ~k.1, ~r1.1, xoredhash.1 ) ] --> [ ]

// process: !
rule (modulo E) p_0_1112[color=#ffffff, issapicrule,
                         role='Process']:
   [ State_1112( ~id.1, ~k.1 ) ] --> [ !Semistate_11121( ~id.1, ~k.1 ) ]

// process: !
rule (modulo E) p_1_1112[color=#ffffff, issapicrule,
                         role='Process']:
   [ !Semistate_11121( ~id.1, ~k.1 ) ] --> [ State_11121( ~id.1, ~k.1 ) ]

// process: Tag();
rule (modulo E) Tag_0_11121[color=#ffffff, issapicrule,
                            role='Process']:
   [ State_11121( ~id.1, ~k.1 ) ] --> [ State_111211( ~id.1, ~k.1 ) ]

// process: in(r1.2);
rule (modulo E) inr_0_111211[color=#40807c,
                             issapicrule, role='Tag']:
   [ State_111211( ~id.1, ~k.1 ), In( r1.2 ) ]
  -->
   [ State_1112111( ~id.1, ~k.1, r1.2 ) ]

// process: new ~r2.1;
rule (modulo E) newr_0_1112111[color=#40807c,
                               issapicrule, role='Tag']:
   [ State_1112111( ~id.1, ~k.1, r1.2 ), Fr( ~r2.1 ) ]
  -->
   [ State_11121111( ~id.1, ~k.1, ~r2.1, r1.2 ) ]

// process: event Response( ~k.1, 'Tag' );
rule (modulo E) eventResponsekTag_0_11121111[color=#40807c, issapicrule,
                                             role='Tag']:
   [ State_11121111( ~id.1, ~k.1, ~r2.1, r1.2 ) ]
  --[ Response( ~k.1, 'Tag' ) ]->
   [ State_111211111( ~id.1, ~k.1, ~r2.1, r1.2 ) ]

// process: out(<(~id.1⊕~r2.1), (~r2.1⊕h(<r1.2, ~k.1>))>);
rule (modulo E) outidrrhrk_0_111211111[color=#40807c, issapicrule,
                                       role='Tag']:
   [ State_111211111( ~id.1, ~k.1, ~r2.1, r1.2 ) ]
  -->
   [
   State_1112111111( ~id.1, ~k.1, ~r2.1, r1.2 ),
   Out( <(~id.1⊕~r2.1), (~r2.1⊕h(<r1.2, ~k.1>))> )
   ]

// process: 0
rule (modulo E) p_0_1112111111[color=#40807c, issapicrule,
                               role='Tag']:
   [ State_1112111111( ~id.1, ~k.1, ~r2.1, r1.2 ) ] --> [ ]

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

#tamarin_dylean KCL07.deep as KCL07.Replay
