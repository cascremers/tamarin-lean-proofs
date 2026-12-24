-- The theory of `examples/sapic/fast/basic/exclusive-secrets.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `exclusive-secrets.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory ExclusiveSecrets

begin

// Function signature and definition of the equational theory E

functions: fst/1, left/0, pair/2, right/0, snd/1, store/0
equations: fst(<x.1, x.2>) = x.1, snd(<x.1, x.2>) = x.2

heuristic: p

lemma a_not_secret:
  exists-trace "∃ #i #j x y. (Secret( x, y ) @ #i) ∧ (K( x ) @ #j)"
/*
guarded formula characterizing all satisfying traces:
"∃ #i #j x y. (Secret( x, y ) @ #i) ∧ (K( x ) @ #j)"
*/
by sorry

lemma b_not_secret:
  exists-trace "∃ #i #j x y. (Secret( x, y ) @ #i) ∧ (K( y ) @ #j)"
/*
guarded formula characterizing all satisfying traces:
"∃ #i #j x y. (Secret( x, y ) @ #i) ∧ (K( y ) @ #j)"
*/
by sorry

lemma sanity:
  all-traces
  "∀ #i #j #k x y z.
    (((Secret( x, y ) @ #i) ∧ (K( x ) @ #j)) ∧ (SetStore( z ) @ #k)) ⇒
    (z = left)"
/*
guarded formula characterizing all counter-examples:
"∃ #i #j #k x y z.
  (Secret( x, y ) @ #i) ∧ (K( x ) @ #j) ∧ (SetStore( z ) @ #k)
 ∧
  ¬(z = left)"
*/
by sorry

lemma exclusive_secrets:
  all-traces
  "¬(∃ #i #j #k x y.
      ((Secret( x, y ) @ #i) ∧ (K( x ) @ #j)) ∧ (K( y ) @ #k))"
/*
guarded formula characterizing all counter-examples:
"∃ #i #j #k x y. (Secret( x, y ) @ #i) ∧ (K( x ) @ #j) ∧ (K( y ) @ #k)"
*/
by sorry

// process: in(x.1);
rule (modulo E) Init[color=#ffffff, issapicrule,
                     role='Process']:
   [ ] --[ Init( ) ]-> [ State_( ) ]

// process: in(x.1);
rule (modulo E) inx_0_[color=#ffffff, issapicrule,
                       role='Process']:
   [ State_( ), In( x.1 ) ] --> [ State_1( x.1 ) ]

// process: insert store,x.1;
rule (modulo E) insertstorex_0_1[color=#ffffff, issapicrule, role='Process']:
   [ State_1( x.1 ) ] --[ Insert( store, x.1 ) ]-> [ State_11( x.1 ) ]

// process: event SetStore( x.1 );
rule (modulo E) eventSetStorex_0_11[color=#ffffff, issapicrule, role='Process']:
   [ State_11( x.1 ) ] --[ SetStore( x.1 ) ]-> [ State_111( x.1 ) ]

// process: new a.1;
rule (modulo E) newa_0_111[color=#ffffff,
                           issapicrule, role='Process']:
   [ State_111( x.1 ), Fr( a.1 ) ] --> [ State_1111( a.1, x.1 ) ]

// process: new b.1;
rule (modulo E) newb_0_1111[color=#ffffff,
                            issapicrule, role='Process']:
   [ State_1111( a.1, x.1 ), Fr( b.1 ) ]
  -->
   [ State_11111( a.1, b.1, x.1 ) ]

// process: event Secret( a.1, b.1 );
rule (modulo E) eventSecretab_0_11111[color=#ffffff, issapicrule, role='Process']:
   [ State_11111( a.1, b.1, x.1 ) ]
  --[ Secret( a.1, b.1 ) ]->
   [ State_111111( a.1, b.1, x.1 ) ]

// process: !
rule (modulo E) p_0_111111[color=#ffffff, issapicrule,
                           role='Process']:
   [ State_111111( a.1, b.1, x.1 ) ]
  -->
   [ !Semistate_1111111( a.1, b.1, x.1 ) ]

// process: !
rule (modulo E) p_1_111111[color=#ffffff, issapicrule,
                           role='Process']:
   [ !Semistate_1111111( a.1, b.1, x.1 ) ]
  -->
   [ State_1111111( a.1, b.1, x.1 ) ]

// process: P();
rule (modulo E) P_0_1111111[color=#ffffff, issapicrule,
                            role='Process']:
   [ State_1111111( a.1, b.1, x.1 ) ]
  -->
   [ State_11111111( a.1, b.1, x.1 ) ]

// process: lookup store as v.1
rule (modulo E) lookupstoreasv_0_11111111[color=#6c8040, no_derivcheck, issapicrule,
                                          role='P']:
   [ State_11111111( a.1, b.1, x.1 ) ]
  --[ IsIn( store, v.1 ) ]->
   [ State_111111111( a.1, b.1, v.1, x.1 ) ]

// process: lookup store as v.1
rule (modulo E) lookupstoreasv_1_11111111[color=#6c8040, no_derivcheck, issapicrule,
                                          role='P']:
   [ State_11111111( a.1, b.1, x.1 ) ]
  --[ IsNotSet( store ) ]->
   [ State_111111112( a.1, b.1, x.1 ) ]

// process: if v.1=left
rule (modulo E) ifvleft_0_111111111[color=#6c8040,
                                    issapicrule, role='P']:
   [ State_111111111( a.1, b.1, v.1, x.1 ) ]
  --[ Pred_Eq( v.1, left ) ]->
   [ State_1111111111( a.1, b.1, v.1, x.1 ) ]

// process: if v.1=left
rule (modulo E) ifvleft_1_111111111[color=#6c8040,
                                    issapicrule, role='P']:
   [ State_111111111( a.1, b.1, v.1, x.1 ) ]
  --[ Pred_Not_Eq( v.1, left ) ]->
   [ State_1111111112( a.1, b.1, v.1, x.1 ) ]

// process: out(a.1);
rule (modulo E) outa_0_1111111111[color=#6c8040,
                                  issapicrule, role='P']:
   [ State_1111111111( a.1, b.1, v.1, x.1 ) ]
  -->
   [ State_11111111111( a.1, b.1, v.1, x.1 ), Out( a.1 ) ]

// process: 0
rule (modulo E) p_0_11111111111[color=#6c8040, issapicrule,
                                role='P']:
   [ State_11111111111( a.1, b.1, v.1, x.1 ) ] --> [ ]

// process: if v.1=right
rule (modulo E) ifvright_0_1111111112[color=#6c8040, issapicrule, role='P']:
   [ State_1111111112( a.1, b.1, v.1, x.1 ) ]
  --[ Pred_Eq( v.1, right ) ]->
   [ State_11111111121( a.1, b.1, v.1, x.1 ) ]

// process: if v.1=right
rule (modulo E) ifvright_1_1111111112[color=#6c8040, issapicrule, role='P']:
   [ State_1111111112( a.1, b.1, v.1, x.1 ) ]
  --[ Pred_Not_Eq( v.1, right ) ]->
   [ State_11111111122( a.1, b.1, v.1, x.1 ) ]

// process: out(b.1);
rule (modulo E) outb_0_11111111121[color=#6c8040,
                                   issapicrule, role='P']:
   [ State_11111111121( a.1, b.1, v.1, x.1 ) ]
  -->
   [ State_111111111211( a.1, b.1, v.1, x.1 ), Out( b.1 ) ]

// process: 0
rule (modulo E) p_0_111111111211[color=#6c8040, issapicrule,
                                 role='P']:
   [ State_111111111211( a.1, b.1, v.1, x.1 ) ] --> [ ]

// process: 0
rule (modulo E) p_0_11111111122[color=#6c8040, issapicrule,
                                role='P']:
   [ State_11111111122( a.1, b.1, v.1, x.1 ) ] --> [ ]

// process: 0
rule (modulo E) p_0_111111112[color=#6c8040, issapicrule,
                              role='P']:
   [ State_111111112( a.1, b.1, x.1 ) ] --> [ ]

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

/* All wellformedness checks were successful. */


end
#end_spthy

#tamarin_dylean ExclusiveSecrets.deep as ExclusiveSecrets.Replay
