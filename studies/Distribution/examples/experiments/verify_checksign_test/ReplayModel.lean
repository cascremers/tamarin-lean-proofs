-- The theory of `examples/experiments/verify_checksign_test.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `verify_checksign_test.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory SignTest
begin


/*
 * Modeler: Charles Duménil
 * Date:    July 2016
 * Status:  Working
 */


// Test comparing the differences between checksign and verify.


builtins: signing
functions: checksign/2
equations: checksign( sign(m,k), pk(k) ) = m


rule Reg:
  [Fr(~k)] --[ ]-> [ Pub_k($I, pk(~k)), Priv_k($I, ~k), Out( pk(~k))]  

rule A_1:
  [ Fr(~m),Priv_k(A, ~k) ] --[ Create(~m) ]-> [ Out( <~m,sign(~m, ~k)> ) ]


//Those three rules are equivalent

rule B_1_pattern_matching_sign [no_derivcheck]:                 // ==> s=sign(m,k)
  let s=sign(m,k)
  in
  [ In( <m,s> ),Pub_k(A, pk(k)) ] --[ Pat_match_sign(m) ]-> [ ]

rule B_1_verify:                                // ==> verif=true ==> s=sign(m,k)
  let verif = verify( s, m, pkA)
  in  
  [ In( <m,s> ),Pub_k(A, pkA) ] --[ Verify(m), Eq( verif, true ) ]-> [ ]

rule B_1_sign [no_derivcheck]:                                  // ==> s=sign( m, sk )
  [ In( <m,s> ),Pub_k(A, pk(k)) ] --[ Eq_sign(m), Eq( s, sign(m,k) ) ]-> [ ]


//But different than these one (which are equivalent)

rule B_1_pattern_matching_checksign:
  let m=checksign(s,pkA)
  in
  [ In( <m,s> ),Pub_k(A, pkA) ] --[ Pat_match_check(m) ]-> [ ]

rule B_1_checksign:                             // ==> m=checksign( s, pkA )  but =/=> s=sign(m,k)
  [ In( <m,s> ),Pub_k(A, pkA) ] --[ Checksign(m), Eq( m, checksign( s, pkA ) ) ]-> [ ]



restriction name:
  " All x y #i. Eq(x,y)@i ==> x=y "

//This lemma is true for the first three rules, but false for the two last rules  

lemma test1: 
  " All m #i. Pat_match_sign(m)@i ==> Ex #j. Create(m)@j "

lemma test2: 
  " All m #i. Verify(m)@i ==> Ex #j. Create(m)@j "

lemma test3: 
  " All m #i. Eq_sign(m)@i ==> Ex #j. Create(m)@j "

lemma test4: 
  " All m #i. Pat_match_check(m)@i ==> Ex #j. Create(m)@j "

lemma test5: 
  " All m #i. Checksign(m)@i ==> Ex #j. Create(m)@j "


end


#end_spthy

#tamarin_dylean SignTest.deep as SignTest.Replay
