-- The theory of `examples/features/private_function_symbols/test.spthy` for the modules of its replayed lemmas in `Replay/`.
/- The spthy file from `test.spthy`, verbatim. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory privateFunctionTest
begin

/*
 * Protocol:     Test whether private functions are treated correctly
 * Modeler:      Jannik Dreier and Ralf Sasse
 * Described in: 
 * Date:         July 2015
 *
 * Status:       ?
 */


functions: f/0 [private]

rule Test: 
  [ ]
  --[ ]->
  [ Out(f) ]

lemma secretF:
  "All #i. K(f) @ i ==> F"
  
end
#end_spthy

#tamarin_dylean privateFunctionTest.deep as privateFunctionTest.Replay
