/- The spthy file from `timepoints.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.DyLeanProof

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory TestPredicate begin

rule ActionRule: [] --[Action('hi')]-> []

predicates: Exists(#time) <=> (∃ val. Action(val)@time)
predicates: ExistsVal(val) <=> (∃ #time. Action(val)@time)

lemma hi:
  exists-trace "∃ #t. Exists(#t)"

lemma ho:
  exists-trace "∃ a. ExistsVal(a)"

end

#end_spthy

#tamarin_dylean TestPredicate.deep as TestPredicate.Model
namespace TestPredicate.Model
#tamarin_model_correspondence
#tamarin_model_lemmas TestPredicate.deep
end TestPredicate.Model
