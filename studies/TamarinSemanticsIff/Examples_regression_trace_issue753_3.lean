/- The spthy file from `issue753-3.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.DyLeanProof

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory MacroRedefiningBuiltin

begin
// builtins: hashing
// Should generate an error if builtins is uncommented because of the redefining of h function.
// Hence why it is not added in the makefile.
macros: h(x) = x


end
#end_spthy

#tamarin_dylean MacroRedefiningBuiltin.deep as MacroRedefiningBuiltin.Model
namespace MacroRedefiningBuiltin.Model
#tamarin_model_correspondence
#tamarin_model_lemmas MacroRedefiningBuiltin.deep
end MacroRedefiningBuiltin.Model
