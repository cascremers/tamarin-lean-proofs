/- The spthy file from `issue753-2.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.DyLeanProof

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory FunctionRedefiningBuiltins
begin

// builtins: hashing
functions: h/7
// Should generate an error if builtins is uncommented because of the redefining of h function.
// Hence why it is not added in the makefile.

end
#end_spthy

#tamarin_dylean FunctionRedefiningBuiltins.deep as FunctionRedefiningBuiltins.Model
namespace FunctionRedefiningBuiltins.Model
#tamarin_model_correspondence
#tamarin_model_lemmas FunctionRedefiningBuiltins.deep
end FunctionRedefiningBuiltins.Model
