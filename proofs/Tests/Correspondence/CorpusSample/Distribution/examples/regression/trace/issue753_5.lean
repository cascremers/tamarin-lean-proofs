/- The spthy file from `issue753-5.spthy`, verbatim. -/
import TamarinDyLean.DyLeanProof

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory FunctionRedefiningBeforeBuiltinsSameArity
begin

functions: h/1
builtins: hashing

end
#end_spthy

#tamarin_dylean FunctionRedefiningBeforeBuiltinsSameArity.deep as FunctionRedefiningBeforeBuiltinsSameArity.Model
namespace FunctionRedefiningBeforeBuiltinsSameArity.Model
#tamarin_model_correspondence
#tamarin_model_lemmas FunctionRedefiningBeforeBuiltinsSameArity.deep
end FunctionRedefiningBeforeBuiltinsSameArity.Model
