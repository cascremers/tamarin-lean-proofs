import TamarinDyLean.DyLean
import Regression.LanguageExamples.SemanticsDSLStandalone
import Regression.LanguageExamples.Token

-- A downstream file imports the source theory as data. It never needs its Tamarin text.
#tamarin_dylean Standalone.Choice.deep as ChoiceModel

example : ChoiceModel.theoryData = Standalone.Choice.deep := rfl
example : ChoiceModel.transition = Standalone.Choice.deep.transition := rfl
example : ChoiceModel.Holds Standalone.Choice.Possible.deep ↔
    TamarinDyLean.DSL.Holds Standalone.Choice.deep Standalone.Choice.Possible.deep := Iff.rfl

-- Even importing an opted-in historic proof fixture leaves new source theories semantics-only.
open Tamarin.DSL

theory SemanticsToken begin
rule Init: [ Fr(~i) ] --[ Init(~i) ]-> [ Token(~i) ]
rule Use: [ Token(i) ] --[ Use(i) ]-> []
lemma UseOnce: "All i #a #b. Use(i) @ #a & Use(i) @ #b ==> #a = #b"
lemma UseTwice: exists-trace "Ex i #a #b. Use(i) @ #a & Use(i) @ #b & not (#a = #b)"
end

example : SemanticsToken.deep = Token.deep := rfl
example : SemanticsToken.UseOnce ↔ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV
    SemanticsToken.deep SemanticsToken.UseOnce.deep := Iff.rfl
