/-
  `let` blocks as Tamarin reads them (design document §11 item 12, D79): each right-hand side
  sees the earlier bindings, and the facts see the last binding of each name. Each binding is a
  definition `R.x σ fr`; a binding whose name is taken (by an earlier binding, a variable of
  the rule or a generated name) is primed. `LetShadow` is generated from
  `Tests/Regression/LanguageExamples/LetShadow.spthy`, which the unit tests check against Tamarin.
-/
import Regression.LanguageExamples.LetShadow

namespace LetShadow
open DY Tamarin

-- The definitions and their names.
example : @Twice.x = fun _ _ => pub "a" := rfl
example : @Twice.x' = fun σ fr => app sig "h" [Twice.x σ fr] := rfl
example : @ShadowVar.y' = fun σ _ => app sig "h" [σ.y] := rfl
example : @FreshName.k' = fun _ fr => app sig "h" [FreshName.k fr] := rfl
example : @FreshName.msr' = fun σ fr => tuple sig [FreshName.k' σ fr, pub "m"] := rfl
example : @FreshName.k = fun fr => fr[0] := rfl

-- The facts see the last binding.
example (σ : Twice.Vars) (fr : Vector Bytes 0) :
    Twice.actions σ fr = [Action.A (Twice.x' σ fr)] := rfl
example (σ : ShadowVar.Vars) (fr : Vector Bytes 0) :
    ShadowVar.prems σ fr = [Prem.linear (LFact.In (ShadowVar.y' σ fr))] := rfl
#guard Twice.msr == "rule Twice:\n   [ In(z) ]\n  --[ A(h('a')) ]->\n   [ Out(h('a')) ]"

end LetShadow
