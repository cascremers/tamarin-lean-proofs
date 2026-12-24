/-
  A rule with one fresh variable in two `Fr` premises never fires: two Fresh instances
  would produce the same fresh value, which condition (E3) of the book forbids. Tamarin
  falsifies the exists-trace lemma; so does the DSL (design document §15.6, item 2).
-/
import TamarinDyLean.ProofFixture

#tamarin_proof_fixture

theory FreshTwice
begin

rule TwiceFresh:
  [ Fr(~y), Fr(~y) ] -[ B(~y) ]-> [ ]

lemma twiceFresh: exists-trace
  Ex y #i. B(y) @ #i

end

namespace FreshTwice

/-- The rule's precondition can never hold. -/
example (σ : TwiceFresh.Vars) : ¬ TwiceFresh.wf σ := fun h => h

end FreshTwice
