/-
  `#tamarin_semantics_iff` (`TamarinDyLean/SemanticsIff.lean`) for a theory with `builtins:
  natural-numbers, hashing`: a counter per session, with a variable `%c` of sort `nat`, the
  constant `%1`, the addition `%+` in rules and in formulas, a public variable `$A`, a
  constant, and the subterm relation `<<` in a restriction and in lemmas: between numbers, and
  between a number and a hash of a larger number. The theory extends that of
  `Tests/Regression/EquationalTheories/NatDataTests.lean`. The command proves the hypotheses of `semantics_iff_dsl` for the
  theory and, for each lemma `L` of the theory, `L.semantics_iff`.
-/
import TamarinDyLean.ProofFixture
import TamarinDyLean.SemanticsIff

#tamarin_proof_fixture

theory NatCounter begin

builtins: natural-numbers, hashing

rule Start:
  [ Fr(~s), In($A) ] -[ Start(~s, $A) ]-> [ Ctr(~s, $A, %1) ]

rule Inc:
  [ Ctr(~s, $A, %c), In(%d) ]
  -[ Number(~s, %c %+ %1), Step(h(%c %+ %d)) ]->
  [ Ctr(~s, $A, %c %+ %1), Out(<$A, %c, "done">) ]

restriction not_three:
  All s #i. Number(s, %1 %+ %1 %+ %1)@i ==> F

restriction small:
  All s %n #i. Number(s, %n)@i ==> %n << %1 %+ %1 %+ %1 %+ %1

lemma increasing:
  All s %m %n #i #j. Number(s, %m)@i & Number(s, %n)@j & #i < #j ==> %m << %n

lemma below_hash:
  All %c %d #i. Step(h(%c %+ %d))@i ==> %c << h(%c %+ %d)

lemma not_below_itself:
  All s %n #i. Number(s, %n)@i ==> not (%n << %n)

lemma second:
  exists-trace Ex s %a #i. Number(s, %a %+ %1)@i

lemma two:
  exists-trace Ex s #i. Number(s, %1 %+ %1)@i

lemma successor:
  All s %n #i. Number(s, %n)@i ==> Ex %m. %n = %m %+ %1

lemma started:
  exists-trace Ex s $A #i. Start(s, $A)@i

lemma name_is_no_number:
  All s x #i. Start(s, x)@i ==> not (Ex %n. x = %n)

end

open Tamarin

namespace NatCounter
#tamarin_semantics_iff
end NatCounter

/-- The lemma holds in the semantics of the Tamarin book iff the generated statement holds in
    Lean, without hypotheses. -/
example : Tamarin.Semantics.Holds (FreshValue := Tamarin.Semantics.FV) (PublicConstant := Tamarin.Semantics.PV) NatCounter.deep
    NatCounter.successor.deep ↔ NatCounter.successor :=
  NatCounter.successor.semantics_iff
