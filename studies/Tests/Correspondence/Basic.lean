/-
  Tests of `#tamarin_semantics_iff` and of the kernel-evaluated checks it uses (improvements items 5,
  6 and 7, decisions D247–D251, D264–D266). The corpus's theories of the semantics fragment are
  sampled by the library `CorrespondenceSample` (`scripts/gen_semantics_iff.py`); this file checks one theory
  in the default build (with `RulesCorr` and `L.semantics_iff`), one whose rules are kept as written
  (no `L.semantics_iff`), and the confluence check on equations that overlap.
-/
import Distribution.manual.code.FirstExample.Theory
import TamarinDyLean.SemanticsIff

open Tamarin

namespace FirstExample
#tamarin_semantics_iff
end FirstExample

/-- The four lemmas of `FirstExample` hold in the semantics iff in the DSL's model of
    the theory's data, without hypotheses. -/
example : Tamarin.Semantics.Holds (FreshValue := Tamarin.Semantics.FV) (PublicConstant := Tamarin.Semantics.PV) FirstExample.deep
    FirstExample.Client_auth.deep ↔ TamarinDyLean.DSL.Holds FirstExample.deep FirstExample.Client_auth.deep :=
  FirstExample.Client_auth.semantics_iff_dsl

/-- The generated lemma itself, if the generated rules agree with the data for all instantiations
    (`SemanticsIff.RulesCorr`, improvements item 5). -/
example (h : FirstExample.SemanticsIff.RulesCorr) :
    Tamarin.Semantics.Holds (FreshValue := Tamarin.Semantics.FV) (PublicConstant := Tamarin.Semantics.PV) FirstExample.deep
      FirstExample.Client_auth.deep ↔ FirstExample.Client_auth :=
  FirstExample.Client_auth.semantics_iff_of_rules h

/-- The rules are derived from their data (D229), so the command proves `SemanticsIff.RulesCorr`
    (`SemanticsIff.rules_corr`, D264), rule by rule (`SemanticsIff.R.corr`)… -/
example : FirstExample.SemanticsIff.RulesCorr := FirstExample.SemanticsIff.rules_corr

example : TamarinDyLean.RuleCorr FirstExample.Fact.toSemantics FirstExample.Action.toSemantics FirstExample.Register_pk
    (FirstExample.Register_pk.deep.model FirstExample.sig) :=
  FirstExample.SemanticsIff.Register_pk.corr

/-- … and the generated lemma itself holds in the semantics iff it holds in Lean, without
    hypotheses. -/
example : Tamarin.Semantics.Holds (FreshValue := Tamarin.Semantics.FV) (PublicConstant := Tamarin.Semantics.PV) FirstExample.deep
      FirstExample.Client_auth.deep ↔ FirstExample.Client_auth :=
  FirstExample.Client_auth.semantics_iff

/-! ## Rules as written (D243): no `RulesCorr`, no `L.semantics_iff`

  With `set_option tamarin.deriveRules false`, the rules are not derived from their data: the
  command still proves `L.semantics_iff_dsl` and `L.semantics_iff_of_rules`, says why `RulesCorr` is not
  proven, and states no `L.semantics_iff`. -/

section
#tamarin_proof_fixture
set_option tamarin.deriveRules false

theory RulesAsWritten
begin

builtins: hashing

rule Gen:
    [ Fr(~k) ]
  --[ Secret(~k) ]->
    [ Out(h(~k)) ]

lemma key_secret:
  All k #i. Secret(k) @ #i ==> not (Ex #j. K(k) @ #j)

end

end

namespace RulesAsWritten
/--
info: @@SEMANTICSIFF@@ 1 of 1 lemmas (standard axioms only); with the generated statements under RulesCorr: 1; RulesCorr: not proven (rule RulesAsWritten.Gen is not derived from its data (no `agrees`, D229)); without hypotheses: 0
proven RulesAsWritten.key_secret.semantics_iff_dsl
-/
#guard_msgs in
#tamarin_semantics_iff
end RulesAsWritten

example (h : RulesAsWritten.SemanticsIff.RulesCorr) :
    Tamarin.Semantics.Holds (FreshValue := Tamarin.Semantics.FV) (PublicConstant := Tamarin.Semantics.PV) RulesAsWritten.deep
      RulesAsWritten.key_secret.deep ↔ RulesAsWritten.key_secret :=
  RulesAsWritten.key_secret.semantics_iff_of_rules h

/-- info: Unknown constant `RulesAsWritten.key_secret.semantics_iff` -/
#guard_msgs in
#check_failure RulesAsWritten.key_secret.semantics_iff

/-! ## The confluence check (`ConfluenceCheck.lean`) -/

/-- Duplicated equations (as Tamarin's SAPIC translation adds `fst` and `snd` again) pass. -/
example : Confluent Nat String
    [⟨.app "fst" [.app "pair" [.var 0, .var 1]], .var 0⟩, ⟨.app "snd" [.app "pair" [.var 0, .var 1]], .var 1⟩,
     ⟨.app "fst" [.app "pair" [.var 0, .var 1]], .var 0⟩] :=
  confluent_of_check (by decide)

/-- An equation that subsumes another (the destructor theory `soundness-sapic-destructor-patterns`):
    `overlap(c(x), y) = x` rewrites every instance of `overlap(c(x), 'guard') = x`, to the same result. -/
example : Confluent Nat String
    [⟨.app "overlap" [.app "c" [.var 0], .var 1], .var 0⟩,
     ⟨.app "overlap" [.app "c" [.var 0], .app "guard" []], .var 0⟩] :=
  confluent_of_check (by decide)

/-- Two equations with the same left-hand side and different results fail the check. -/
example : equationsCheck [⟨.app "g" [.app "c" [.var 0, .var 1]], .var 0⟩,
    ⟨.app "g" [.app "c" [.var 0, .var 1]], .var 1⟩] = false := by decide

/-- Equations that overlap below the root fail the check (they are confluent, but the check
    does not look for joins): `dec(enc(x, k), k) = x` and `enc(dec(x, k), k) = x`. -/
example : equationsCheck [⟨.app "dec" [.app "enc" [.var 0, .var 1], .var 1], .var 0⟩,
    ⟨.app "enc" [.app "dec" [.var 0, .var 1], .var 1], .var 0⟩] = false := by decide

/-- Two equations with the same root that do not clash fail the check: `f(x, a) = x` and
    `f(a, y) = y` overlap at the root on `f(a, a)`. -/
example : equationsCheck [⟨.app "f" [.var 0, .app "a" []], .var 0⟩,
    ⟨.app "f" [.app "a" [], .var 1], .var 1⟩] = false := by decide
