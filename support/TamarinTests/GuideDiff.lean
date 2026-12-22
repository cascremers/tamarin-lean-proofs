/-
  The diff-mode example of the reader's guide (`docs/checking-the-embedding.md`, §8): a small
  bi-system, and what the `theory` command generates for it, stated as examples that
  `lake build` checks. The two sides differ in which of two fresh values is encrypted and
  logged. (The file only shows the statement; it does not prove the equivalence.)
-/
import TamarinDyLean.ProofFixture
#tamarin_proof_fixture

theory GuideDiff begin

builtins: symmetric-encryption

rule Setup:
  [ Fr(~k) ] --> [ !Key(~k) ]

rule Send:
  [ !Key(k), Fr(~m), Fr(~r) ] --[ Sent(diff(~m, ~r)) ]-> [ Out(senc(diff(~m, ~r), k)) ]

lemma SentOnce [left]:
  All x #i #j. Sent(x) @ #i & Sent(x) @ #j ==> #i = #j

end

namespace GuideDiff

open Tamarin

/-- The signature, the facts and the actions are shared; each side has its own rules, in the
    namespaces `left` and `right`: `diff(l, r)` is `l` on the left … -/
example : left.Send =
    { name := "Send", Vars := left.Send.Vars,
      wf := fun σ => IsNormal sig σ.k,
      nFresh := 2,
      prems := fun σ _ => [Prem.persistent (LFact.user (Fact.Key σ.k))],
      actions := fun _ fr => [Action.Sent (left.Send.m fr)],
      concs := fun _ _ => [],
      outs := fun σ fr => [app sig "senc" [left.Send.m fr, σ.k]] } := left.Send.eq_1

/-- … and `r` on the right. Both sides generate both fresh values. -/
example : right.Send =
    { name := "Send", Vars := right.Send.Vars,
      wf := fun σ => IsNormal sig σ.k,
      nFresh := 2,
      prems := fun σ _ => [Prem.persistent (LFact.user (Fact.Key σ.k))],
      actions := fun _ fr => [Action.Sent (right.Send.r fr)],
      concs := fun _ _ => [],
      outs := fun σ fr => [app sig "senc" [right.Send.r fr, σ.k]] } := right.Send.eq_1

example (fr : Vector DY.Bytes 2) : left.Send.m fr = fr[0] ∧ right.Send.r fr = fr[1] := ⟨rfl, rfl⟩

/-- A side's rules and restrictions. -/
example : left.rules = [left.Setup, left.Send] := rfl
example (tr : DY.ExecTrace) : left.Restrictions tr = True := rfl

/-- A lemma marked `[left]` is a trace lemma of the left side only. -/
example : left.SentOnce =
    AllTraces Action left.transition left.Restrictions fun tr =>
      ∀ (x : DY.Bytes) (i j : Nat),
        ActionAt tr i (LAction.user (Action.Sent x)) ∧ ActionAt tr j (LAction.user (Action.Sent x)) →
          i = j := rfl

/-- The statement of the bi-system: the two sides, each with its restrictions, are
    observationally equivalent. -/
example : Observational_equivalence =
    Diff.ObservationalEquivalence sig left.rules left.Restrictions right.rules right.Restrictions := rfl

/-- Which unfolds to Basin, Dreier and Sasse's Definition 1 for the two sides as labelled
    transition systems in which the rule steps are silent. -/
example : Observational_equivalence =
    DY.Equiv.ObsEquiv ((Diff.lts sig left.rules left.Restrictions).hide Diff.Label.visible)
      ((Diff.lts sig right.rules right.Restrictions).hide Diff.Label.visible) := rfl

end GuideDiff
