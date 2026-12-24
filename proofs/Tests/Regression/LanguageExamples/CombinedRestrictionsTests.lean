/-
  The exists-trace lemma `AChoiceCanBeMade` of `CombinedRestrictions`, proven by
  constructing the witness trace from the actual steps:
    1. the attacker sends the public name 'string1' (`isend`): event 0, `In` stored at 1;
    2. `MakeChoice` with `$X = 'string1'`, consuming that `In` fact: event 2.
-/
import Regression.LanguageExamples.CombinedRestrictions

open DY Tamarin

namespace CombinedRestrictions.Tests

def run (tr : ExecTrace) (inp : transition.Input) : ExecTrace :=
  ((transition.step inp).2.run tr).2.val

def inSend : transition.Input := ⟨.isend, pub "string1"⟩
def inChoice : transition.Input := ⟨.rule ⟨0, by decide⟩, ({ X := pub "string1" }, [1])⟩

def tr : ExecTrace := run (run Trace.empty inSend) inChoice

/-- The attacker knows every public name. -/
theorem knows_pub (s : String) (t : ExecTrace) : (pub s).AttackerKnows t :=
  Bytes.AttackerKnows.of_operation Literal.literalToBytes.attackerKnows _ _ ⟨s.toUTF8, rfl⟩

theorem tr_reachable : tr.Reachable transition :=
  .step inChoice (show isPub (pub "string1") = true by native_decide)
    (.step inSend (knows_pub "string1" _) .base)

theorem tr_linear : Linear Action tr := linear_of_nodup tr (by native_decide)

theorem tr_restrictions : Restrictions tr := by
  refine ⟨?_, ?_, trivial⟩
  · intro X Y NOW h
    have := forall_actionAt tr
      (fun (_ : Nat) (a : LAction Action) => (match a with
        | LAction.user (Action.Restr_MakeChoice_1 X Y) => decide (X = pub "string1" ∨ Y = pub "string2")
        | _ => true) = true)
      (by native_decide) NOW _ h
    simpa using this
  · intro NOW h
    have := forall_actionAt tr
      (fun (_ : Nat) (a : LAction Action) => (match a with
        | LAction.user Action.Restr_AfterChoice_1 => false
        | _ => true) = true)
      (by native_decide) NOW _ h
    simp at this

theorem aChoiceCanBeMade : AChoiceCanBeMade :=
  ⟨tr, tr_reachable, tr_linear, tr_restrictions,
    pub "string1", 2, (actionAt_iff tr 2 _).2 (by native_decide)⟩

end CombinedRestrictions.Tests
