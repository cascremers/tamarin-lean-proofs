/-
  Hand-written expansion of the `Token` toy theory (see `Tests/Regression/LanguageExamples/Token.spthy`):

    rule Init: [ Fr(~i) ] --[ Init(~i) ]-> [ Token(~i) ]
    rule Use:  [ Token(i) ] --[ Use(i) ]-> [ ]

  This is the target that the DSL elaborator must generate. It is kept as a regression
  test of the library plumbing (DyLean `#combine`, generic rules, linearity).
-/
import TamarinDyLean.Semantics.Model

set_option autoImplicit false

open DY Tamarin

namespace TokenManual

def sig : Semantics.Signature := Semantics.Signature.pairing

namespace App
abbrev BytesPart.Functor := AppF
def attackerKnows [Bytes.Def] [Bytes.Has AppF] : Bytes.AttackerKnows.Part AppF :=
  Tamarin.App.attackerKnows sig
end App

#combine +toplevel into Bytes, Bytes.AttackerKnows from Literal, Random, App

inductive Fact where
  | Token (i : Bytes)
  deriving DecidableEq

inductive Action where
  | Init (i : Bytes)
  | Use (i : Bytes)
  deriving DecidableEq

#combine +toplevel into ExecTrace, Trace.BaseAttackerKnows from
  Network,
  Random,
  PersistentGlobalState.State (LFact Fact),
  ProtocolEvent (RuleInstance Action)

structure Init.Vars where

def Init : Rule Fact Action where
  name := "Init"
  Vars := Init.Vars
  wf := fun _ => True
  nFresh := 1
  prems := fun _ _ => []
  actions := fun _ fr => [Action.Init fr[0]]
  concs := fun _ fr => [Fact.Token fr[0]]
  outs := fun _ _ => []

structure Use.Vars where
  i : Bytes

def Use : Rule Fact Action where
  name := "Use"
  Vars := Use.Vars
  wf := fun σ => IsNormal sig σ.i
  nFresh := 0
  prems := fun σ _ => [Prem.linear (LFact.user (Fact.Token σ.i))]
  actions := fun σ _ => [Action.Use σ.i]
  concs := fun _ _ => []
  outs := fun _ _ => []

def transition : TransitionSystem := theoryTransition [Init, Use]

def Restrictions (_tr : ExecTrace) : Prop := True

/-- lemma UseOnce: "All i #a #b. Use(i)@a & Use(i)@b ==> #a = #b" -/
def UseOnce : Prop :=
  AllTraces Action transition Restrictions (fun tr =>
    ∀ (i : Bytes) (a b : Nat),
      ActionAt tr a (LAction.user (Action.Use i)) →
      ActionAt tr b (LAction.user (Action.Use i)) → a = b)

/-! ### A trace that uses the same token twice -/

def run (tr : ExecTrace) (inp : transition.Input) : ExecTrace :=
  ((transition.step inp).2.run tr).2.val

def inInit : transition.Input := ⟨.rule ⟨0, by decide⟩, (⟨⟩, [])⟩
-- Init on the empty trace: fresh value at index 0, event at 1, `Token` stored at 2.
def inUse : transition.Input := ⟨.rule ⟨1, by decide⟩, ({ i := freshValue 0 }, [2])⟩

def tr1 : ExecTrace := run Trace.empty inInit
def tr2 : ExecTrace := run tr1 inUse
def tr3 : ExecTrace := run tr2 inUse

theorem tr3_reachable : tr3.Reachable transition :=
  .step inUse (.fresh _ (by native_decide))
    (.step inUse (.fresh _ (by native_decide))
      (.step inInit trivial .base))

def useEvent : RuleInstance Action :=
  mkInstance "Use" [Action.Use (freshValue 0)]
    [Prem.linear (LFact.user (Fact.Token (freshValue 0)))] [2]

theorem event3 : tr3.EventLoggedAt useEvent 3 := by
  rw [Trace.eventLoggedAt_iff_eventAt?_eq_some]; native_decide

theorem event4 : tr3.EventLoggedAt useEvent 4 := by
  rw [Trace.eventLoggedAt_iff_eventAt?_eq_some]; native_decide

/-- Without `Linear`, the token is used twice. -/
theorem tr3_not_linear : ¬ Linear Action tr3 := by
  intro h
  have := h 3 4 0 0 2 useEvent useEvent event3 event4 (by native_decide) (by native_decide)
  omega

/-- Hence `UseOnce` would be false if `Linear` were dropped from the statement. -/
theorem useOnce_needs_linear :
    ¬ ∀ tr : ExecTrace, tr.Reachable transition → Restrictions tr →
      ∀ (i : Bytes) (a b : Nat),
        ActionAt tr a (LAction.user (Action.Use i)) →
        ActionAt tr b (LAction.user (Action.Use i)) → a = b := by
  intro h
  have := h tr3 tr3_reachable trivial (freshValue 0) 3 4
    ⟨useEvent, event3, by native_decide⟩ ⟨useEvent, event4, by native_decide⟩
  omega

end TokenManual
