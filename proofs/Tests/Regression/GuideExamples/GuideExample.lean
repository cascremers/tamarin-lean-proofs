/-
  The example of the reader's guide (`docs/checking-the-embedding.md`, §2): a small theory, and
  the Lean definitions that the `theory` command generates for it, stated here so that
  `lake build` checks what the guide shows.
-/
import TamarinDyLean.ProofFixture
#tamarin_proof_fixture

theory GuideExample begin

builtins: asymmetric-encryption

rule Register:
  [ Fr(~ltk) ] --> [ !Ltk($A, ~ltk), !Pk($A, pk(~ltk)), Out(pk(~ltk)) ]

rule Client:
  let c = aenc(~k, pkS) in
  [ Fr(~k), !Pk($S, pkS) ] --[ Sent($S, ~k) ]-> [ Out(c) ]

rule Server:
  [ !Ltk($S, ~ltkS), In(aenc(k, pk(~ltkS))) ] --[ Got($S, k) ]-> [ ]

restriction OneKeyPerServer:
  All S k1 k2 #i #j. Got(S, k1) @ #i & Got(S, k2) @ #j ==> #i = #j

lemma Secrecy:
  All S k #i #j. Sent(S, k) @ #i & K(k) @ #j ==> F

lemma Executable: exists-trace
  Ex S k #i #j. Sent(S, k) @ #i & Got(S, k) @ #j

end

namespace GuideExample

open Tamarin

/-- The rule `Client` as a record (the kernel-checked equation `Client.eq_1`). -/
example : Client =
    { name := "Client", Vars := Client.Vars,
      wf := fun σ => isPub σ.S = true ∧ IsNormal sig σ.pkS,
      nFresh := 1,
      prems := fun σ _ => [Prem.persistent (LFact.user (Fact.Pk σ.S σ.pkS))],
      actions := fun σ fr => [Action.Sent σ.S (Client.k fr)],
      concs := fun _ _ => [],
      outs := fun σ fr => [Client.c σ fr] } := Client.eq_1

/-- `~k` is the rule's first fresh value, and `let c = aenc(~k, pkS)` a definition. -/
example (σ : Client.Vars) (fr : Vector DY.Bytes 1) :
    Client.k fr = fr[0] ∧ Client.c σ fr = app sig "aenc" [Client.k fr, σ.pkS] := ⟨rfl, rfl⟩

/-- A premise `In(m)` and a persistent premise, in the rule `Server`. -/
example (σ : Server.Vars) (fr : Vector DY.Bytes 0) :
    Server.prems σ fr =
      [Prem.persistent (LFact.user (Fact.Ltk σ.S σ.ltkS)),
       Prem.linear (LFact.In (app sig "aenc" [σ.k, app sig "pk" [σ.ltkS]]))] := by
  simp [Server]

/-- The theory's transition system. -/
example : transition = theoryTransition (F := Fact) (A := Action) [Register, Client, Server] := rfl

/-- The restriction, a property of a trace. -/
example (tr : DY.ExecTrace) : OneKeyPerServer tr =
    ∀ (S k1 k2 : DY.Bytes) (i j : Nat),
      ActionAt tr i (LAction.user (Action.Got S k1)) ∧ ActionAt tr j (LAction.user (Action.Got S k2)) →
        i = j := rfl

/-- The all-traces lemma. -/
example : Secrecy =
    AllTraces Action transition Restrictions fun tr =>
      ∀ (S k : DY.Bytes) (i j : Nat),
        ActionAt tr i (LAction.user (Action.Sent S k)) ∧ ActionAt tr j (LAction.K k : LAction Action) → False := rfl

/-- The exists-trace lemma. -/
example : Executable =
    ExistsTrace Action transition Restrictions fun tr =>
      ∃ (S k : DY.Bytes) (i j : Nat),
        ActionAt tr i (LAction.user (Action.Sent S k)) ∧ ActionAt tr j (LAction.user (Action.Got S k)) := rfl

end GuideExample
