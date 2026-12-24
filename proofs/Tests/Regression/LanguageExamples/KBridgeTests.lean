/-
  The `K` bridge (D8, D31), instantiated for a generated theory. It assumes that DyLean's
  trace parts are disjoint (`EntriesDisjoint`); see `TamarinDyLean/Traces/Bridges.lean`.
-/
import Regression.LanguageExamples.ToySecrecyAuthentication
import TamarinDyLean.Traces.Bridges

open DY Tamarin

namespace ToySecrecyAuthentication.Proofs

open ToySecrecyAuthentication

/-- The `K` bridge for this theory: whatever the attacker sends, it knows. -/
theorem K_known (hd : EntriesDisjoint Fact Action) (tr : ExecTrace) (hr : tr.Reachable transition)
    (i : Nat) (m : Bytes) (h : ActionAt tr i (LAction.K m : LAction Action)) : m.AttackerKnows tr :=
  K_implies_AttackerKnows hd _ tr hr i m h

end ToySecrecyAuthentication.Proofs
