import TamarinDyLean.Replay.Semantics

/-! Compact certificates for repeated handovers. A plan records one substitution
and the stored-premise indices per rule. Network steps specify both the message
and its derivation. The elaborator proves reachability by induction over the
plan in the importing model, followed by linearity of the resulting trace. -/

namespace HandoverSteps
open Tamarin TamarinDyLean.Replay

inductive Step where
  | applyRule (name : String) (index : Nat) (bindings : Bindings) (sources : List Nat)
  | input (message : GTerm) (proof : Deriv)

instance : Inhabited Step := ⟨.input (.pub "") (.pub "")⟩

def Step.bindings : Step → Bindings
  | .applyRule _ _ bs _ => bs
  | .input .. => []

def Step.message : Step → GTerm
  | .input m _ => m
  | .applyRule .. => .pub ""

def Step.derivation : Step → Deriv
  | .input _ d => d
  | .applyRule .. => .pub ""

open Lean Elab Command

private def emit (s : String) : CommandElabM Unit := do
  match Parser.runParserCategory (← getEnv) `command s "<handover>" with
  | .error msg => throwError "could not parse step: {msg}"
  | .ok stx => elabCommand stx

def replay (plan : Array Step) : CommandElabM Unit := do
  emit "def s0 : ExecTrace := Trace.empty"
  emit "theorem r0 : s0.Reachable transition := .base"
  for step in plan, i in [0:plan.size] do
    let j := i + 1
    let (inp, proof) ← match step with
      | .applyRule name index _ hs => do
        emit s!"def bs{j} := itinerary[{i}]!.bindings"
        pure (s!"⟨.rule ⟨{index}, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs{j}, {hs})⟩",
          s!"TamarinDyLean.Replay.wf sig {name}.deep bs{j} (by native_decide) (by native_decide)")
      | .input .. => pure (s!"⟨.isend, itinerary[{i}]!.message.eval sig⟩",
          s!"Deriv.sound sig s{i} itinerary[{i}]!.derivation _ (by native_decide)")
    emit s!"def i{j} : transition.Input := {inp}"
    emit s!"def s{j} : ExecTrace := runStep transition s{i} i{j}"
    emit s!"theorem r{j} : s{j}.Reachable transition := reachable_step r{i} i{j} ({proof})"
  emit s!"theorem reachable : s{plan.size}.Reachable transition := r{plan.size}"
  emit s!"theorem linear : Linear TamarinDyLean.DFact s{plan.size} := linear_of_nodup s{plan.size} (by native_decide)"

end HandoverSteps
