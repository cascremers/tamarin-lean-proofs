import External.looping_signal_revealing.SignalRevealing.Theory
import TamarinDyLean.ProtocolProofs.FactProjection

open Tamarin.Semantics CausalPredecessor

/-- A send or receive that keeps the current root key inherits it from its
    session. Starting or changing the root key logs its creation at that step. -/
theorem SignalRevealing.Auto_OuterLoopStep.proof : SignalRevealing.Auto_OuterLoopStep := by
  intro tr adm θ ht id hid a ha b hb rk hrk time h
  exact fullPredecessorUnlessSame SignalRevealing.deep "NewRootKey" "RootKey"
    [⟨"Session", false, some [0, 1, 4, 6]⟩] (by decide +kernel) (by decide +kernel) adm.1 h.1 h.2
