import TamarinDyLean.ProtocolProofs.GroundBindings
import TamarinDyLean.ProtocolProofs.GroundSingle
import TamarinDyLean.Replay.Kernel

/- All six flags add rules after Late, Backtrack and Ambiguous. Check the
same witnesses against each configured rule list and its own restrictions. -/
namespace AlignmentWitness
open Tamarin.Semantics GroundExecution

/-- Both Backtrack and Ambiguous have empty premises. Give the public
variables a and b their namesake constants in the chosen rule. -/
def pairRun (T : Theory) (k : Nat) (bound : k < T.rules.length) : List (Application T) :=
  [GroundBindings.protocolStep T k bound { publicNames := [("a","a"),("b","b")] }]

/-- Supply both inputs of Late with b. Its first sixteen actions have
argument a, and the next sixteen have argument w = b. -/
def lateRun (T : Theory) (bound : 0 < T.rules.length) : List (Application T) :=
  [publicName T "b", send T (.pub "b"), send T (.pub "b"),
   GroundBindings.protocolStep T 0 bound { messages := [("y",.pub "b"),("w",.pub "b")] }]

scoped macro "alignment_trace " steps:term : tactic =>
  `(tactic| (
    refine ⟨actionsTrace $steps, ⟨isTrace_singleFresh
      (by decide +kernel) (by decide +kernel), by intro r hr; contradiction⟩, ?_⟩
    intro θ _))

/-- The two actions of Ambiguous are Pair(a ++ b) and Pick(b). -/
scoped macro "alignment_choice " T:ident : tactic =>
  `(tactic| (
    alignment_trace (pairRun $T 2 (by decide))
    exact ⟨(1 : Nat), ⟨1, rfl, ⟨by decide, by decide +kernel⟩, .head _⟩,
      ⟨1, rfl, ⟨by decide, by decide +kernel⟩, .tail _ (.head _)⟩⟩))

/-- Both Candidate actions occur together with Following(b). -/
scoped macro "alignment_backtrack " T:ident : tactic =>
  `(tactic| (
    alignment_trace (pairRun $T 1 (by decide))
    exact ⟨(1 : Nat), ⟨1, rfl, ⟨by decide, by decide +kernel⟩, .head _⟩,
      ⟨1, rfl, ⟨by decide, by decide +kernel⟩, .tail _ (.head _)⟩,
      ⟨1, rfl, ⟨by decide, by decide +kernel⟩, .tail _ (.tail _ (.head _))⟩⟩))

scoped macro "alignment_late " T:ident : tactic =>
  `(tactic| (
    let steps := lateRun $T (by decide)
    alignment_trace steps
    exact ⟨(4 : Nat), hasAction_sound (rep := .identity _) (as := steps)
      (i := 3) (name := "A") (args := [.pub "b".toUTF8]) (by decide +kernel)⟩))

/-- Specialize the claimed exclusion of all A actions to the witness of late. -/
scoped macro "alignment_counterexample " T:ident seenLate:ident : tactic =>
  `(tactic| (
    intro h
    obtain ⟨tr, adm, seen⟩ := $seenLate
    let b : GroundBindings (Theory.sig $T) := {}
    let θ : Valuation FV PV := ⟨b.subst, fun _ => 0⟩
    obtain ⟨i, hi⟩ := seen θ b.sorted
    exact h tr adm θ b.sorted (.pub "b".toUTF8) (.pub _) i hi))

end AlignmentWitness
