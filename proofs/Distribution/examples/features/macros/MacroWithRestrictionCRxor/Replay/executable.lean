-- The replay of Tamarin's trace for lemma `executable` of `examples/features/macros/MacroWithRestrictionCRxor.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.features.macros.MacroWithRestrictionCRxor.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.features.macros.MacroWithRestrictionCRxor.ReplayModel

set_option tamarin.corpusLemmas true

namespace MacroWithRestrictionCRXOR.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"na", .fresh⟩, .fresh 0)]
def i1 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def i2 : transition.Input := ⟨.isend, (.fresh 0 : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"k", .fresh⟩, .fresh 6)]
def i3 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"k", .fresh⟩, .fresh 6), (⟨"nb", .fresh⟩, .fresh 10), (⟨"na", .msg⟩, .fresh 0), (⟨"zero", .msg⟩, .app "zero" [])]
def i4 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [5, 9])⟩
def s4 : ExecTrace := runStep transition s3 i4
def i5 : transition.Input := ⟨.isend, (.app "pair" [.app "h" [.app "xor" [.fresh 6, .app "xor" [.fresh 0, .fresh 10]]], .fresh 10] : GTerm).eval sig⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"k", .fresh⟩, .fresh 6), (⟨"na", .fresh⟩, .fresh 0), (⟨"m", .msg⟩, .app "h" [.app "xor" [.fresh 6, .app "xor" [.fresh 0, .fresh 10]]]), (⟨"nb", .msg⟩, .fresh 10)]
def i6 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [2, 8, 14])⟩
def s6 : ExecTrace := runStep transition s5 i6

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig MacroWithRestrictionCRXOR.initiator.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.sent 3) _ (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig MacroWithRestrictionCRXOR.Setup.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig MacroWithRestrictionCRXOR.responder.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (Deriv.sound sig s4 (.app "pair" [.app "fst" [.sent 12], .app "snd" [.sent 12]]) _ (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig MacroWithRestrictionCRXOR.initiator2.deep bs6 (by native_decide) (by native_decide))

theorem reachable : s6.Reachable transition := r6

theorem linear : Linear TamarinDyLean.DFact s6 := linear_of_nodup s6 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s6).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s6 MacroWithRestrictionCRXOR.executable.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s6))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s6 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : MacroWithRestrictionCRXOR.executable := (semantics_iff MacroWithRestrictionCRXOR.executable.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s6, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s6) (by native_decide)⟩
end MacroWithRestrictionCRXOR.Replay
