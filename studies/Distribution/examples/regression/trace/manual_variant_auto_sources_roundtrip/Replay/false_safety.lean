-- The replay of Tamarin's trace for lemma `false_safety` of `examples/regression/trace/manual-variant-auto-sources-roundtrip.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.regression.trace.manual_variant_auto_sources_roundtrip.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.regression.trace.manual_variant_auto_sources_roundtrip.ReplayModel

set_option tamarin.corpusLemmas true

namespace ManualVariantAutoSourcesRoundtrip.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def i1 : transition.Input := ⟨.isend, (.app "pair" [.pub "?cipher", .pub "?cipher"] : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
def i2 : transition.Input := ⟨.isend, (.pub "?key" : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"cipher", .msg⟩, .pub "?cipher"), (⟨"key", .msg⟩, .pub "?key")]
def i3 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [1, 3])⟩
def s3 : ExecTrace := runStep transition s2 i3

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.app "pair" [.pub "?cipher", .pub "?cipher"]) _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.pub "?key") _ (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig ManualVariantAutoSourcesRoundtrip.Emit___VARIANT_1.deep bs3 (by native_decide) (by native_decide))

theorem reachable : s3.Reachable transition := r3

theorem linear : Linear TamarinDyLean.DFact s3 := linear_of_nodup s3 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s3).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate (((e.actions.filter fun a => match a with | .K _ => true | .user u => u.name != "Guard'cancel").map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s3 ManualVariantAutoSourcesRoundtrip.false_safety.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s3))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s3 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem refutation : ¬ ManualVariantAutoSourcesRoundtrip.false_safety := fun h => TamarinDyLean.ev_false (actionAt_iff s3) (by native_decide) (((semantics_iff ManualVariantAutoSourcesRoundtrip.false_safety.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s3 reachable linear restrictions_hold)
end ManualVariantAutoSourcesRoundtrip.Replay
