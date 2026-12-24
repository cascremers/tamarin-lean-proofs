-- The replay of Tamarin's trace for lemma `reachability_right` of `examples/features/auto-sources/tamarin-repo/related_work/StatVerif_ARR_CSF11/StatVerif_Security_Device-without-SL.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.features.auto_sources.tamarin_repo.related_work.StatVerif_ARR_CSF11.StatVerif_Security_Device_without_SL.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.features.auto_sources.tamarin_repo.related_work.StatVerif_ARR_CSF11.StatVerif_Security_Device_without_SL.ReplayModel

set_option tamarin.corpusLemmas true

namespace StatVerif_Security_Device.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def i1 : transition.Input := ⟨.isend, (.pub "right" : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"sk", .fresh⟩, .fresh 2)]
def i2 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"x", .fresh⟩, .fresh 7), (⟨"y", .fresh⟩, .fresh 8), (⟨"key", .msg⟩, .app "pk" [.fresh 2])]
def i3 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [5])⟩
def s3 : ExecTrace := runStep transition s2 i3
def i4 : transition.Input := ⟨.isend, (.app "aenc" [.app "pair" [.fresh 7, .fresh 8], .app "pk" [.fresh 2]] : GTerm).eval sig⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"config", .msg⟩, .pub "right"), (⟨"sk", .msg⟩, .fresh 2)]
def i5 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [4, 1])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"sk", .msg⟩, .fresh 2), (⟨"x", .msg⟩, .fresh 7), (⟨"y", .msg⟩, .fresh 8)]
def i6 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [14, 12])⟩
def s6 : ExecTrace := runStep transition s5 i6
def i7 : transition.Input := ⟨.isend, (.fresh 8 : GTerm).eval sig⟩
def s7 : ExecTrace := runStep transition s6 i7

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.pub "right") _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig StatVerif_Security_Device.NewDevice.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig StatVerif_Security_Device.Alice.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (Deriv.sound sig s3 (.sent 10) _ (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig StatVerif_Security_Device.ConfigureDevice.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig StatVerif_Security_Device.UseRightDevice.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (Deriv.sound sig s6 (.sent 16) _ (by native_decide))

theorem reachable : s7.Reachable transition := r7

theorem linear : Linear TamarinDyLean.DFact s7 := linear_of_nodup s7 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s7).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s7 StatVerif_Security_Device.reachability_right.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s7))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s7 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : StatVerif_Security_Device.reachability_right := (semantics_iff StatVerif_Security_Device.reachability_right.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s7, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s7) (by native_decide)⟩
end StatVerif_Security_Device.Replay
