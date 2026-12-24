-- The replay of Tamarin's trace for lemma `no_dec` of `examples/regression/trace/soundness-sapic-destructor-variable-clash.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.regression.trace.soundness_sapic_destructor_variable_clash.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.regression.trace.soundness_sapic_destructor_variable_clash.ReplayModel

set_option tamarin.corpusLemmas true

namespace SoundnessSapicDestructorVariableClash.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := []
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := []
def i2 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [1])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := []
def i3 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [4])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"sk.1", .msg⟩, .fresh 7)]
def i4 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [6])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"sk.1", .msg⟩, .fresh 7)]
def i5 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [9])⟩
def s5 : ExecTrace := runStep transition s4 i5
def i6 : transition.Input := ⟨.isend, (.app "aenc" [.pub "?m", .app "pk" [.fresh 7]] : GTerm).eval sig⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"sk.1", .msg⟩, .fresh 7), (⟨"x.2", .msg⟩, .app "aenc" [.pub "?m", .app "pk" [.fresh 7]])]
def i7 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [11, 14])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"sk.1", .msg⟩, .fresh 7), (⟨"x.2", .msg⟩, .app "aenc" [.pub "?m", .app "pk" [.fresh 7]])]
def i8 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [16])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"sk.1", .msg⟩, .fresh 7), (⟨"x.2", .msg⟩, .app "aenc" [.pub "?m", .app "pk" [.fresh 7]]), (⟨"x.3", .msg⟩, .pub "?m"), (⟨"x.4", .msg⟩, .fresh 7)]
def i9 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [18])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"m.1", .msg⟩, .pub "?m"), (⟨"sk.1", .msg⟩, .fresh 7), (⟨"x.2", .msg⟩, .app "aenc" [.pub "?m", .app "pk" [.fresh 7]])]
def i10 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [20])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"m.1", .msg⟩, .pub "?m"), (⟨"sk.1", .msg⟩, .fresh 7), (⟨"x.2", .msg⟩, .app "aenc" [.pub "?m", .app "pk" [.fresh 7]])]
def i11 : transition.Input := ⟨.rule ⟨15, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [22])⟩
def s11 : ExecTrace := runStep transition s10 i11

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig SoundnessSapicDestructorVariableClash.Init.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig SoundnessSapicDestructorVariableClash.p_0_.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig SoundnessSapicDestructorVariableClash.B_0_2.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig SoundnessSapicDestructorVariableClash.newsk_0_21.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig SoundnessSapicDestructorVariableClash.outpksk_0_211.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (Deriv.sound sig s5 (.app "aenc" [.pub "?m", .sent 12]) _ (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig SoundnessSapicDestructorVariableClash.inx_0_2111.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig SoundnessSapicDestructorVariableClash.letmadecxsk_0_21111.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig SoundnessSapicDestructorVariableClash.letmadecxsk_1_21111.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig SoundnessSapicDestructorVariableClash.letmadecxsk_3_21111.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig SoundnessSapicDestructorVariableClash.eventDecm_0_211111.deep bs11 (by native_decide) (by native_decide))

theorem reachable : s11.Reachable transition := r11

theorem linear : Linear TamarinDyLean.DFact s11 := linear_of_nodup s11 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s11).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s11 SoundnessSapicDestructorVariableClash.no_dec.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s11))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s11 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem refutation : ¬ SoundnessSapicDestructorVariableClash.no_dec := fun h => TamarinDyLean.ev_false (actionAt_iff s11) (by native_decide) (((semantics_iff SoundnessSapicDestructorVariableClash.no_dec.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s11 reachable linear restrictions_hold)
end SoundnessSapicDestructorVariableClash.Replay
