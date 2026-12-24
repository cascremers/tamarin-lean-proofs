-- The replay of Tamarin's trace for lemma `functional` of `examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/HPagree+ruleBased.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.HPagree.Variants.ruleBased.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.HPagree.Variants.ruleBased.ReplayModel

set_option tamarin.corpusLemmas true
set_option tamarin.flags "ruleBased"
set_option tamarin.namespaceSuffix "_ruleBased"

namespace HPagree_ruleBased.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"m", .fresh⟩, .fresh 0), (⟨"H", .pub⟩, .pub "H1"), (⟨"P", .pub⟩, .pub "$P")]
def i1 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"H", .pub⟩, .pub "H1"), (⟨"goal", .pub⟩, .pub "running")]
def i2 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"H", .pub⟩, .pub "H1"), (⟨"goal", .pub⟩, .pub "running")]
def i3 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"H", .pub⟩, .pub "H1"), (⟨"goal", .pub⟩, .pub "running")]
def i4 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"H", .pub⟩, .pub "H1"), (⟨"goal", .pub⟩, .pub "running")]
def i5 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .fresh 0), (⟨"A", .pub⟩, .pub "$A.1"), (⟨"H", .pub⟩, .pub "H1"), (⟨"t", .pub⟩, .pub "m")]
def i6 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [5])⟩
def s6 : ExecTrace := runStep transition s5 i6
def i7 : transition.Input := ⟨.isend, (.app "pair" [.pub "m", .fresh 0] : GTerm).eval sig⟩
def s7 : ExecTrace := runStep transition s6 i7
def i8 : transition.Input := ⟨.isend, (.app "pair" [.pub "m", .fresh 0] : GTerm).eval sig⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .fresh 0), (⟨"A", .pub⟩, .pub "$A"), (⟨"H", .pub⟩, .pub "H1"), (⟨"t", .pub⟩, .pub "m")]
def i9 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [13])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .fresh 0), (⟨"A", .pub⟩, .pub "$P"), (⟨"H", .pub⟩, .pub "H1"), (⟨"t", .pub⟩, .pub "m")]
def i10 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [17])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "m", .fresh 0]), (⟨"A", .pub⟩, .pub "H1"), (⟨"B", .pub⟩, .pub "$P")]
def i11 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [19])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "m", .fresh 0]), (⟨"A", .pub⟩, .pub "H1"), (⟨"B", .pub⟩, .pub "$P")]
def i12 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [21])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"m", .msg⟩, .fresh 0), (⟨"H", .pub⟩, .pub "H1"), (⟨"P", .pub⟩, .pub "$P")]
def i13 : transition.Input := ⟨.rule ⟨14, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [3, 23])⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .fresh 0), (⟨"A", .pub⟩, .pub "$A.2"), (⟨"H", .pub⟩, .pub "H1"), (⟨"t", .pub⟩, .pub "m")]
def i14 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [15])⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .fresh 0), (⟨"A", .pub⟩, .pub "$P"), (⟨"H", .pub⟩, .pub "H1"), (⟨"t", .pub⟩, .pub "m")]
def i15 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [26])⟩
def s15 : ExecTrace := runStep transition s14 i15

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig HPagree_ruleBased.Setup.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig HPagree_ruleBased.H_Claim.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig HPagree_ruleBased.H_Claim.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig HPagree_ruleBased.H_Claim.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig HPagree_ruleBased.H_Claim.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig HPagree_ruleBased.H_Send_I.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (Deriv.sound sig s6 (.app "pair" [.pub "m", .app "snd" [.sent 11]]) _ (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (Deriv.sound sig s7 (.app "pair" [.pub "m", .app "snd" [.sent 11]]) _ (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig HPagree_ruleBased.H_Receive_I.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig HPagree_ruleBased.H_Send_S.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig HPagree_ruleBased.ChanOut_S.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig HPagree_ruleBased.ChanIn_S.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig HPagree_ruleBased.P_1.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig HPagree_ruleBased.H_Receive_I.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig HPagree_ruleBased.H_Send_S.deep bs15 (by native_decide) (by native_decide))

theorem reachable : s15.Reachable transition := r15

theorem linear : Linear TamarinDyLean.DFact s15 := linear_of_nodup s15 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s15).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s15 HPagree_ruleBased.functional.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s15))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s15 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : HPagree_ruleBased.functional := (semantics_iff HPagree_ruleBased.functional.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s15, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s15) (by native_decide)⟩
end HPagree_ruleBased.Replay
