-- The replay of Tamarin's trace for lemma `functional` of `examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/HPagree+untrained.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.HPagree.Variants.untrained.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.HPagree.Variants.untrained.ReplayModel

set_option tamarin.corpusLemmas true
set_option tamarin.flags "untrained"
set_option tamarin.namespaceSuffix "_untrained"

namespace HPagree_untrained.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"m", .fresh⟩, .fresh 0), (⟨"H", .pub⟩, .pub "H1"), (⟨"P", .pub⟩, .pub "$P")]
def i1 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"m", .fresh⟩, .fresh 6), (⟨"H", .pub⟩, .pub "H1"), (⟨"P", .pub⟩, .pub "$P.1")]
def i2 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"m", .fresh⟩, .fresh 12), (⟨"H", .pub⟩, .pub "H1"), (⟨"P", .pub⟩, .pub "$P.2")]
def i3 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"m", .fresh⟩, .fresh 18), (⟨"H", .pub⟩, .pub "H1"), (⟨"P", .pub⟩, .pub "$P.3")]
def i4 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"H", .pub⟩, .pub "H1"), (⟨"goal", .pub⟩, .pub "running")]
def i5 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"m", .fresh⟩, .fresh 25), (⟨"H", .pub⟩, .pub "H1"), (⟨"P", .pub⟩, .pub "$P.4")]
def i6 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"m", .fresh⟩, .fresh 31), (⟨"H", .pub⟩, .pub "H1"), (⟨"P", .pub⟩, .pub "$P.5")]
def i7 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"m", .fresh⟩, .fresh 37), (⟨"H", .pub⟩, .pub "H1"), (⟨"P", .pub⟩, .pub "$P.6")]
def i8 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"m", .fresh⟩, .fresh 43), (⟨"H", .pub⟩, .pub "H1"), (⟨"P", .pub⟩, .pub "$P")]
def i9 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .fresh 0), (⟨"A", .pub⟩, .pub "$A.1"), (⟨"H", .pub⟩, .pub "H1"), (⟨"t", .pub⟩, .pub "m")]
def i10 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [5])⟩
def s10 : ExecTrace := runStep transition s9 i10
def i11 : transition.Input := ⟨.isend, (.app "pair" [.pub "m", .fresh 0] : GTerm).eval sig⟩
def s11 : ExecTrace := runStep transition s10 i11
def i12 : transition.Input := ⟨.isend, (.app "pair" [.pub "m", .fresh 0] : GTerm).eval sig⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .fresh 0), (⟨"A", .pub⟩, .pub "$A"), (⟨"H", .pub⟩, .pub "H1"), (⟨"t", .pub⟩, .pub "m")]
def i13 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [52])⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .fresh 0), (⟨"A", .pub⟩, .pub "$P"), (⟨"H", .pub⟩, .pub "H1"), (⟨"t", .pub⟩, .pub "m")]
def i14 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [56])⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "m", .fresh 0]), (⟨"A", .pub⟩, .pub "H1"), (⟨"B", .pub⟩, .pub "$P")]
def i15 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [58])⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "m", .fresh 0]), (⟨"A", .pub⟩, .pub "H1"), (⟨"B", .pub⟩, .pub "$P")]
def i16 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [60])⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"m", .msg⟩, .fresh 0), (⟨"H", .pub⟩, .pub "H1"), (⟨"P", .pub⟩, .pub "$P")]
def i17 : transition.Input := ⟨.rule ⟨14, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [46, 62])⟩
def s17 : ExecTrace := runStep transition s16 i17
def bs18 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .fresh 0), (⟨"A", .pub⟩, .pub "$A.2"), (⟨"H", .pub⟩, .pub "H1"), (⟨"t", .pub⟩, .pub "m")]
def i18 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [54])⟩
def s18 : ExecTrace := runStep transition s17 i18
def bs19 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .fresh 0), (⟨"A", .pub⟩, .pub "$P"), (⟨"H", .pub⟩, .pub "H1"), (⟨"t", .pub⟩, .pub "m")]
def i19 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs19, [65])⟩
def s19 : ExecTrace := runStep transition s18 i19

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig HPagree_untrained.Setup.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig HPagree_untrained.Setup.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig HPagree_untrained.Setup.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig HPagree_untrained.Setup.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig HPagree_untrained.H_Claim.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig HPagree_untrained.Setup.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig HPagree_untrained.Setup.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig HPagree_untrained.Setup.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig HPagree_untrained.Setup.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig HPagree_untrained.H_Send_I.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (Deriv.sound sig s10 (.app "pair" [.pub "m", .app "snd" [.sent 50]]) _ (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (Deriv.sound sig s11 (.app "pair" [.pub "m", .app "snd" [.sent 50]]) _ (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig HPagree_untrained.H_Receive_I.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig HPagree_untrained.H_Send_S.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig HPagree_untrained.ChanOut_S.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig HPagree_untrained.ChanIn_S.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig HPagree_untrained.P_1.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (TamarinDyLean.Replay.wf sig HPagree_untrained.H_Receive_I.deep bs18 (by native_decide) (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (TamarinDyLean.Replay.wf sig HPagree_untrained.H_Send_S.deep bs19 (by native_decide) (by native_decide))

theorem reachable : s19.Reachable transition := r19

theorem linear : Linear TamarinDyLean.DFact s19 := linear_of_nodup s19 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s19).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s19 HPagree_untrained.functional.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s19))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s19 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : HPagree_untrained.functional := (semantics_iff HPagree_untrained.functional.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s19, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s19) (by native_decide)⟩
end HPagree_untrained.Replay
