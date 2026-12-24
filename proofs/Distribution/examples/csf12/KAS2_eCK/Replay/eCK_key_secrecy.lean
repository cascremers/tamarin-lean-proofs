-- The replay of Tamarin's trace for lemma `eCK_key_secrecy` of `examples/csf12/KAS2_eCK.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.csf12.KAS2_eCK.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.csf12.KAS2_eCK.ReplayModel

set_option tamarin.corpusLemmas true

namespace KAS2_eCK.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"ltkA", .fresh⟩, .fresh 0), (⟨"A", .pub⟩, .pub "$R")]
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"ltkA", .fresh⟩, .fresh 5), (⟨"A", .pub⟩, .pub "$I")]
def i2 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"ltkA", .fresh⟩, .fresh 10), (⟨"A", .pub⟩, .pub "$I")]
def i3 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"lkI", .fresh⟩, .fresh 10), (⟨"m1", .fresh⟩, .fresh 15), (⟨"pkR", .msg⟩, .app "pk" [.fresh 0]), (⟨"I", .pub⟩, .pub "$I"), (⟨"R", .pub⟩, .pub "$R")]
def i4 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [12, 3])⟩
def s4 : ExecTrace := runStep transition s3 i4
def i5 : transition.Input := ⟨.isend, (.app "aenc" [.fresh 15, .app "pk" [.fresh 0]] : GTerm).eval sig⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"lkR", .fresh⟩, .fresh 0), (⟨"m2", .fresh⟩, .fresh 22), (⟨"c1", .msg⟩, .app "aenc" [.fresh 15, .app "pk" [.fresh 0]]), (⟨"pkI", .msg⟩, .app "pk" [.fresh 5]), (⟨"I", .pub⟩, .pub "$I"), (⟨"R", .pub⟩, .pub "$R")]
def i6 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [21, 2, 8])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"ek", .fresh⟩, .fresh 15), (⟨"s", .fresh⟩, .fresh 15)]
def i7 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [18])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"ek", .fresh⟩, .fresh 22), (⟨"s", .fresh⟩, .fresh 22)]
def i8 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [25])⟩
def s8 : ExecTrace := runStep transition s7 i8
def i9 : transition.Input := ⟨.isend, (.app "KDF" [.app "pair" [.fresh 15, .app "pair" [.fresh 22, .app "pair" [.pub "$I", .app "pair" [.pub "$R", .app "pair" [.app "aenc" [.fresh 15, .app "pk" [.fresh 0]], .app "aenc" [.fresh 22, .app "pk" [.fresh 5]]]]]]]] : GTerm).eval sig⟩
def s9 : ExecTrace := runStep transition s8 i9
def i10 : transition.Input := ⟨.isend, (.app "MAC" [.app "KDF" [.app "pair" [.fresh 15, .app "pair" [.fresh 22, .app "pair" [.pub "$I", .app "pair" [.pub "$R", .app "pair" [.app "aenc" [.fresh 15, .app "pk" [.fresh 0]], .app "aenc" [.fresh 22, .app "pk" [.fresh 5]]]]]]]], .app "pair" [.pub "Init", .app "pair" [.pub "$I", .app "pair" [.pub "$R", .app "pair" [.app "aenc" [.fresh 15, .app "pk" [.fresh 0]], .app "aenc" [.fresh 22, .app "pk" [.fresh 5]]]]]]] : GTerm).eval sig⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"lkR", .fresh⟩, .fresh 0), (⟨"m2", .fresh⟩, .fresh 22), (⟨"c1", .msg⟩, .app "aenc" [.fresh 15, .app "pk" [.fresh 0]]), (⟨"c2", .msg⟩, .app "aenc" [.fresh 22, .app "pk" [.fresh 5]]), (⟨"m1", .msg⟩, .fresh 15), (⟨"I", .pub⟩, .pub "$I"), (⟨"R", .pub⟩, .pub "$R")]
def i11 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [24, 34])⟩
def s11 : ExecTrace := runStep transition s10 i11

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig KAS2_eCK.Register_pk.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig KAS2_eCK.Register_pk.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig KAS2_eCK.Register_pk.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig KAS2_eCK.Init_1.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (Deriv.sound sig s4 (.sent 19) _ (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig KAS2_eCK.Resp_1.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig KAS2_eCK.Ephk_reveal.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig KAS2_eCK.Ephk_reveal.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (Deriv.sound sig s8 (.app "KDF" [.app "pair" [.sent 28, .app "pair" [.sent 30, .app "pair" [.pub "$I", .app "pair" [.pub "$R", .app "pair" [.sent 19, .app "fst" [.sent 26]]]]]]]) _ (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (Deriv.sound sig s9 (.app "MAC" [.app "KDF" [.app "pair" [.sent 28, .app "pair" [.sent 30, .app "pair" [.pub "$I", .app "pair" [.pub "$R", .app "pair" [.sent 19, .app "fst" [.sent 26]]]]]]], .app "pair" [.pub "Init", .app "pair" [.pub "$I", .app "pair" [.pub "$R", .app "pair" [.sent 19, .app "fst" [.sent 26]]]]]]) _ (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig KAS2_eCK.Resp_2.deep bs11 (by native_decide) (by native_decide))

theorem reachable : s11.Reachable transition := r11

theorem linear : Linear TamarinDyLean.DFact s11 := linear_of_nodup s11 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s11).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s11 KAS2_eCK.eCK_key_secrecy.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s11))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s11 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem refutation : ¬ KAS2_eCK.eCK_key_secrecy := fun h => TamarinDyLean.ev_false (actionAt_iff s11) (by native_decide) (((semantics_iff KAS2_eCK.eCK_key_secrecy.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s11 reachable linear restrictions_hold)
end KAS2_eCK.Replay
