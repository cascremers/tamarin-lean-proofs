-- The replay of Tamarin's trace for lemma `eCK_initiator_key` of `examples/csf12/KEA_plus_eCK.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.csf12.KEA_plus_eCK.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.csf12.KEA_plus_eCK.ReplayModel

set_option tamarin.corpusLemmas true

namespace KEA_plus_eCK.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def i1 : transition.Input := ⟨.isend, (.app "DH_neutral" [] : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"lk", .fresh⟩, .fresh 2), (⟨"A", .pub⟩, .pub "$I")]
def i2 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"ekI", .fresh⟩, .fresh 7), (⟨"lkI", .fresh⟩, .fresh 2), (⟨"I", .pub⟩, .pub "$I"), (⟨"R", .pub⟩, .pub "$R")]
def i3 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [4])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"lk", .fresh⟩, .fresh 12), (⟨"A", .pub⟩, .pub "$R")]
def i4 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"ekI", .fresh⟩, .fresh 7), (⟨"lkI", .fresh⟩, .fresh 2), (⟨"lkR", .fresh⟩, .fresh 12), (⟨"Y", .msg⟩, .app "DH_neutral" []), (⟨"hkI", .msg⟩, .app "exp" [.pub "g", .fresh 7]), (⟨"I", .pub⟩, .pub "$I"), (⟨"R", .pub⟩, .pub "$R")]
def i5 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [9, 1, 15])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"ekA", .fresh⟩, .fresh 7)]
def i6 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [10])⟩
def s6 : ExecTrace := runStep transition s5 i6
def i7 : transition.Input := ⟨.isend, (.app "h" [.app "pair" [.app "DH_neutral" [], .app "pair" [.app "exp" [.pub "g", .app "mult" [.fresh 7, .fresh 12]], .app "pair" [.pub "$I", .pub "$R"]]]] : GTerm).eval sig⟩
def s7 : ExecTrace := runStep transition s6 i7

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.app "DH_neutral" []) _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig KEA_plus_eCK.generate_ltk.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig KEA_plus_eCK.Init_1.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig KEA_plus_eCK.generate_ltk.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig KEA_plus_eCK.Init_2.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig KEA_plus_eCK.Ephk_reveal.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (Deriv.sound sig s6 (.app "h" [.app "pair" [.app "DH_neutral" [], .app "pair" [.app "exp" [.sent 16, .sent 20], .app "pair" [.pub "$I", .pub "$R"]]]]) _ (by native_decide))

theorem reachable : s7.Reachable transition := r7

theorem linear : Linear TamarinDyLean.DFact s7 := linear_of_nodup s7 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s7).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s7 KEA_plus_eCK.eCK_initiator_key.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s7))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s7 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem refutation : ¬ KEA_plus_eCK.eCK_initiator_key := fun h => TamarinDyLean.ev_false (actionAt_iff s7) (by native_decide) (((semantics_iff KEA_plus_eCK.eCK_initiator_key.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s7 reachable linear restrictions_hold)
end KEA_plus_eCK.Replay
