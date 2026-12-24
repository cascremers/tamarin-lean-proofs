-- The replay of Tamarin's trace for lemma `keaplus_responder_key` of `examples/csf12/KEA_plus_KCI_multiplePK.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.csf12.KEA_plus_KCI_multiplePK.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.csf12.KEA_plus_KCI_multiplePK.ReplayModel

set_option tamarin.corpusLemmas true

namespace KEA_plus_KCI_multiplePK.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"lk", .fresh⟩, .fresh 0), (⟨"A", .pub⟩, .pub "$R")]
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"lk", .fresh⟩, .fresh 5), (⟨"A", .pub⟩, .pub "$I")]
def i2 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"ekI", .fresh⟩, .fresh 10), (⟨"lkI", .fresh⟩, .fresh 5), (⟨"I", .pub⟩, .pub "$I"), (⟨"R", .pub⟩, .pub "$R")]
def i3 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [7])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"lk", .fresh⟩, .fresh 15), (⟨"A", .pub⟩, .pub "$R")]
def i4 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"k", .msg⟩, .fresh 15), (⟨"A", .pub⟩, .pub "$R")]
def i5 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [17])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"k", .msg⟩, .fresh 0), (⟨"A", .pub⟩, .pub "$R")]
def i6 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [2])⟩
def s6 : ExecTrace := runStep transition s5 i6
def i7 : transition.Input := ⟨.isend, (.app "exp" [.pub "g", .app "mult" [.app "inv" [.fresh 0], .app "mult" [.fresh 10, .fresh 15]]] : GTerm).eval sig⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"ekR", .fresh⟩, .fresh 26), (⟨"lkI", .fresh⟩, .fresh 5), (⟨"lkR", .fresh⟩, .fresh 0), (⟨"X", .msg⟩, .app "exp" [.pub "g", .app "mult" [.app "inv" [.fresh 0], .app "mult" [.fresh 10, .fresh 15]]]), (⟨"I", .pub⟩, .pub "$I"), (⟨"R", .pub⟩, .pub "$R")]
def i8 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [25, 2, 8])⟩
def s8 : ExecTrace := runStep transition s7 i8
def i9 : transition.Input := ⟨.isend, (.app "exp" [.pub "g", .fresh 26] : GTerm).eval sig⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"ekI", .fresh⟩, .fresh 10), (⟨"lkI", .fresh⟩, .fresh 5), (⟨"lkR", .fresh⟩, .fresh 15), (⟨"Y", .msg⟩, .app "exp" [.pub "g", .fresh 26]), (⟨"hkI", .msg⟩, .app "exp" [.pub "g", .fresh 10]), (⟨"I", .pub⟩, .pub "$I"), (⟨"R", .pub⟩, .pub "$R")]
def i10 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [12, 32, 18])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"tid", .fresh⟩, .fresh 10), (⟨"k", .msg⟩, .app "h" [.app "pair" [.app "exp" [.pub "g", .app "mult" [.fresh 26, .fresh 5]], .app "pair" [.app "exp" [.pub "g", .app "mult" [.fresh 10, .fresh 15]], .app "pair" [.pub "$I", .pub "$R"]]]])]
def i11 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [34])⟩
def s11 : ExecTrace := runStep transition s10 i11
def i12 : transition.Input := ⟨.isend, (.app "h" [.app "pair" [.app "exp" [.pub "g", .app "mult" [.fresh 26, .fresh 5]], .app "pair" [.app "exp" [.pub "g", .app "mult" [.fresh 10, .fresh 15]], .app "pair" [.pub "$I", .pub "$R"]]]] : GTerm).eval sig⟩
def s12 : ExecTrace := runStep transition s11 i12

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig KEA_plus_KCI_multiplePK.generate_ltk.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig KEA_plus_KCI_multiplePK.generate_ltk.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig KEA_plus_KCI_multiplePK.Init_1.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig KEA_plus_KCI_multiplePK.generate_ltk.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig KEA_plus_KCI_multiplePK.Ltk_reveal.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig KEA_plus_KCI_multiplePK.Ltk_reveal.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (Deriv.sound sig s6 (.app "exp" [.sent 14, .app "mult" [.app "inv" [.sent 23], .sent 21]]) _ (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig KEA_plus_KCI_multiplePK.Resp_1.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (Deriv.sound sig s8 (.sent 30) _ (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig KEA_plus_KCI_multiplePK.Init_2.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig KEA_plus_KCI_multiplePK.Sessk_reveal.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (Deriv.sound sig s11 (.sent 36) _ (by native_decide))

theorem reachable : s12.Reachable transition := r12

theorem linear : Linear TamarinDyLean.DFact s12 := linear_of_nodup s12 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s12).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s12 KEA_plus_KCI_multiplePK.keaplus_responder_key.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s12))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s12 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem refutation : ¬ KEA_plus_KCI_multiplePK.keaplus_responder_key := fun h => TamarinDyLean.ev_false (actionAt_iff s12) (by native_decide) (((semantics_iff KEA_plus_KCI_multiplePK.keaplus_responder_key.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s12 reachable linear restrictions_hold)
end KEA_plus_KCI_multiplePK.Replay
