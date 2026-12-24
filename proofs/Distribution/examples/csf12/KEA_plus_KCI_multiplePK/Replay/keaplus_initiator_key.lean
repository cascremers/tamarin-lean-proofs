-- The replay of Tamarin's trace for lemma `keaplus_initiator_key` of `examples/csf12/KEA_plus_KCI_multiplePK.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.csf12.KEA_plus_KCI_multiplePK.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.csf12.KEA_plus_KCI_multiplePK.ReplayModel

set_option tamarin.corpusLemmas true

namespace KEA_plus_KCI_multiplePK.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"lk", .fresh⟩, .fresh 0), (⟨"A", .pub⟩, .pub "$I")]
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"ekI", .fresh⟩, .fresh 5), (⟨"lkI", .fresh⟩, .fresh 0), (⟨"I", .pub⟩, .pub "$I"), (⟨"R", .pub⟩, .pub "$R")]
def i2 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [2])⟩
def s2 : ExecTrace := runStep transition s1 i2
def i3 : transition.Input := ⟨.isend, (.app "exp" [.pub "g", .fresh 5] : GTerm).eval sig⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"lk", .fresh⟩, .fresh 12), (⟨"A", .pub⟩, .pub "$R")]
def i4 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"lk", .fresh⟩, .fresh 17), (⟨"A", .pub⟩, .pub "$I")]
def i5 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"ekR", .fresh⟩, .fresh 22), (⟨"lkI", .fresh⟩, .fresh 17), (⟨"lkR", .fresh⟩, .fresh 12), (⟨"X", .msg⟩, .app "exp" [.pub "g", .fresh 5]), (⟨"I", .pub⟩, .pub "$I"), (⟨"R", .pub⟩, .pub "$R")]
def i6 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [11, 14, 20])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"tid", .fresh⟩, .fresh 22), (⟨"k", .msg⟩, .app "h" [.app "pair" [.app "exp" [.pub "g", .app "mult" [.fresh 22, .fresh 17]], .app "pair" [.app "exp" [.pub "g", .app "mult" [.fresh 5, .fresh 12]], .app "pair" [.pub "$I", .pub "$R"]]]])]
def i7 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [25])⟩
def s7 : ExecTrace := runStep transition s6 i7
def i8 : transition.Input := ⟨.isend, (.app "h" [.app "pair" [.app "exp" [.pub "g", .app "mult" [.fresh 22, .fresh 17]], .app "pair" [.app "exp" [.pub "g", .app "mult" [.fresh 5, .fresh 12]], .app "pair" [.pub "$I", .pub "$R"]]]] : GTerm).eval sig⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"k", .msg⟩, .fresh 17), (⟨"A", .pub⟩, .pub "$I")]
def i9 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [19])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"k", .msg⟩, .fresh 0), (⟨"A", .pub⟩, .pub "$I")]
def i10 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [2])⟩
def s10 : ExecTrace := runStep transition s9 i10
def i11 : transition.Input := ⟨.isend, (.app "exp" [.pub "g", .app "mult" [.app "inv" [.fresh 0], .app "mult" [.fresh 22, .fresh 17]]] : GTerm).eval sig⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"ekI", .fresh⟩, .fresh 5), (⟨"lkI", .fresh⟩, .fresh 0), (⟨"lkR", .fresh⟩, .fresh 12), (⟨"Y", .msg⟩, .app "exp" [.pub "g", .app "mult" [.app "inv" [.fresh 0], .app "mult" [.fresh 22, .fresh 17]]]), (⟨"hkI", .msg⟩, .app "exp" [.pub "g", .fresh 5]), (⟨"I", .pub⟩, .pub "$I"), (⟨"R", .pub⟩, .pub "$R")]
def i12 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [7, 36, 15])⟩
def s12 : ExecTrace := runStep transition s11 i12

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig KEA_plus_KCI_multiplePK.generate_ltk.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig KEA_plus_KCI_multiplePK.Init_1.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (Deriv.sound sig s2 (.sent 9) _ (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig KEA_plus_KCI_multiplePK.generate_ltk.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig KEA_plus_KCI_multiplePK.generate_ltk.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig KEA_plus_KCI_multiplePK.Resp_1.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig KEA_plus_KCI_multiplePK.Sessk_reveal.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (Deriv.sound sig s7 (.sent 28) _ (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig KEA_plus_KCI_multiplePK.Ltk_reveal.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig KEA_plus_KCI_multiplePK.Ltk_reveal.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (Deriv.sound sig s10 (.app "exp" [.sent 26, .app "mult" [.app "inv" [.sent 34], .sent 32]]) _ (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig KEA_plus_KCI_multiplePK.Init_2.deep bs12 (by native_decide) (by native_decide))

theorem reachable : s12.Reachable transition := r12

theorem linear : Linear TamarinDyLean.DFact s12 := linear_of_nodup s12 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s12).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s12 KEA_plus_KCI_multiplePK.keaplus_initiator_key.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s12))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s12 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem refutation : ¬ KEA_plus_KCI_multiplePK.keaplus_initiator_key := fun h => TamarinDyLean.ev_false (actionAt_iff s12) (by native_decide) (((semantics_iff KEA_plus_KCI_multiplePK.keaplus_initiator_key.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s12 reachable linear restrictions_hold)
end KEA_plus_KCI_multiplePK.Replay
