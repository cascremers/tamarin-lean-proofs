-- The replay of Tamarin's trace for lemma `Session_Key_Secrecy` of `examples/csf26-ac/multiset-UD/bilinear/TAK1_eCK_like.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.csf26_ac.multiset_UD.bilinear.TAK1_eCK_like.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.csf26_ac.multiset_UD.bilinear.TAK1_eCK_like.ReplayModel

set_option tamarin.corpusLemmas true

namespace TAK1_eCK_like.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"ex", .fresh⟩, .fresh 0), (⟨"A", .pub⟩, .pub "$A.1"), (⟨"B", .pub⟩, .pub "$B.1"), (⟨"C", .pub⟩, .pub "$C.1")]
def i1 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"ex", .fresh⟩, .fresh 5), (⟨"A", .pub⟩, .pub "$A.2"), (⟨"B", .pub⟩, .pub "$B.2"), (⟨"C", .pub⟩, .pub "$C.2")]
def i2 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def i3 : transition.Input := ⟨.isend, (.app "pmult" [.fresh 5, .pub "P"] : GTerm).eval sig⟩
def s3 : ExecTrace := runStep transition s2 i3
def i4 : transition.Input := ⟨.isend, (.app "pmult" [.fresh 0, .pub "P"] : GTerm).eval sig⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"ex", .fresh⟩, .fresh 14), (⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$B"), (⟨"C", .pub⟩, .pub "$C")]
def i5 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"ex", .fresh⟩, .fresh 14), (⟨"XB", .msg⟩, .app "pmult" [.fresh 5, .pub "P"]), (⟨"XC", .msg⟩, .app "pmult" [.fresh 0, .pub "P"]), (⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$B"), (⟨"C", .pub⟩, .pub "$C")]
def i6 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [16, 11, 13])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"ea", .fresh⟩, .fresh 21), (⟨"A", .pub⟩, .pub "$A")]
def i7 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"ea", .fresh⟩, .fresh 21), (⟨"A", .pub⟩, .pub "$A")]
def i8 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [23])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"ea", .fresh⟩, .fresh 28), (⟨"A", .pub⟩, .pub "$B")]
def i9 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"ea", .fresh⟩, .fresh 33), (⟨"A", .pub⟩, .pub "$C")]
def i10 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"ea", .fresh⟩, .fresh 21), (⟨"eb", .fresh⟩, .fresh 28), (⟨"ec", .fresh⟩, .fresh 33), (⟨"ex", .fresh⟩, .fresh 14), (⟨"XB", .msg⟩, .app "pmult" [.fresh 5, .pub "P"]), (⟨"XC", .msg⟩, .app "pmult" [.fresh 0, .pub "P"]), (⟨"emXBXC", .msg⟩, .app "exp" [.app "em" [.pub "P", .pub "P"], .app "mult" [.fresh 5, .fresh 0]]), (⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$B"), (⟨"C", .pub⟩, .pub "$C")]
def i11 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [20, 23, 31, 36])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"ek", .fresh⟩, .fresh 5)]
def i12 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [8])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"ek", .fresh⟩, .fresh 0)]
def i13 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [3])⟩
def s13 : ExecTrace := runStep transition s12 i13
def i14 : transition.Input := ⟨.isend, (.app "kdf" [.app "pair" [.app "exp" [.app "em" [.pub "P", .pub "P"], .app "mult" [.fresh 14, .app "mult" [.fresh 5, .fresh 0]]], .app "pair" [.app "exp" [.app "em" [.pub "P", .pub "P"], .app "mult" [.fresh 21, .app "mult" [.fresh 28, .fresh 33]]], .app "pair" [.app "add" [.pub "$A", .app "add" [.pub "$B", .pub "$C"]], .app "add" [.app "tag" [.app "pmult" [.fresh 14, .pub "P"]], .app "add" [.app "tag" [.app "pmult" [.fresh 5, .pub "P"]], .app "tag" [.app "pmult" [.fresh 0, .pub "P"]]]]]]]] : GTerm).eval sig⟩
def s14 : ExecTrace := runStep transition s13 i14

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig TAK1_eCK_like.Proto1.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig TAK1_eCK_like.Proto1.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (Deriv.sound sig s2 (.sent 9) _ (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (Deriv.sound sig s3 (.sent 4) _ (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig TAK1_eCK_like.Proto1.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig TAK1_eCK_like.Proto2.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig TAK1_eCK_like.Register_pk.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig TAK1_eCK_like.Reveal_ltk.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig TAK1_eCK_like.Register_pk.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig TAK1_eCK_like.Register_pk.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig TAK1_eCK_like.Proto3.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig TAK1_eCK_like.Reveal_ephk.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig TAK1_eCK_like.Reveal_ephk.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (Deriv.sound sig s13 (.app "kdf" [.app "pair" [.app "exp" [.app "em" [.sent 18, .pub "P"], .app "mult" [.sent 41, .sent 43]], .app "pair" [.app "exp" [.app "em" [.sent 32, .sent 37], .sent 27], .app "pair" [.app "add" [.pub "$A", .app "add" [.pub "$B", .pub "$C"]], .app "add" [.app "tag" [.sent 18], .app "add" [.app "tag" [.sent 9], .app "tag" [.sent 4]]]]]]]) _ (by native_decide))

theorem reachable : s14.Reachable transition := r14

theorem linear : Linear TamarinDyLean.DFact s14 := linear_of_nodup s14 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s14).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s14 TAK1_eCK_like.Session_Key_Secrecy.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s14))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s14 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem refutation : ¬ TAK1_eCK_like.Session_Key_Secrecy := fun h => TamarinDyLean.ev_false (actionAt_iff s14) (by native_decide) (((semantics_iff TAK1_eCK_like.Session_Key_Secrecy.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s14 reachable linear restrictions_hold)
end TAK1_eCK_like.Replay
