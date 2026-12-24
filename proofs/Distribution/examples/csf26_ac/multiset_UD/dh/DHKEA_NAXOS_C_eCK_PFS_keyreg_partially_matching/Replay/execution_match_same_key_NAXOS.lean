-- The replay of Tamarin's trace for lemma `execution_match_same_key_NAXOS` of `examples/csf26-ac/multiset-UD/dh/DHKEA_NAXOS_C_eCK_PFS_keyreg_partially_matching.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.csf26_ac.multiset_UD.dh.DHKEA_NAXOS_C_eCK_PFS_keyreg_partially_matching.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.csf26_ac.multiset_UD.dh.DHKEA_NAXOS_C_eCK_PFS_keyreg_partially_matching.ReplayModel

set_option tamarin.corpusLemmas true

namespace DHKEA_NAXOS_C_eCK_PFS_keyreg_partially_matching.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"ea", .fresh⟩, .fresh 0), (⟨"A", .pub⟩, .pub "$A")]
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"ea", .fresh⟩, .fresh 0), (⟨"ex", .fresh⟩, .fresh 5), (⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$B")]
def i2 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [2])⟩
def s2 : ExecTrace := runStep transition s1 i2
def i3 : transition.Input := ⟨.isend, (.app "exp" [.pub "g", .app "h1" [.app "pair" [.fresh 5, .fresh 0]]] : GTerm).eval sig⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"ea", .fresh⟩, .fresh 12), (⟨"A", .pub⟩, .pub "$B")]
def i4 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"eb", .fresh⟩, .fresh 12), (⟨"ey", .fresh⟩, .fresh 17), (⟨"KA", .msg⟩, .app "exp" [.pub "g", .fresh 0]), (⟨"X", .msg⟩, .app "exp" [.pub "g", .app "h1" [.app "pair" [.fresh 5, .fresh 0]]]), (⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$B")]
def i5 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [14, 3, 11])⟩
def s5 : ExecTrace := runStep transition s4 i5
def i6 : transition.Input := ⟨.isend, (.app "pair" [.pub "$B", .app "pair" [.app "exp" [.pub "g", .app "h1" [.app "pair" [.fresh 17, .fresh 12]]], .app "h2" [.app "pair" [.app "first" [.app "h" [.app "pair" [.app "exp" [.pub "g", .app "mult" [.app "h1" [.app "pair" [.fresh 17, .fresh 12]], .fresh 0]], .app "pair" [.app "exp" [.pub "g", .app "mult" [.app "h1" [.app "pair" [.fresh 5, .fresh 0]], .fresh 12]], .app "pair" [.app "exp" [.pub "g", .app "mult" [.app "h1" [.app "pair" [.fresh 5, .fresh 0]], .app "h1" [.app "pair" [.fresh 17, .fresh 12]]]], .app "pair" [.pub "$A", .app "pair" [.pub "$B", .app "pair" [.app "exp" [.pub "g", .app "h1" [.app "pair" [.fresh 5, .fresh 0]]], .app "pair" [.app "exp" [.pub "g", .app "h1" [.app "pair" [.fresh 17, .fresh 12]]], .pub "NAXOS_C"]]]]]]]]], .app "pair" [.pub "R", .app "pair" [.pub "$B", .app "pair" [.pub "$A", .app "pair" [.app "exp" [.pub "g", .app "h1" [.app "pair" [.fresh 17, .fresh 12]]], .app "pair" [.app "exp" [.pub "g", .app "h1" [.app "pair" [.fresh 5, .fresh 0]]], .pub "NAXOS_C"]]]]]]]]] : GTerm).eval sig⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"ea", .fresh⟩, .fresh 0), (⟨"ex", .fresh⟩, .fresh 5), (⟨"KB", .msg⟩, .app "exp" [.pub "g", .fresh 12]), (⟨"X", .msg⟩, .app "exp" [.pub "g", .app "h1" [.app "pair" [.fresh 5, .fresh 0]]]), (⟨"Y", .msg⟩, .app "exp" [.pub "g", .app "h1" [.app "pair" [.fresh 17, .fresh 12]]]), (⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$B")]
def i7 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [7, 15, 23])⟩
def s7 : ExecTrace := runStep transition s6 i7
def i8 : transition.Input := ⟨.isend, (.app "pair" [.pub "$A", .app "h2" [.app "pair" [.app "first" [.app "h" [.app "pair" [.app "exp" [.pub "g", .app "mult" [.app "h1" [.app "pair" [.fresh 17, .fresh 12]], .fresh 0]], .app "pair" [.app "exp" [.pub "g", .app "mult" [.app "h1" [.app "pair" [.fresh 5, .fresh 0]], .fresh 12]], .app "pair" [.app "exp" [.pub "g", .app "mult" [.app "h1" [.app "pair" [.fresh 5, .fresh 0]], .app "h1" [.app "pair" [.fresh 17, .fresh 12]]]], .app "pair" [.pub "$A", .app "pair" [.pub "$B", .app "pair" [.app "exp" [.pub "g", .app "h1" [.app "pair" [.fresh 5, .fresh 0]]], .app "pair" [.app "exp" [.pub "g", .app "h1" [.app "pair" [.fresh 17, .fresh 12]]], .pub "NAXOS_C"]]]]]]]]], .app "pair" [.pub "I", .app "pair" [.pub "$A", .app "pair" [.pub "$B", .app "pair" [.app "exp" [.pub "g", .app "h1" [.app "pair" [.fresh 5, .fresh 0]]], .app "pair" [.app "exp" [.pub "g", .app "h1" [.app "pair" [.fresh 17, .fresh 12]]], .pub "NAXOS_C"]]]]]]]] : GTerm).eval sig⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"ey", .fresh⟩, .fresh 17), (⟨"X", .msg⟩, .app "exp" [.pub "g", .app "h1" [.app "pair" [.fresh 5, .fresh 0]]]), (⟨"Y", .msg⟩, .app "exp" [.pub "g", .app "h1" [.app "pair" [.fresh 17, .fresh 12]]]), (⟨"confA", .msg⟩, .app "h2" [.app "pair" [.app "first" [.app "h" [.app "pair" [.app "exp" [.pub "g", .app "mult" [.app "h1" [.app "pair" [.fresh 17, .fresh 12]], .fresh 0]], .app "pair" [.app "exp" [.pub "g", .app "mult" [.app "h1" [.app "pair" [.fresh 5, .fresh 0]], .fresh 12]], .app "pair" [.app "exp" [.pub "g", .app "mult" [.app "h1" [.app "pair" [.fresh 5, .fresh 0]], .app "h1" [.app "pair" [.fresh 17, .fresh 12]]]], .app "pair" [.pub "$A", .app "pair" [.pub "$B", .app "pair" [.app "exp" [.pub "g", .app "h1" [.app "pair" [.fresh 5, .fresh 0]]], .app "pair" [.app "exp" [.pub "g", .app "h1" [.app "pair" [.fresh 17, .fresh 12]]], .pub "NAXOS_C"]]]]]]]]], .app "pair" [.pub "I", .app "pair" [.pub "$A", .app "pair" [.pub "$B", .app "pair" [.app "exp" [.pub "g", .app "h1" [.app "pair" [.fresh 5, .fresh 0]]], .app "pair" [.app "exp" [.pub "g", .app "h1" [.app "pair" [.fresh 17, .fresh 12]]], .pub "NAXOS_C"]]]]]]]), (⟨"key", .msg⟩, .app "second" [.app "h" [.app "pair" [.app "exp" [.pub "g", .app "mult" [.app "h1" [.app "pair" [.fresh 17, .fresh 12]], .fresh 0]], .app "pair" [.app "exp" [.pub "g", .app "mult" [.app "h1" [.app "pair" [.fresh 5, .fresh 0]], .fresh 12]], .app "pair" [.app "exp" [.pub "g", .app "mult" [.app "h1" [.app "pair" [.fresh 5, .fresh 0]], .app "h1" [.app "pair" [.fresh 17, .fresh 12]]]], .app "pair" [.pub "$A", .app "pair" [.pub "$B", .app "pair" [.app "exp" [.pub "g", .app "h1" [.app "pair" [.fresh 5, .fresh 0]]], .app "pair" [.app "exp" [.pub "g", .app "h1" [.app "pair" [.fresh 17, .fresh 12]]], .pub "NAXOS_C"]]]]]]]]]), (⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$B")]
def i9 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [19, 28])⟩
def s9 : ExecTrace := runStep transition s8 i9

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig DHKEA_NAXOS_C_eCK_PFS_keyreg_partially_matching.generate_ltk.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig DHKEA_NAXOS_C_eCK_PFS_keyreg_partially_matching.Init_NAXOS_1.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (Deriv.sound sig s2 (.sent 9) _ (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig DHKEA_NAXOS_C_eCK_PFS_keyreg_partially_matching.generate_ltk.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig DHKEA_NAXOS_C_eCK_PFS_keyreg_partially_matching.Resp_NAXOS_1.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (Deriv.sound sig s5 (.app "pair" [.pub "$B", .app "pair" [.app "fst" [.app "snd" [.sent 21]], .app "snd" [.app "snd" [.sent 21]]]]) _ (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig DHKEA_NAXOS_C_eCK_PFS_keyreg_partially_matching.Init_NAXOS_2.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (Deriv.sound sig s7 (.app "pair" [.pub "$A", .app "snd" [.sent 26]]) _ (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig DHKEA_NAXOS_C_eCK_PFS_keyreg_partially_matching.Resp_NAXOS_2.deep bs9 (by native_decide) (by native_decide))

theorem reachable : s9.Reachable transition := r9

theorem linear : Linear TamarinDyLean.DFact s9 := linear_of_nodup s9 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s9).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s9 DHKEA_NAXOS_C_eCK_PFS_keyreg_partially_matching.execution_match_same_key_NAXOS.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s9))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s9 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : DHKEA_NAXOS_C_eCK_PFS_keyreg_partially_matching.execution_match_same_key_NAXOS := (semantics_iff DHKEA_NAXOS_C_eCK_PFS_keyreg_partially_matching.execution_match_same_key_NAXOS.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s9, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s9) (by native_decide)⟩
end DHKEA_NAXOS_C_eCK_PFS_keyreg_partially_matching.Replay
