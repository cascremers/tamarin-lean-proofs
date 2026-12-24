-- The replay of Tamarin's trace for lemma `eCK_PFS_key_secrecy` of `examples/csf12/NAXOS_eCK_PFS.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.csf12.NAXOS_eCK_PFS.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.csf12.NAXOS_eCK_PFS.ReplayModel

set_option tamarin.corpusLemmas true

namespace NAXOS_eCK_PFS.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def i1 : transition.Input := ⟨.isend, (.pub "g" : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"lkA", .fresh⟩, .fresh 2), (⟨"A", .pub⟩, .pub "$I")]
def i2 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"eskI", .fresh⟩, .fresh 7), (⟨"lkI", .fresh⟩, .fresh 2), (⟨"I", .pub⟩, .pub "$I"), (⟨"R", .pub⟩, .pub "$R")]
def i3 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [4])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"lkA", .fresh⟩, .fresh 12), (⟨"A", .pub⟩, .pub "$R")]
def i4 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"eskI", .fresh⟩, .fresh 7), (⟨"lkI", .fresh⟩, .fresh 2), (⟨"Y", .msg⟩, .pub "g"), (⟨"hkI", .msg⟩, .app "exp" [.pub "g", .app "h1" [.app "pair" [.fresh 7, .fresh 2]]]), (⟨"pkR", .msg⟩, .app "exp" [.pub "g", .fresh 12]), (⟨"I", .pub⟩, .pub "$I"), (⟨"R", .pub⟩, .pub "$R")]
def i5 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [9, 15, 1])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"lkA", .msg⟩, .fresh 12), (⟨"A", .pub⟩, .pub "$R")]
def i6 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [14])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"lkA", .msg⟩, .fresh 2), (⟨"A", .pub⟩, .pub "$I")]
def i7 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [4])⟩
def s7 : ExecTrace := runStep transition s6 i7
def i8 : transition.Input := ⟨.isend, (.app "h2" [.app "pair" [.app "exp" [.pub "g", .fresh 2], .app "pair" [.app "exp" [.pub "g", .app "mult" [.app "h1" [.app "pair" [.fresh 7, .fresh 2]], .fresh 12]], .app "pair" [.app "exp" [.pub "g", .app "h1" [.app "pair" [.fresh 7, .fresh 2]]], .app "pair" [.pub "$I", .pub "$R"]]]]] : GTerm).eval sig⟩
def s8 : ExecTrace := runStep transition s7 i8

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.pub "g") _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig NAXOS_eCK_PFS.generate_ltk.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig NAXOS_eCK_PFS.Init_1.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig NAXOS_eCK_PFS.generate_ltk.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig NAXOS_eCK_PFS.Init_2.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig NAXOS_eCK_PFS.Ltk_reveal.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig NAXOS_eCK_PFS.Ltk_reveal.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (Deriv.sound sig s7 (.app "h2" [.app "pair" [.app "exp" [.pub "g", .sent 22], .app "pair" [.app "exp" [.sent 11, .sent 20], .app "pair" [.sent 11, .app "pair" [.pub "$I", .pub "$R"]]]]]) _ (by native_decide))

theorem reachable : s8.Reachable transition := r8

theorem linear : Linear TamarinDyLean.DFact s8 := linear_of_nodup s8 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s8).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s8 NAXOS_eCK_PFS.eCK_PFS_key_secrecy.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s8))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s8 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem refutation : ¬ NAXOS_eCK_PFS.eCK_PFS_key_secrecy := fun h => TamarinDyLean.ev_false (actionAt_iff s8) (by native_decide) (((semantics_iff NAXOS_eCK_PFS.eCK_PFS_key_secrecy.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s8 reachable linear restrictions_hold)
end NAXOS_eCK_PFS.Replay
