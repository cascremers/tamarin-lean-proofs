-- The replay of Tamarin's trace for lemma `key_secrecy` of `examples/ake/bilinear/Scott_EphkRev.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.ake.bilinear.Scott_EphkRev.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.ake.bilinear.Scott_EphkRev.ReplayModel

set_option tamarin.corpusLemmas true

namespace Scott.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def i1 : transition.Input := ⟨.isend, (.app "DH_neutral" [] : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"msk", .fresh⟩, .fresh 2)]
def i2 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"msk", .fresh⟩, .fresh 2), (⟨"ID", .pub⟩, .pub "$A")]
def i3 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [4])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"ex", .fresh⟩, .fresh 7), (⟨"s", .fresh⟩, .fresh 2), (⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$B")]
def i4 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [6])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"ex", .fresh⟩, .fresh 7), (⟨"X", .msg⟩, .app "exp" [.app "em" [.app "hp" [.pub "$A"], .app "hp" [.pub "$B"]], .app "mult" [.fresh 7, .fresh 2]]), (⟨"Y", .msg⟩, .app "DH_neutral" []), (⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$B")]
def i5 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [9, 1])⟩
def s5 : ExecTrace := runStep transition s4 i5
def i6 : transition.Input := ⟨.isend, (.app "kdf" [.app "pair" [.app "DH_neutral" [], .app "pair" [.pub "$A", .app "pair" [.pub "$B", .app "pair" [.app "exp" [.app "em" [.app "hp" [.pub "$A"], .app "hp" [.pub "$B"]], .app "mult" [.fresh 7, .fresh 2]], .app "DH_neutral" []]]]]] : GTerm).eval sig⟩
def s6 : ExecTrace := runStep transition s5 i6

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.app "DH_neutral" []) _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig Scott.KGC_Setup.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig Scott.KGC_request.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig Scott.Init_1.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig Scott.Init_2.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (Deriv.sound sig s5 (.app "kdf" [.app "pair" [.app "DH_neutral" [], .app "pair" [.pub "$A", .app "pair" [.pub "$B", .app "pair" [.sent 11, .app "DH_neutral" []]]]]]) _ (by native_decide))

theorem reachable : s6.Reachable transition := r6

theorem linear : Linear TamarinDyLean.DFact s6 := linear_of_nodup s6 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s6).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s6 Scott.key_secrecy.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s6))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s6 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem refutation : ¬ Scott.key_secrecy := fun h => TamarinDyLean.ev_false (actionAt_iff s6) (by native_decide) (((semantics_iff Scott.key_secrecy.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s6 reachable linear restrictions_hold)
end Scott.Replay
