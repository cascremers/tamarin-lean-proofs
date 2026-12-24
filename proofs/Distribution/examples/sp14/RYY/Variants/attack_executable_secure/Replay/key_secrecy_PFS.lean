-- The replay of Tamarin's trace for lemma `key_secrecy_PFS` of `examples/sp14/RYY+attack+executable+secure.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.sp14.RYY.Variants.attack_executable_secure.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.sp14.RYY.Variants.attack_executable_secure.ReplayModel

set_option tamarin.corpusLemmas true
set_option tamarin.flags "attack,executable,secure"
set_option tamarin.namespaceSuffix "_attack_executable_secure"

namespace RYY_attack_executable_secure.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def i1 : transition.Input := ⟨.isend, (.pub "g" : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"ex", .fresh⟩, .fresh 2), (⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$B")]
def i2 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"msk", .msg⟩, .fresh 6)]
def i3 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"s", .msg⟩, .fresh 6), (⟨"ID", .pub⟩, .pub "$A")]
def i4 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [8])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"ex", .fresh⟩, .fresh 2), (⟨"Y", .msg⟩, .pub "g"), (⟨"skA", .msg⟩, .app "pmult" [.fresh 6, .app "hp" [.pub "$A"]]), (⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$B")]
def i5 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [4, 10, 1])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"s", .msg⟩, .fresh 6), (⟨"ID", .pub⟩, .pub "$A")]
def i6 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [8])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"skID", .msg⟩, .app "pmult" [.fresh 6, .app "hp" [.pub "$A"]]), (⟨"ID", .pub⟩, .pub "$A")]
def i7 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [14])⟩
def s7 : ExecTrace := runStep transition s6 i7
def i8 : transition.Input := ⟨.isend, (.app "kdf" [.app "pair" [.app "exp" [.pub "g", .fresh 2], .app "pair" [.app "exp" [.app "em" [.app "hp" [.pub "$A"], .app "hp" [.pub "$B"]], .fresh 6], .app "pair" [.pub "$A", .app "pair" [.pub "$B", .app "pair" [.app "exp" [.pub "g", .fresh 2], .pub "g"]]]]]] : GTerm).eval sig⟩
def s8 : ExecTrace := runStep transition s7 i8

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.pub "g") _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig RYY_attack_executable_secure.Init_1.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig RYY_attack_executable_secure.KGC_Setup.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig RYY_attack_executable_secure.KGC_request.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig RYY_attack_executable_secure.Init_2.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig RYY_attack_executable_secure.KGC_request.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig RYY_attack_executable_secure.Reveal_ltk.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (Deriv.sound sig s7 (.app "kdf" [.app "pair" [.sent 5, .app "pair" [.app "em" [.sent 16, .app "hp" [.pub "$B"]], .app "pair" [.pub "$A", .app "pair" [.pub "$B", .app "pair" [.sent 5, .pub "g"]]]]]]) _ (by native_decide))

theorem reachable : s8.Reachable transition := r8

theorem linear : Linear TamarinDyLean.DFact s8 := linear_of_nodup s8 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s8).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s8 RYY_attack_executable_secure.key_secrecy_PFS.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s8))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s8 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem refutation : ¬ RYY_attack_executable_secure.key_secrecy_PFS := fun h => TamarinDyLean.ev_false (actionAt_iff s8) (by native_decide) (((semantics_iff RYY_attack_executable_secure.key_secrecy_PFS.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s8 reachable linear restrictions_hold)
end RYY_attack_executable_secure.Replay
