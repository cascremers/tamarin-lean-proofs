-- The replay of Tamarin's trace for lemma `key_secrecy_eCK_like` of `examples/sp14/Chen_Kudla+attack+executable+secure.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.sp14.Chen_Kudla.Variants.attack_executable_secure.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.sp14.Chen_Kudla.Variants.attack_executable_secure.ReplayModel

set_option tamarin.corpusLemmas true
set_option tamarin.flags "attack,executable,secure"
set_option tamarin.namespaceSuffix "_attack_executable_secure"

namespace Chen_Kudla_attack_executable_secure.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"ex", .fresh⟩, .fresh 0), (⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$B")]
def i1 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def i2 : transition.Input := ⟨.isend, (.app "pmult" [.fresh 0, .pub "P"] : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"msk", .fresh⟩, .fresh 7)]
def i3 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"msk", .fresh⟩, .fresh 7), (⟨"ID", .pub⟩, .pub "$A")]
def i4 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [9])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"msk", .fresh⟩, .fresh 7), (⟨"ID", .pub⟩, .pub "$B")]
def i5 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [9])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"ey", .fresh⟩, .fresh 16), (⟨"msk", .fresh⟩, .fresh 7), (⟨"X", .msg⟩, .app "pmult" [.fresh 0, .pub "P"]), (⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$B")]
def i6 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [15, 10, 6])⟩
def s6 : ExecTrace := runStep transition s5 i6
def i7 : transition.Input := ⟨.isend, (.app "pmult" [.fresh 16, .pub "P"] : GTerm).eval sig⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"ex", .fresh⟩, .fresh 0), (⟨"s1", .fresh⟩, .fresh 7), (⟨"s2", .fresh⟩, .fresh 7), (⟨"Y", .msg⟩, .app "pmult" [.fresh 16, .pub "P"]), (⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$B")]
def i8 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [2, 10, 13, 22])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"ex", .fresh⟩, .fresh 0)]
def i9 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [3])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"ex", .fresh⟩, .fresh 16)]
def i10 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [19])⟩
def s10 : ExecTrace := runStep transition s9 i10
def i11 : transition.Input := ⟨.isend, (.app "kdf" [.app "pair" [.app "exp" [.app "em" [.app "hp" [.pub "$B"], .pub "P"], .app "mult" [.fresh 0, .fresh 7]], .app "pair" [.app "exp" [.app "em" [.app "hp" [.pub "$A"], .pub "P"], .app "mult" [.fresh 16, .fresh 7]], .app "pair" [.app "pmult" [.app "mult" [.fresh 0, .fresh 16], .pub "P"], .app "pair" [.pub "$A", .app "pair" [.pub "$B", .app "pair" [.app "pmult" [.fresh 0, .pub "P"], .app "pmult" [.fresh 16, .pub "P"]]]]]]]] : GTerm).eval sig⟩
def s11 : ExecTrace := runStep transition s10 i11

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig Chen_Kudla_attack_executable_secure.Init_1.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.sent 4) _ (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig Chen_Kudla_attack_executable_secure.KGC_Setup.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig Chen_Kudla_attack_executable_secure.KGC_request.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig Chen_Kudla_attack_executable_secure.KGC_request.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig Chen_Kudla_attack_executable_secure.Resp_1.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (Deriv.sound sig s6 (.sent 20) _ (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig Chen_Kudla_attack_executable_secure.Init_2.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig Chen_Kudla_attack_executable_secure.Reveal_ephemeral_key.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig Chen_Kudla_attack_executable_secure.Reveal_ephemeral_key.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (Deriv.sound sig s10 (.app "kdf" [.app "pair" [.app "exp" [.app "em" [.sent 11, .app "hp" [.pub "$B"]], .sent 26], .app "pair" [.app "exp" [.app "em" [.sent 11, .app "hp" [.pub "$A"]], .sent 28], .app "pair" [.app "pmult" [.sent 28, .sent 4], .app "pair" [.pub "$A", .app "pair" [.pub "$B", .app "pair" [.sent 4, .sent 20]]]]]]]) _ (by native_decide))

theorem reachable : s11.Reachable transition := r11

theorem linear : Linear TamarinDyLean.DFact s11 := linear_of_nodup s11 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s11).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s11 Chen_Kudla_attack_executable_secure.key_secrecy_eCK_like.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s11))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s11 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem refutation : ¬ Chen_Kudla_attack_executable_secure.key_secrecy_eCK_like := fun h => TamarinDyLean.ev_false (actionAt_iff s11) (by native_decide) (((semantics_iff Chen_Kudla_attack_executable_secure.key_secrecy_eCK_like.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s11 reachable linear restrictions_hold)
end Chen_Kudla_attack_executable_secure.Replay
