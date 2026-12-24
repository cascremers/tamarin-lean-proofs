-- The replay of Tamarin's trace for lemma `key_reachable_2` of `examples/sp14/STR_signed+executable+secure.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.sp14.STR_signed.Variants.executable_secure.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.sp14.STR_signed.Variants.executable_secure.ReplayModel

set_option tamarin.corpusLemmas true
set_option tamarin.flags "executable,secure"
set_option tamarin.namespaceSuffix "_executable_secure"

namespace STR_signed_executable_secure.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0), (⟨"one", .msg⟩, .app "one" []), (⟨"I", .pub⟩, .pub "$I"), (⟨"R", .pub⟩, .pub "$R1")]
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0), (⟨"num", .msg⟩, .app "one" []), (⟨"one", .msg⟩, .app "one" []), (⟨"resps", .msg⟩, .app "union" [.app "pair" [.app "one" [], .pub "$R1"], .pub "nil"]), (⟨"I", .pub⟩, .pub "$I")]
def i2 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [2])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0), (⟨"j", .msg⟩, .app "one" []), (⟨"notStarted", .msg⟩, .pub "nil"), (⟨"one", .msg⟩, .app "one" []), (⟨"started", .msg⟩, .pub "nil"), (⟨"I", .pub⟩, .pub "$I"), (⟨"R", .pub⟩, .pub "$R1")]
def i3 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [6])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0), (⟨"r", .fresh⟩, .fresh 10), (⟨"above", .msg⟩, .pub "nil"), (⟨"below", .msg⟩, .pub "nil"), (⟨"j", .msg⟩, .app "one" []), (⟨"I", .pub⟩, .pub "$I"), (⟨"R1", .pub⟩, .pub "$R1")]
def i4 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [9])⟩
def s4 : ExecTrace := runStep transition s3 i4
def i5 : transition.Input := ⟨.isend, (.app "pair" [.app "sign" [.app "sk" [.pub "$R1"], .app "pair" [.app "blindedRandomOf" [.app "pair" [.app "one" [], .fresh 0]], .app "exp" [.pub "g", .fresh 10]]], .app "pair" [.app "blindedRandomOf" [.app "pair" [.app "one" [], .fresh 0]], .app "exp" [.pub "g", .fresh 10]]] : GTerm).eval sig⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0), (⟨"r", .fresh⟩, .fresh 16), (⟨"br", .msg⟩, .app "exp" [.pub "g", .fresh 10]), (⟨"one", .msg⟩, .app "one" []), (⟨"resps", .msg⟩, .pub "nil"), (⟨"I", .pub⟩, .pub "$I"), (⟨"R1", .pub⟩, .pub "$R1")]
def i6 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [5, 15])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0), (⟨"handled", .msg⟩, .app "union" [.app "pair" [.app "one" [], .pub "$R1"], .pub "nil"]), (⟨"j_", .msg⟩, .app "union" [.app "one" [], .app "one" []]), (⟨"key", .msg⟩, .app "exp" [.pub "g", .app "mult" [.fresh 16, .fresh 10]]), (⟨"I", .pub⟩, .pub "$I")]
def i7 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [18])⟩
def s7 : ExecTrace := runStep transition s6 i7
def i8 : transition.Input := ⟨.isend, (.app "pair" [.app "sign" [.app "sk" [.pub "$I"], .app "pair" [.app "blindedKeyFor" [.app "pair" [.app "one" [], .fresh 0]], .app "exp" [.pub "g", .fresh 16]]], .app "pair" [.app "blindedKeyFor" [.app "pair" [.app "one" [], .fresh 0]], .app "exp" [.pub "g", .fresh 16]]] : GTerm).eval sig⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0), (⟨"r", .fresh⟩, .fresh 10), (⟨"above", .msg⟩, .pub "nil"), (⟨"below", .msg⟩, .app "union" [.app "pair" [.app "one" [], .pub "$R1"], .pub "nil"]), (⟨"bk", .msg⟩, .app "exp" [.pub "g", .fresh 16]), (⟨"j", .msg⟩, .app "one" []), (⟨"one", .msg⟩, .app "one" []), (⟨"I", .pub⟩, .pub "$I"), (⟨"R1", .pub⟩, .pub "$R1")]
def i9 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [12, 22])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0), (⟨"below", .msg⟩, .app "union" [.app "pair" [.app "one" [], .pub "$R1"], .pub "nil"]), (⟨"j", .msg⟩, .app "one" []), (⟨"k_", .msg⟩, .app "union" [.app "one" [], .app "one" []]), (⟨"key", .msg⟩, .app "exp" [.pub "g", .app "mult" [.fresh 16, .fresh 10]]), (⟨"I", .pub⟩, .pub "$I"), (⟨"R1", .pub⟩, .pub "$R1")]
def i10 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [24])⟩
def s10 : ExecTrace := runStep transition s9 i10

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig STR_signed_executable_secure.StartGroup_1.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig STR_signed_executable_secure.StartGroup_0.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig STR_signed_executable_secure.StartGroup_3.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig STR_signed_executable_secure.Responder_0.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (Deriv.sound sig s4 (.app "pair" [.app "fst" [.sent 13], .app "pair" [.app "fst" [.app "snd" [.sent 13]], .app "snd" [.app "snd" [.sent 13]]]]) _ (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig STR_signed_executable_secure.Initiator_0.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig STR_signed_executable_secure.Initiator_2.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (Deriv.sound sig s7 (.app "pair" [.app "fst" [.sent 19], .app "pair" [.app "fst" [.app "snd" [.sent 19]], .app "snd" [.app "snd" [.sent 19]]]]) _ (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig STR_signed_executable_secure.Responder_1.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig STR_signed_executable_secure.Responder_3.deep bs10 (by native_decide) (by native_decide))

theorem reachable : s10.Reachable transition := r10

theorem linear : Linear TamarinDyLean.DFact s10 := linear_of_nodup s10 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s10).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s10 STR_signed_executable_secure.key_reachable_2.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s10))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s10 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : STR_signed_executable_secure.key_reachable_2 := (semantics_iff STR_signed_executable_secure.key_reachable_2.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s10, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s10) (by native_decide)⟩
end STR_signed_executable_secure.Replay
