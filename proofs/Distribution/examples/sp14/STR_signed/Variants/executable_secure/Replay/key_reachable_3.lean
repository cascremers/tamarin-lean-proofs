-- The replay of Tamarin's trace for lemma `key_reachable_3` of `examples/sp14/STR_signed+executable+secure.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.sp14.STR_signed.Variants.executable_secure.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.sp14.STR_signed.Variants.executable_secure.ReplayModel

set_option tamarin.corpusLemmas true
set_option tamarin.flags "executable,secure"
set_option tamarin.namespaceSuffix "_executable_secure"

namespace STR_signed_executable_secure.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0), (⟨"one", .msg⟩, .app "one" []), (⟨"I", .pub⟩, .pub "$I"), (⟨"R", .pub⟩, .pub "$R")]
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0), (⟨"num", .msg⟩, .app "one" []), (⟨"one", .msg⟩, .app "one" []), (⟨"resps", .msg⟩, .app "union" [.app "pair" [.app "one" [], .pub "$R"], .pub "nil"]), (⟨"I", .pub⟩, .pub "$I"), (⟨"R", .pub⟩, .pub "$R1")]
def i2 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [2])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0), (⟨"num", .msg⟩, .app "union" [.app "one" [], .app "one" []]), (⟨"one", .msg⟩, .app "one" []), (⟨"resps", .msg⟩, .app "union" [.app "pair" [.app "one" [], .pub "$R"], .app "union" [.app "pair" [.app "union" [.app "one" [], .app "one" []], .pub "$R1"], .pub "nil"]]), (⟨"I", .pub⟩, .pub "$I")]
def i3 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [5])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0), (⟨"j", .msg⟩, .app "one" []), (⟨"notStarted", .msg⟩, .app "union" [.app "pair" [.app "union" [.app "one" [], .app "one" []], .pub "$R1"], .pub "nil"]), (⟨"one", .msg⟩, .app "one" []), (⟨"started", .msg⟩, .pub "nil"), (⟨"I", .pub⟩, .pub "$I"), (⟨"R", .pub⟩, .pub "$R")]
def i4 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [8])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0), (⟨"j", .msg⟩, .app "union" [.app "one" [], .app "one" []]), (⟨"notStarted", .msg⟩, .pub "nil"), (⟨"one", .msg⟩, .app "one" []), (⟨"started", .msg⟩, .app "union" [.app "pair" [.app "one" [], .pub "$R"], .pub "nil"]), (⟨"I", .pub⟩, .pub "$I"), (⟨"R", .pub⟩, .pub "$R1")]
def i5 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [10])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0), (⟨"r", .fresh⟩, .fresh 15), (⟨"above", .msg⟩, .pub "nil"), (⟨"below", .msg⟩, .app "union" [.app "pair" [.app "one" [], .pub "$R"], .pub "nil"]), (⟨"j", .msg⟩, .app "union" [.app "one" [], .app "one" []]), (⟨"I", .pub⟩, .pub "$I"), (⟨"R1", .pub⟩, .pub "$R1")]
def i6 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [14])⟩
def s6 : ExecTrace := runStep transition s5 i6
def i7 : transition.Input := ⟨.isend, (.app "pair" [.app "sign" [.app "sk" [.pub "$R1"], .app "pair" [.app "blindedRandomOf" [.app "pair" [.app "union" [.app "one" [], .app "one" []], .fresh 0]], .app "exp" [.pub "g", .fresh 15]]], .app "pair" [.app "blindedRandomOf" [.app "pair" [.app "union" [.app "one" [], .app "one" []], .fresh 0]], .app "exp" [.pub "g", .fresh 15]]] : GTerm).eval sig⟩
def s7 : ExecTrace := runStep transition s6 i7
def i8 : transition.Input := ⟨.isend, (.app "pair" [.app "sign" [.app "sk" [.pub "$R1"], .app "pair" [.app "blindedRandomOf" [.app "pair" [.app "union" [.app "one" [], .app "one" []], .fresh 0]], .app "exp" [.pub "g", .fresh 15]]], .app "pair" [.app "blindedRandomOf" [.app "pair" [.app "union" [.app "one" [], .app "one" []], .fresh 0]], .app "exp" [.pub "g", .fresh 15]]] : GTerm).eval sig⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0), (⟨"r", .fresh⟩, .fresh 23), (⟨"above", .msg⟩, .app "union" [.app "pair" [.app "union" [.app "one" [], .app "one" []], .pub "$R1"], .pub "nil"]), (⟨"below", .msg⟩, .pub "nil"), (⟨"j", .msg⟩, .app "one" []), (⟨"I", .pub⟩, .pub "$I"), (⟨"R1", .pub⟩, .pub "$R")]
def i9 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [11])⟩
def s9 : ExecTrace := runStep transition s8 i9
def i10 : transition.Input := ⟨.isend, (.app "pair" [.app "sign" [.app "sk" [.pub "$R"], .app "pair" [.app "blindedRandomOf" [.app "pair" [.app "one" [], .fresh 0]], .app "exp" [.pub "g", .fresh 23]]], .app "pair" [.app "blindedRandomOf" [.app "pair" [.app "one" [], .fresh 0]], .app "exp" [.pub "g", .fresh 23]]] : GTerm).eval sig⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0), (⟨"r", .fresh⟩, .fresh 29), (⟨"br", .msg⟩, .app "exp" [.pub "g", .fresh 23]), (⟨"one", .msg⟩, .app "one" []), (⟨"resps", .msg⟩, .app "union" [.app "pair" [.app "union" [.app "one" [], .app "one" []], .pub "$R1"], .pub "nil"]), (⟨"I", .pub⟩, .pub "$I"), (⟨"R1", .pub⟩, .pub "$R")]
def i11 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [7, 28])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0), (⟨"br", .msg⟩, .app "exp" [.pub "g", .fresh 15]), (⟨"handled", .msg⟩, .app "union" [.app "pair" [.app "one" [], .pub "$R"], .pub "nil"]), (⟨"j", .msg⟩, .app "union" [.app "one" [], .app "one" []]), (⟨"key", .msg⟩, .app "exp" [.pub "g", .app "mult" [.fresh 23, .fresh 29]]), (⟨"notHandled", .msg⟩, .pub "nil"), (⟨"one", .msg⟩, .app "one" []), (⟨"I", .pub⟩, .pub "$I"), (⟨"R1", .pub⟩, .pub "$R1")]
def i12 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [31, 20])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0), (⟨"handled", .msg⟩, .app "union" [.app "pair" [.app "one" [], .pub "$R"], .app "union" [.app "pair" [.app "union" [.app "one" [], .app "one" []], .pub "$R1"], .pub "nil"]]), (⟨"j_", .msg⟩, .app "union" [.app "one" [], .app "union" [.app "one" [], .app "one" []]]), (⟨"key", .msg⟩, .app "exp" [.pub "g", .app "mult" [.app "te" [.app "exp" [.pub "g", .app "mult" [.fresh 23, .fresh 29]]], .fresh 15]]), (⟨"I", .pub⟩, .pub "$I")]
def i13 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [34])⟩
def s13 : ExecTrace := runStep transition s12 i13
def i14 : transition.Input := ⟨.isend, (.app "pair" [.app "sign" [.app "sk" [.pub "$I"], .app "pair" [.app "blindedKeyFor" [.app "pair" [.app "union" [.app "one" [], .app "one" []], .fresh 0]], .app "exp" [.pub "g", .app "te" [.app "exp" [.pub "g", .app "mult" [.fresh 23, .fresh 29]]]]]], .app "pair" [.app "blindedKeyFor" [.app "pair" [.app "union" [.app "one" [], .app "one" []], .fresh 0]], .app "exp" [.pub "g", .app "te" [.app "exp" [.pub "g", .app "mult" [.fresh 23, .fresh 29]]]]]] : GTerm).eval sig⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0), (⟨"r", .fresh⟩, .fresh 15), (⟨"above", .msg⟩, .pub "nil"), (⟨"below", .msg⟩, .app "union" [.app "pair" [.app "one" [], .pub "$R"], .app "union" [.app "pair" [.app "union" [.app "one" [], .app "one" []], .pub "$R1"], .pub "nil"]]), (⟨"bk", .msg⟩, .app "exp" [.pub "g", .app "te" [.app "exp" [.pub "g", .app "mult" [.fresh 23, .fresh 29]]]]), (⟨"j", .msg⟩, .app "union" [.app "one" [], .app "one" []]), (⟨"one", .msg⟩, .app "one" []), (⟨"I", .pub⟩, .pub "$I"), (⟨"R1", .pub⟩, .pub "$R1")]
def i15 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [17, 38])⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0), (⟨"below", .msg⟩, .app "union" [.app "pair" [.app "one" [], .pub "$R"], .app "union" [.app "pair" [.app "union" [.app "one" [], .app "one" []], .pub "$R1"], .pub "nil"]]), (⟨"j", .msg⟩, .app "union" [.app "one" [], .app "one" []]), (⟨"k_", .msg⟩, .app "union" [.app "one" [], .app "union" [.app "one" [], .app "one" []]]), (⟨"key", .msg⟩, .app "exp" [.pub "g", .app "mult" [.app "te" [.app "exp" [.pub "g", .app "mult" [.fresh 23, .fresh 29]]], .fresh 15]]), (⟨"I", .pub⟩, .pub "$I"), (⟨"R1", .pub⟩, .pub "$R1")]
def i16 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [40])⟩
def s16 : ExecTrace := runStep transition s15 i16
def i17 : transition.Input := ⟨.isend, (.app "pair" [.app "sign" [.app "sk" [.pub "$I"], .app "pair" [.app "blindedKeyFor" [.app "pair" [.app "one" [], .fresh 0]], .app "exp" [.pub "g", .fresh 29]]], .app "pair" [.app "blindedKeyFor" [.app "pair" [.app "one" [], .fresh 0]], .app "exp" [.pub "g", .fresh 29]]] : GTerm).eval sig⟩
def s17 : ExecTrace := runStep transition s16 i17
def bs18 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0), (⟨"r", .fresh⟩, .fresh 23), (⟨"above", .msg⟩, .app "union" [.app "pair" [.app "union" [.app "one" [], .app "one" []], .pub "$R1"], .pub "nil"]), (⟨"below", .msg⟩, .app "union" [.app "pair" [.app "one" [], .pub "$R"], .pub "nil"]), (⟨"bk", .msg⟩, .app "exp" [.pub "g", .fresh 29]), (⟨"j", .msg⟩, .app "one" []), (⟨"one", .msg⟩, .app "one" []), (⟨"I", .pub⟩, .pub "$I"), (⟨"R1", .pub⟩, .pub "$R")]
def i18 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [25, 43])⟩
def s18 : ExecTrace := runStep transition s17 i18
def bs19 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0), (⟨"above", .msg⟩, .pub "nil"), (⟨"below", .msg⟩, .app "union" [.app "pair" [.app "one" [], .pub "$R"], .pub "nil"]), (⟨"br", .msg⟩, .app "exp" [.pub "g", .fresh 15]), (⟨"j", .msg⟩, .app "one" []), (⟨"k", .msg⟩, .app "union" [.app "one" [], .app "one" []]), (⟨"key", .msg⟩, .app "exp" [.pub "g", .app "mult" [.fresh 23, .fresh 29]]), (⟨"one", .msg⟩, .app "one" []), (⟨"I", .pub⟩, .pub "$I"), (⟨"R1", .pub⟩, .pub "$R"), (⟨"R2", .pub⟩, .pub "$R1")]
def i19 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs19, [45, 22])⟩
def s19 : ExecTrace := runStep transition s18 i19
def bs20 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0), (⟨"below", .msg⟩, .app "union" [.app "pair" [.app "one" [], .pub "$R"], .app "union" [.app "pair" [.app "union" [.app "one" [], .app "one" []], .pub "$R1"], .pub "nil"]]), (⟨"j", .msg⟩, .app "one" []), (⟨"k_", .msg⟩, .app "union" [.app "one" [], .app "union" [.app "one" [], .app "one" []]]), (⟨"key", .msg⟩, .app "exp" [.pub "g", .app "mult" [.app "te" [.app "exp" [.pub "g", .app "mult" [.fresh 23, .fresh 29]]], .fresh 15]]), (⟨"I", .pub⟩, .pub "$I"), (⟨"R1", .pub⟩, .pub "$R")]
def i20 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [47])⟩
def s20 : ExecTrace := runStep transition s19 i20

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig STR_signed_executable_secure.StartGroup_1.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig STR_signed_executable_secure.StartGroup_2.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig STR_signed_executable_secure.StartGroup_0.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig STR_signed_executable_secure.StartGroup_3.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig STR_signed_executable_secure.StartGroup_3.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig STR_signed_executable_secure.Responder_0.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (Deriv.sound sig s6 (.app "pair" [.app "fst" [.sent 18], .app "pair" [.app "fst" [.app "snd" [.sent 18]], .app "snd" [.app "snd" [.sent 18]]]]) _ (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (Deriv.sound sig s7 (.app "pair" [.app "fst" [.sent 18], .app "pair" [.app "fst" [.app "snd" [.sent 18]], .app "snd" [.app "snd" [.sent 18]]]]) _ (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig STR_signed_executable_secure.Responder_0.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (Deriv.sound sig s9 (.app "pair" [.app "fst" [.sent 26], .app "pair" [.app "fst" [.app "snd" [.sent 26]], .app "snd" [.app "snd" [.sent 26]]]]) _ (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig STR_signed_executable_secure.Initiator_0.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig STR_signed_executable_secure.Initiator_1.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig STR_signed_executable_secure.Initiator_2.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (Deriv.sound sig s13 (.app "pair" [.app "fst" [.sent 35], .app "pair" [.app "fst" [.app "snd" [.sent 35]], .app "snd" [.app "snd" [.sent 35]]]]) _ (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig STR_signed_executable_secure.Responder_1.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig STR_signed_executable_secure.Responder_3.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (Deriv.sound sig s16 (.app "pair" [.app "fst" [.sent 32], .app "pair" [.app "fst" [.app "snd" [.sent 32]], .app "snd" [.app "snd" [.sent 32]]]]) _ (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (TamarinDyLean.Replay.wf sig STR_signed_executable_secure.Responder_1.deep bs18 (by native_decide) (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (TamarinDyLean.Replay.wf sig STR_signed_executable_secure.Responder_2.deep bs19 (by native_decide) (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (TamarinDyLean.Replay.wf sig STR_signed_executable_secure.Responder_3.deep bs20 (by native_decide) (by native_decide))

theorem reachable : s20.Reachable transition := r20

theorem linear : Linear TamarinDyLean.DFact s20 := linear_of_nodup s20 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s20).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s20 STR_signed_executable_secure.key_reachable_3.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s20))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s20 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : STR_signed_executable_secure.key_reachable_3 := (semantics_iff STR_signed_executable_secure.key_reachable_3.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s20, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s20) (by native_decide)⟩
end STR_signed_executable_secure.Replay
