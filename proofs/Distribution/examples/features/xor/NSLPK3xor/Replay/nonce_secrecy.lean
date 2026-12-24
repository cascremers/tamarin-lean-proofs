-- The replay of Tamarin's trace for lemma `nonce_secrecy` of `examples/features/xor/NSLPK3xor.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.features.xor.NSLPK3xor.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.features.xor.NSLPK3xor.ReplayModel

set_option tamarin.corpusLemmas true

namespace NSLPK3XOR.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"ltkA", .fresh⟩, .fresh 0), (⟨"A", .pub⟩, .pub "$R")]
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"ltkA", .fresh⟩, .fresh 5), (⟨"A", .pub⟩, .pub "$A")]
def i2 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"ltkA", .fresh⟩, .fresh 10), (⟨"A", .pub⟩, .pub "$R.1")]
def i3 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .pub "$R.1"), (⟨"ltkA", .msg⟩, .fresh 10)]
def i4 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [12])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"ni", .fresh⟩, .fresh 17), (⟨"pkR", .msg⟩, .app "pk" [.fresh 10]), (⟨"I", .pub⟩, .pub "$A"), (⟨"R", .pub⟩, .pub "$R.1")]
def i5 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [13])⟩
def s5 : ExecTrace := runStep transition s4 i5
def i6 : transition.Input := ⟨.isend, (.app "aenc" [.app "pair" [.pub "1", .app "pair" [.fresh 17, .pub "$A"]], .app "pk" [.fresh 0]] : GTerm).eval sig⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"nr", .fresh⟩, .fresh 23), (⟨"I", .msg⟩, .pub "$A"), (⟨"ltkR", .msg⟩, .fresh 0), (⟨"ni", .msg⟩, .fresh 17), (⟨"pkI", .msg⟩, .app "pk" [.fresh 5]), (⟨"R", .pub⟩, .pub "$R")]
def i7 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [2, 22, 8])⟩
def s7 : ExecTrace := runStep transition s6 i7
def i8 : transition.Input := ⟨.isend, (.app "aenc" [.app "pair" [.pub "2", .app "pair" [.fresh 17, .app "xor" [.fresh 23, .pub "$R"]]], .app "pk" [.fresh 5]] : GTerm).eval sig⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"I", .msg⟩, .pub "$A"), (⟨"R", .msg⟩, .pub "$R.1"), (⟨"ltkI", .msg⟩, .fresh 5), (⟨"ni", .msg⟩, .fresh 17), (⟨"pkR", .msg⟩, .app "pk" [.fresh 10]), (⟨"x", .msg⟩, .app "xor" [.fresh 23, .pub "$R"])]
def i9 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [19, 7, 28, 13])⟩
def s9 : ExecTrace := runStep transition s8 i9
def i10 : transition.Input := ⟨.isend, (.fresh 23 : GTerm).eval sig⟩
def s10 : ExecTrace := runStep transition s9 i10
def i11 : transition.Input := ⟨.isend, (.app "aenc" [.app "pair" [.pub "3", .fresh 23], .app "pk" [.fresh 0]] : GTerm).eval sig⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"I", .msg⟩, .pub "$A"), (⟨"R", .msg⟩, .pub "$R"), (⟨"ltkR", .msg⟩, .fresh 0), (⟨"ni", .msg⟩, .fresh 17), (⟨"nr", .msg⟩, .fresh 23)]
def i12 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [25, 2, 36])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .pub "$R"), (⟨"B", .msg⟩, .pub "$A"), (⟨"m", .msg⟩, .fresh 23)]
def i13 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [38])⟩
def s13 : ExecTrace := runStep transition s12 i13

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig NSLPK3XOR.Register_pk.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig NSLPK3XOR.Register_pk.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig NSLPK3XOR.Register_pk.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig NSLPK3XOR.Reveal_ltk.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig NSLPK3XOR.I_1.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (Deriv.sound sig s5 (.app "aenc" [.app "pair" [.pub "1", .app "pair" [.app "fst" [.app "snd" [.app "adec" [.sent 20, .sent 16]]], .pub "$A"]], .sent 4]) _ (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig NSLPK3XOR.R_1.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (Deriv.sound sig s7 (.sent 26) _ (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig NSLPK3XOR.I_2.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (Deriv.sound sig s9 (.app "xor" [.app "snd" [.app "adec" [.sent 32, .sent 16]], .app "xor" [.pub "$R", .pub "$R.1"]]) _ (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (Deriv.sound sig s10 (.app "aenc" [.app "pair" [.pub "3", .app "xor" [.app "snd" [.app "adec" [.sent 32, .sent 16]], .app "xor" [.pub "$R", .pub "$R.1"]]], .sent 4]) _ (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig NSLPK3XOR.R_2.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig NSLPK3XOR.Secrecy_claim.deep bs13 (by native_decide) (by native_decide))

theorem reachable : s13.Reachable transition := r13

theorem linear : Linear TamarinDyLean.DFact s13 := linear_of_nodup s13 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s13).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s13 NSLPK3XOR.nonce_secrecy.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s13))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s13 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem refutation : ¬ NSLPK3XOR.nonce_secrecy := fun h => TamarinDyLean.ev_false (actionAt_iff s13) (by native_decide) (((semantics_iff NSLPK3XOR.nonce_secrecy.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s13 reachable linear restrictions_hold)
end NSLPK3XOR.Replay
