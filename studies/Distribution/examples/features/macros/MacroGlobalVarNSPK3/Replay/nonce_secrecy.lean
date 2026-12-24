-- The replay of Tamarin's trace for lemma `nonce_secrecy` of `examples/features/macros/MacroGlobalVarNSPK3.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.features.macros.MacroGlobalVarNSPK3.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.features.macros.MacroGlobalVarNSPK3.ReplayModel

set_option tamarin.corpusLemmas true

namespace MacroGlobalVarNSPK3.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"ltkA", .fresh⟩, .fresh 0), (⟨"A", .pub⟩, .pub "$R.1")]
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"ltkA", .fresh⟩, .fresh 5), (⟨"A", .pub⟩, .pub "$I")]
def i2 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"ltkA", .fresh⟩, .fresh 10), (⟨"A", .pub⟩, .pub "$R")]
def i3 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"ni", .fresh⟩, .fresh 15), (⟨"pkR", .msg⟩, .app "pk" [.fresh 10]), (⟨"I", .pub⟩, .pub "$I"), (⟨"R", .pub⟩, .pub "$R")]
def i4 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [13])⟩
def s4 : ExecTrace := runStep transition s3 i4
def i5 : transition.Input := ⟨.isend, (.app "aenc" [.app "pair" [.pub "1", .app "pair" [.fresh 15, .pub "$I"]], .app "pk" [.fresh 10]] : GTerm).eval sig⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .pub "$R.1"), (⟨"ltkA", .msg⟩, .fresh 0)]
def i6 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [2])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"ltkA", .fresh⟩, .fresh 23), (⟨"A", .pub⟩, .pub "$R")]
def i7 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"ltkA", .fresh⟩, .fresh 28), (⟨"A", .pub⟩, .pub "$I")]
def i8 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"nr", .fresh⟩, .fresh 33), (⟨"I", .msg⟩, .pub "$I"), (⟨"ltkR", .msg⟩, .fresh 10), (⟨"ni", .msg⟩, .fresh 15), (⟨"pkI", .msg⟩, .app "pk" [.fresh 28]), (⟨"R", .pub⟩, .pub "$R")]
def i9 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [12, 20, 31])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .pub "$I"), (⟨"ltkA", .msg⟩, .fresh 28)]
def i10 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [30])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"ltkA", .fresh⟩, .fresh 39), (⟨"A", .pub⟩, .pub "$R")]
def i11 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"ltkA", .fresh⟩, .fresh 44), (⟨"A", .pub⟩, .pub "$A")]
def i12 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"ni", .fresh⟩, .fresh 49), (⟨"pkR", .msg⟩, .app "pk" [.fresh 0]), (⟨"I", .pub⟩, .pub "$A"), (⟨"R", .pub⟩, .pub "$R.1")]
def i13 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [3])⟩
def s13 : ExecTrace := runStep transition s12 i13
def i14 : transition.Input := ⟨.isend, (.app "aenc" [.app "pair" [.pub "1", .app "pair" [.fresh 49, .pub "$A"]], .app "pk" [.fresh 39]] : GTerm).eval sig⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"nr", .fresh⟩, .fresh 55), (⟨"I", .msg⟩, .pub "$A"), (⟨"ltkR", .msg⟩, .fresh 39), (⟨"ni", .msg⟩, .fresh 49), (⟨"pkI", .msg⟩, .app "pk" [.fresh 44]), (⟨"R", .pub⟩, .pub "$R")]
def i15 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [41, 54, 47])⟩
def s15 : ExecTrace := runStep transition s14 i15
def i16 : transition.Input := ⟨.isend, (.app "aenc" [.app "pair" [.pub "2", .app "pair" [.fresh 49, .fresh 55]], .app "pk" [.fresh 44]] : GTerm).eval sig⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"ltkA", .fresh⟩, .fresh 61), (⟨"A", .pub⟩, .pub "$R.1")]
def i17 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [])⟩
def s17 : ExecTrace := runStep transition s16 i17
def bs18 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .pub "$R.1"), (⟨"ltkA", .msg⟩, .fresh 61)]
def i18 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [63])⟩
def s18 : ExecTrace := runStep transition s17 i18
def bs19 : TamarinDyLean.Replay.Bindings := [(⟨"I", .msg⟩, .pub "$A"), (⟨"R", .msg⟩, .pub "$R.1"), (⟨"ltkI", .msg⟩, .fresh 44), (⟨"ni", .msg⟩, .fresh 49), (⟨"nr", .msg⟩, .fresh 55), (⟨"pkR", .msg⟩, .app "pk" [.fresh 61])]
def i19 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs19, [51, 46, 60, 64])⟩
def s19 : ExecTrace := runStep transition s18 i19
def i20 : transition.Input := ⟨.isend, (.fresh 55 : GTerm).eval sig⟩
def s20 : ExecTrace := runStep transition s19 i20
def i21 : transition.Input := ⟨.isend, (.app "aenc" [.app "pair" [.pub "2", .app "pair" [.fresh 15, .fresh 55]], .app "pk" [.fresh 5]] : GTerm).eval sig⟩
def s21 : ExecTrace := runStep transition s20 i21
def bs22 : TamarinDyLean.Replay.Bindings := [(⟨"I", .msg⟩, .pub "$I"), (⟨"R", .msg⟩, .pub "$R"), (⟨"ltkI", .msg⟩, .fresh 5), (⟨"ni", .msg⟩, .fresh 15), (⟨"nr", .msg⟩, .fresh 55), (⟨"pkR", .msg⟩, .app "pk" [.fresh 23])]
def i22 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs22, [17, 7, 75, 26])⟩
def s22 : ExecTrace := runStep transition s21 i22
def i23 : transition.Input := ⟨.isend, (.app "aenc" [.app "pair" [.pub "3", .fresh 55], .app "pk" [.fresh 23]] : GTerm).eval sig⟩
def s23 : ExecTrace := runStep transition s22 i23
def bs24 : TamarinDyLean.Replay.Bindings := [(⟨"I", .msg⟩, .pub "$A"), (⟨"R", .msg⟩, .pub "$R"), (⟨"ltkR", .msg⟩, .fresh 23), (⟨"ni", .msg⟩, .fresh 49), (⟨"nr", .msg⟩, .fresh 55)]
def i24 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs24, [57, 25, 81])⟩
def s24 : ExecTrace := runStep transition s23 i24
def bs25 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .pub "$R"), (⟨"B", .msg⟩, .pub "$A"), (⟨"m", .msg⟩, .fresh 55)]
def i25 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs25, [83])⟩
def s25 : ExecTrace := runStep transition s24 i25

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig MacroGlobalVarNSPK3.Register_pk.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig MacroGlobalVarNSPK3.Register_pk.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig MacroGlobalVarNSPK3.Register_pk.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig MacroGlobalVarNSPK3.I_1.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (Deriv.sound sig s4 (.sent 18) _ (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig MacroGlobalVarNSPK3.Reveal_ltk.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig MacroGlobalVarNSPK3.Register_pk.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig MacroGlobalVarNSPK3.Register_pk.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig MacroGlobalVarNSPK3.R_1.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig MacroGlobalVarNSPK3.Reveal_ltk.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig MacroGlobalVarNSPK3.Register_pk.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig MacroGlobalVarNSPK3.Register_pk.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig MacroGlobalVarNSPK3.I_1.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (Deriv.sound sig s13 (.app "aenc" [.app "pair" [.pub "1", .app "pair" [.app "fst" [.app "snd" [.app "adec" [.sent 52, .sent 22]]], .pub "$A"]], .sent 43]) _ (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig MacroGlobalVarNSPK3.R_1.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (Deriv.sound sig s15 (.sent 58) _ (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig MacroGlobalVarNSPK3.Register_pk.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (TamarinDyLean.Replay.wf sig MacroGlobalVarNSPK3.Reveal_ltk.deep bs18 (by native_decide) (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (TamarinDyLean.Replay.wf sig MacroGlobalVarNSPK3.I_2.deep bs19 (by native_decide) (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (Deriv.sound sig s19 (.app "snd" [.app "adec" [.sent 71, .sent 67]]) _ (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (Deriv.sound sig s20 (.app "aenc" [.app "pair" [.pub "2", .app "pair" [.app "fst" [.app "snd" [.app "adec" [.sent 36, .sent 38]]], .app "snd" [.app "adec" [.sent 71, .sent 67]]]], .sent 9]) _ (by native_decide))
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (TamarinDyLean.Replay.wf sig MacroGlobalVarNSPK3.I_2.deep bs22 (by native_decide) (by native_decide))
theorem r23 : s23.Reachable transition := reachable_step r22 i23 (Deriv.sound sig s22 (.sent 79) _ (by native_decide))
theorem r24 : s24.Reachable transition := reachable_step r23 i24 (TamarinDyLean.Replay.wf sig MacroGlobalVarNSPK3.R_2.deep bs24 (by native_decide) (by native_decide))
theorem r25 : s25.Reachable transition := reachable_step r24 i25 (TamarinDyLean.Replay.wf sig MacroGlobalVarNSPK3.Secrecy_claim.deep bs25 (by native_decide) (by native_decide))

theorem reachable : s25.Reachable transition := r25

theorem linear : Linear TamarinDyLean.DFact s25 := linear_of_nodup s25 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s25).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s25 MacroGlobalVarNSPK3.nonce_secrecy.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s25))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s25 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem refutation : ¬ MacroGlobalVarNSPK3.nonce_secrecy := fun h => TamarinDyLean.ev_false (actionAt_iff s25) (by native_decide) (((semantics_iff MacroGlobalVarNSPK3.nonce_secrecy.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s25 reachable linear restrictions_hold)
end MacroGlobalVarNSPK3.Replay
