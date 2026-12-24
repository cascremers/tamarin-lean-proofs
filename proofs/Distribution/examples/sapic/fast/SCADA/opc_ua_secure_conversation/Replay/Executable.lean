-- The replay of Tamarin's trace for lemma `Executable` of `examples/sapic/fast/SCADA/opc_ua_secure_conversation.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.sapic.fast.SCADA.opc_ua_secure_conversation.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.sapic.fast.SCADA.opc_ua_secure_conversation.ReplayModel

set_option tamarin.corpusLemmas true

namespace OPC_UA_Secure_Communication.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := []
def i1 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def i2 : transition.Input := ⟨.isend, (.app "pair" [.pub "c", .pub "?seq"] : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"mid_", .fresh⟩, .fresh 4)]
def i3 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"prog_1", .fresh⟩, .fresh 8), (⟨"a.1", .msg⟩, .fresh 9), (⟨"b.1", .msg⟩, .fresh 10), (⟨"kEnc.1", .msg⟩, .fresh 12), (⟨"kSign.1", .msg⟩, .fresh 11)]
def i4 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [1])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"prog_1", .fresh⟩, .fresh 8), (⟨"a.1", .msg⟩, .fresh 9), (⟨"b.1", .msg⟩, .fresh 10), (⟨"kEnc.1", .msg⟩, .fresh 12), (⟨"kSign.1", .msg⟩, .fresh 11)]
def i5 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [14])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"prog_1", .fresh⟩, .fresh 8), (⟨"a.1", .msg⟩, .fresh 9), (⟨"b.1", .msg⟩, .fresh 10), (⟨"kEnc.1", .msg⟩, .fresh 12), (⟨"kSign.1", .msg⟩, .fresh 11)]
def i6 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [15])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"prog_1", .fresh⟩, .fresh 8), (⟨"prog_11111111", .fresh⟩, .fresh 20), (⟨"a.1", .msg⟩, .fresh 9), (⟨"b.1", .msg⟩, .fresh 10), (⟨"kEnc.1", .msg⟩, .fresh 12), (⟨"kSign.1", .msg⟩, .fresh 11)]
def i7 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [17])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"prog_1", .fresh⟩, .fresh 8), (⟨"prog_11111111", .fresh⟩, .fresh 20), (⟨"a.1", .msg⟩, .fresh 9), (⟨"b.1", .msg⟩, .fresh 10), (⟨"kEnc.1", .msg⟩, .fresh 12), (⟨"kSign.1", .msg⟩, .fresh 11), (⟨"lock", .msg⟩, .fresh 23)]
def i8 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [22])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"prog_1", .fresh⟩, .fresh 8), (⟨"prog_11111111", .fresh⟩, .fresh 20), (⟨"prog_1111111111", .fresh⟩, .fresh 26), (⟨"a.1", .msg⟩, .fresh 9), (⟨"b.1", .msg⟩, .fresh 10), (⟨"kEnc.1", .msg⟩, .fresh 12), (⟨"kSign.1", .msg⟩, .fresh 11), (⟨"lock", .msg⟩, .fresh 23), (⟨"seq.1", .msg⟩, .pub "?seq")]
def i9 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [25, 3])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"prog_1", .fresh⟩, .fresh 8), (⟨"prog_11111211", .fresh⟩, .fresh 29), (⟨"a.1", .msg⟩, .fresh 9), (⟨"b.1", .msg⟩, .fresh 10), (⟨"kEnc.1", .msg⟩, .fresh 12), (⟨"kSign.1", .msg⟩, .fresh 11)]
def i10 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [19])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"prog_1", .fresh⟩, .fresh 8), (⟨"prog_11111211", .fresh⟩, .fresh 29), (⟨"a.1", .msg⟩, .fresh 9), (⟨"b.1", .msg⟩, .fresh 10), (⟨"kEnc.1", .msg⟩, .fresh 12), (⟨"kSign.1", .msg⟩, .fresh 11), (⟨"lock.1", .msg⟩, .fresh 32)]
def i11 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [31])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"prog_1", .fresh⟩, .fresh 8), (⟨"prog_11111111", .fresh⟩, .fresh 20), (⟨"prog_1111111111", .fresh⟩, .fresh 26), (⟨"a.1", .msg⟩, .fresh 9), (⟨"b.1", .msg⟩, .fresh 10), (⟨"kEnc.1", .msg⟩, .fresh 12), (⟨"kSign.1", .msg⟩, .fresh 11), (⟨"lock", .msg⟩, .fresh 23), (⟨"m.1", .msg⟩, .fresh 35), (⟨"seq.1", .msg⟩, .pub "?seq")]
def i12 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [28])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"prog_1", .fresh⟩, .fresh 8), (⟨"prog_11111111", .fresh⟩, .fresh 20), (⟨"prog_1111111111", .fresh⟩, .fresh 26), (⟨"a.1", .msg⟩, .fresh 9), (⟨"b.1", .msg⟩, .fresh 10), (⟨"kEnc.1", .msg⟩, .fresh 12), (⟨"kSign.1", .msg⟩, .fresh 11), (⟨"lock", .msg⟩, .fresh 23), (⟨"m.1", .msg⟩, .fresh 35), (⟨"seq.1", .msg⟩, .pub "?seq")]
def i13 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [37])⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"mid_1111111111111", .fresh⟩, .fresh 4), (⟨"prog_1", .fresh⟩, .fresh 8), (⟨"prog_11111111", .fresh⟩, .fresh 20), (⟨"prog_1111111111", .fresh⟩, .fresh 26), (⟨"a.1", .msg⟩, .fresh 9), (⟨"b.1", .msg⟩, .fresh 10), (⟨"kEnc.1", .msg⟩, .fresh 12), (⟨"kSign.1", .msg⟩, .fresh 11), (⟨"lock", .msg⟩, .fresh 23), (⟨"m.1", .msg⟩, .fresh 35), (⟨"seq.1", .msg⟩, .pub "?seq"), (⟨"MH", .pub⟩, .pub "$MH"), (⟨"SH", .pub⟩, .pub "$SH"), (⟨"pad", .pub⟩, .pub "$pad")]
def i14 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [7, 39])⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"prog_1", .fresh⟩, .fresh 8), (⟨"prog_11111111", .fresh⟩, .fresh 20), (⟨"prog_1111111111", .fresh⟩, .fresh 26), (⟨"a.1", .msg⟩, .fresh 9), (⟨"b.1", .msg⟩, .fresh 10), (⟨"kEnc.1", .msg⟩, .fresh 12), (⟨"kSign.1", .msg⟩, .fresh 11), (⟨"lock", .msg⟩, .fresh 23), (⟨"m.1", .msg⟩, .fresh 35), (⟨"seq.1", .msg⟩, .pub "?seq"), (⟨"MH", .pub⟩, .pub "$MH"), (⟨"SH", .pub⟩, .pub "$SH"), (⟨"pad", .pub⟩, .pub "$pad")]
def i15 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [41])⟩
def s15 : ExecTrace := runStep transition s14 i15
def i16 : transition.Input := ⟨.isend, (.app "pair" [.pub "$MH", .app "pair" [.pub "$SH", .app "senc" [.app "pair" [.pub "?seq", .app "pair" [.fresh 35, .app "pair" [.pub "$pad", .app "mac" [.app "pair" [.pub "$MH", .app "pair" [.pub "$SH", .app "pair" [.pub "?seq", .app "pair" [.fresh 35, .pub "$pad"]]]], .fresh 11]]]], .fresh 12]]] : GTerm).eval sig⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"mid_111112111", .fresh⟩, .fresh 4), (⟨"prog_1", .fresh⟩, .fresh 8), (⟨"prog_11111211", .fresh⟩, .fresh 29), (⟨"prog_1111121111", .fresh⟩, .fresh 46), (⟨"MH.1", .msg⟩, .pub "$MH"), (⟨"SH.1", .msg⟩, .pub "$SH"), (⟨"a.1", .msg⟩, .fresh 9), (⟨"b.1", .msg⟩, .fresh 10), (⟨"kEnc.1", .msg⟩, .fresh 12), (⟨"kSign.1", .msg⟩, .fresh 11), (⟨"lock.1", .msg⟩, .fresh 32), (⟨"m.2", .msg⟩, .fresh 35), (⟨"pad.1", .msg⟩, .pub "$pad"), (⟨"seq.2", .msg⟩, .pub "?seq"), (⟨"xmac.1", .msg⟩, .app "mac" [.app "pair" [.pub "$MH", .app "pair" [.pub "$SH", .app "pair" [.pub "?seq", .app "pair" [.fresh 35, .pub "$pad"]]]], .fresh 11])]
def i17 : transition.Input := ⟨.rule ⟨14, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [34, 45, 6])⟩
def s17 : ExecTrace := runStep transition s16 i17
def bs18 : TamarinDyLean.Replay.Bindings := [(⟨"prog_1", .fresh⟩, .fresh 8), (⟨"prog_11111211", .fresh⟩, .fresh 29), (⟨"prog_1111121111", .fresh⟩, .fresh 46), (⟨"MH.1", .msg⟩, .pub "$MH"), (⟨"SH.1", .msg⟩, .pub "$SH"), (⟨"a.1", .msg⟩, .fresh 9), (⟨"b.1", .msg⟩, .fresh 10), (⟨"kEnc.1", .msg⟩, .fresh 12), (⟨"kSign.1", .msg⟩, .fresh 11), (⟨"lock.1", .msg⟩, .fresh 32), (⟨"m.2", .msg⟩, .fresh 35), (⟨"pad.1", .msg⟩, .pub "$pad"), (⟨"seq.2", .msg⟩, .pub "?seq"), (⟨"xmac.1", .msg⟩, .app "mac" [.app "pair" [.pub "$MH", .app "pair" [.pub "$SH", .app "pair" [.pub "?seq", .app "pair" [.fresh 35, .pub "$pad"]]]], .fresh 11])]
def i18 : transition.Input := ⟨.rule ⟨15, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [48])⟩
def s18 : ExecTrace := runStep transition s17 i18
def bs19 : TamarinDyLean.Replay.Bindings := [(⟨"prog_1", .fresh⟩, .fresh 8), (⟨"prog_11111211", .fresh⟩, .fresh 29), (⟨"prog_1111121111", .fresh⟩, .fresh 46), (⟨"MH.1", .msg⟩, .pub "$MH"), (⟨"SH.1", .msg⟩, .pub "$SH"), (⟨"a.1", .msg⟩, .fresh 9), (⟨"b.1", .msg⟩, .fresh 10), (⟨"kEnc.1", .msg⟩, .fresh 12), (⟨"kSign.1", .msg⟩, .fresh 11), (⟨"lock.1", .msg⟩, .fresh 32), (⟨"m.2", .msg⟩, .fresh 35), (⟨"pad.1", .msg⟩, .pub "$pad"), (⟨"seq.2", .msg⟩, .pub "?seq"), (⟨"xmac.1", .msg⟩, .app "mac" [.app "pair" [.pub "$MH", .app "pair" [.pub "$SH", .app "pair" [.pub "?seq", .app "pair" [.fresh 35, .pub "$pad"]]]], .fresh 11])]
def i19 : transition.Input := ⟨.rule ⟨16, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs19, [50])⟩
def s19 : ExecTrace := runStep transition s18 i19
def bs20 : TamarinDyLean.Replay.Bindings := [(⟨"prog_1", .fresh⟩, .fresh 8), (⟨"prog_11111211", .fresh⟩, .fresh 29), (⟨"prog_1111121111", .fresh⟩, .fresh 46), (⟨"MH.1", .msg⟩, .pub "$MH"), (⟨"SH.1", .msg⟩, .pub "$SH"), (⟨"a.1", .msg⟩, .fresh 9), (⟨"b.1", .msg⟩, .fresh 10), (⟨"kEnc.1", .msg⟩, .fresh 12), (⟨"kSign.1", .msg⟩, .fresh 11), (⟨"lock.1", .msg⟩, .fresh 32), (⟨"m.2", .msg⟩, .fresh 35), (⟨"pad.1", .msg⟩, .pub "$pad"), (⟨"seq.2", .msg⟩, .pub "?seq"), (⟨"xmac.1", .msg⟩, .app "mac" [.app "pair" [.pub "$MH", .app "pair" [.pub "$SH", .app "pair" [.pub "?seq", .app "pair" [.fresh 35, .pub "$pad"]]]], .fresh 11])]
def i20 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [52])⟩
def s20 : ExecTrace := runStep transition s19 i20
def bs21 : TamarinDyLean.Replay.Bindings := [(⟨"prog_1", .fresh⟩, .fresh 8), (⟨"prog_11111211", .fresh⟩, .fresh 29), (⟨"prog_1111121111", .fresh⟩, .fresh 46), (⟨"MH.1", .msg⟩, .pub "$MH"), (⟨"SH.1", .msg⟩, .pub "$SH"), (⟨"a.1", .msg⟩, .fresh 9), (⟨"b.1", .msg⟩, .fresh 10), (⟨"kEnc.1", .msg⟩, .fresh 12), (⟨"kSign.1", .msg⟩, .fresh 11), (⟨"lock.1", .msg⟩, .fresh 32), (⟨"m.2", .msg⟩, .fresh 35), (⟨"pad.1", .msg⟩, .pub "$pad"), (⟨"seq.2", .msg⟩, .pub "?seq"), (⟨"xmac.1", .msg⟩, .app "mac" [.app "pair" [.pub "$MH", .app "pair" [.pub "$SH", .app "pair" [.pub "?seq", .app "pair" [.fresh 35, .pub "$pad"]]]], .fresh 11])]
def i21 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs21, [54])⟩
def s21 : ExecTrace := runStep transition s20 i21

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig OPC_UA_Secure_Communication.Init.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.app "pair" [.pub "c", .pub "?seq"]) _ (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig OPC_UA_Secure_Communication.MessageIDRule.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig OPC_UA_Secure_Communication.p_1_.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig OPC_UA_Secure_Communication.A_0_111111.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig OPC_UA_Secure_Communication.B_0_111112.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig OPC_UA_Secure_Communication.p_1_1111111.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig OPC_UA_Secure_Communication.lockab_0_11111111.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig OPC_UA_Secure_Communication.incseq_0_111111111.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig OPC_UA_Secure_Communication.p_1_1111121.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig OPC_UA_Secure_Communication.lockba_0_11111211.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig OPC_UA_Secure_Communication.eventSeqSentabseq_0_1111111111.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig OPC_UA_Secure_Communication.eventSentabm_0_111111111111.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig OPC_UA_Secure_Communication.outrMHSHsencseqmpadmacMHSHseqmpadkSignkEnc_0_1111111111111.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig OPC_UA_Secure_Communication.unlockab_0_11111111111111.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (Deriv.sound sig s15 (.app "pair" [.pub "$MH", .app "pair" [.pub "$SH", .app "snd" [.app "snd" [.sent 42]]]]) _ (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig OPC_UA_Secure_Communication.inrMHSHsencseqmpadxmackEnc_0_111112111.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (TamarinDyLean.Replay.wf sig OPC_UA_Secure_Communication.ifxmacmacMHSHseqmpadkSign_0_1111121111.deep bs18 (by native_decide) (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (TamarinDyLean.Replay.wf sig OPC_UA_Secure_Communication.eventSeqRecvabseq_0_11111211111.deep bs19 (by native_decide) (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (TamarinDyLean.Replay.wf sig OPC_UA_Secure_Communication.eventRecvabm_0_111112111111.deep bs20 (by native_decide) (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (TamarinDyLean.Replay.wf sig OPC_UA_Secure_Communication.unlockba_0_1111121111111.deep bs21 (by native_decide) (by native_decide))

theorem reachable : s21.Reachable transition := r21

theorem linear : Linear TamarinDyLean.DFact s21 := linear_of_nodup s21 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s21).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s21 OPC_UA_Secure_Communication.Executable.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s21))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s21 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : OPC_UA_Secure_Communication.Executable := (semantics_iff OPC_UA_Secure_Communication.Executable.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s21, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s21) (by native_decide)⟩
end OPC_UA_Secure_Communication.Replay
