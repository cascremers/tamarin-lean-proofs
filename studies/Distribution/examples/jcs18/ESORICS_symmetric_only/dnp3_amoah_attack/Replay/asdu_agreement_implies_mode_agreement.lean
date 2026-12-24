-- The replay of Tamarin's trace for lemma `asdu_agreement_implies_mode_agreement` of `examples/jcs18/ESORICS-symmetric-only/dnp3-amoah-attack.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.jcs18.ESORICS_symmetric_only.dnp3_amoah_attack.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.jcs18.ESORICS_symmetric_only.dnp3_amoah_attack.ReplayModel

set_option tamarin.corpusLemmas true

namespace DNP3_incorrect.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def i1 : transition.Input := ⟨.isend, (.pub "$USR" : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"AK", .fresh⟩, .fresh 2)]
def i2 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"AK", .fresh⟩, .fresh 2), (⟨"UK", .fresh⟩, .fresh 5), (⟨"linkid", .fresh⟩, .fresh 12), (⟨"oid", .fresh⟩, .fresh 7), (⟨"os", .fresh⟩, .fresh 11), (⟨"ou", .fresh⟩, .fresh 9), (⟨"uid", .fresh⟩, .fresh 6), (⟨"us", .fresh⟩, .fresh 10), (⟨"uu", .fresh⟩, .fresh 8), (⟨"OUTSTATION", .pub⟩, .pub "$OSID"), (⟨"USR", .pub⟩, .pub "$USR")]
def i3 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [4])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 7), (⟨"val", .msg⟩, .pub "0")]
def i4 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [24])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"CD_j", .fresh⟩, .fresh 30), (⟨"linkid", .fresh⟩, .fresh 12), (⟨"oid", .fresh⟩, .fresh 7), (⟨"os", .fresh⟩, .fresh 11), (⟨"ou", .fresh⟩, .fresh 9), (⟨"AK", .msg⟩, .fresh 2), (⟨"CDSK", .msg⟩, .pub "undefined"), (⟨"KSQ", .msg⟩, .pub "0"), (⟨"MDSK", .msg⟩, .pub "undefined"), (⟨"cCSQ", .msg⟩, .pub "0"), (⟨"cChal", .msg⟩, .pub "none"), (⟨"keystatus", .msg⟩, .pub "NOT_INIT"), (⟨"lastkeystatus", .msg⟩, .pub "none"), (⟨"mCSQ", .msg⟩, .pub "0"), (⟨"mChal", .msg⟩, .pub "none"), (⟨"OSID", .pub⟩, .pub "$OSID"), (⟨"USR", .pub⟩, .pub "$USR")]
def i5 : transition.Input := ⟨.rule ⟨15, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [15, 22, 17, 21, 1])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 6), (⟨"val", .msg⟩, .pub "0")]
def i6 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [23])⟩
def s6 : ExecTrace := runStep transition s5 i6
def i7 : transition.Input := ⟨.isend, (.app "pair" [.app "h" [.pub "0"], .app "pair" [.pub "$USR", .app "pair" [.pub "NOT_INIT", .fresh 30]]] : GTerm).eval sig⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 7), (⟨"val", .msg⟩, .app "h" [.pub "0"])]
def i8 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [27])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 7), (⟨"val", .msg⟩, .app "h" [.app "h" [.pub "0"]])]
def i9 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [42])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"linkid", .fresh⟩, .fresh 12), (⟨"uid", .fresh⟩, .fresh 6), (⟨"us", .fresh⟩, .fresh 10), (⟨"uu", .fresh⟩, .fresh 8), (⟨"AK", .msg⟩, .fresh 2), (⟨"anystate", .msg⟩, .pub "Init"), (⟨"cCS", .msg⟩, .app "pair" [.pub "0", .pub "none"]), (⟨"mCS", .msg⟩, .app "pair" [.pub "0", .pub "none"]), (⟨"OSID", .pub⟩, .pub "$OSID"), (⟨"USR", .pub⟩, .pub "$USR")]
def i10 : transition.Input := ⟨.rule ⟨14, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [14, 16])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"CDSK", .fresh⟩, .fresh 52), (⟨"MDSK", .fresh⟩, .fresh 53), (⟨"linkid", .fresh⟩, .fresh 12), (⟨"newus", .fresh⟩, .fresh 54), (⟨"uid", .fresh⟩, .fresh 6), (⟨"us", .fresh⟩, .fresh 10), (⟨"uu", .fresh⟩, .fresh 8), (⟨"AK", .msg⟩, .fresh 2), (⟨"CD_j", .msg⟩, .fresh 30), (⟨"KSQ", .msg⟩, .app "h" [.pub "0"]), (⟨"UK", .msg⟩, .fresh 5), (⟨"cCS", .msg⟩, .app "pair" [.pub "0", .pub "none"]), (⟨"keystatus", .msg⟩, .pub "NOT_INIT"), (⟨"mCS", .msg⟩, .app "pair" [.pub "0", .pub "none"]), (⟨"OSID", .pub⟩, .pub "$OSID"), (⟨"USR", .pub⟩, .pub "$USR")]
def i11 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [50, 16, 18, 40])⟩
def s11 : ExecTrace := runStep transition s10 i11
def i12 : transition.Input := ⟨.isend, (.app "pair" [.app "h" [.pub "0"], .app "pair" [.pub "$USR", .app "senc" [.app "pair" [.fresh 52, .app "pair" [.fresh 53, .app "pair" [.app "h" [.pub "0"], .app "pair" [.pub "$USR", .app "pair" [.pub "NOT_INIT", .fresh 30]]]]], .fresh 5]]] : GTerm).eval sig⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"CD_j_plus_1", .fresh⟩, .fresh 63), (⟨"linkid", .fresh⟩, .fresh 12), (⟨"newos", .fresh⟩, .fresh 64), (⟨"oid", .fresh⟩, .fresh 7), (⟨"os", .fresh⟩, .fresh 11), (⟨"ou", .fresh⟩, .fresh 9), (⟨"AK", .msg⟩, .fresh 2), (⟨"CDSK", .msg⟩, .fresh 52), (⟨"CD_j", .msg⟩, .fresh 30), (⟨"KSQ", .msg⟩, .app "h" [.pub "0"]), (⟨"MDSK", .msg⟩, .fresh 53), (⟨"UK", .msg⟩, .fresh 5), (⟨"cCSQ", .msg⟩, .pub "0"), (⟨"cChal", .msg⟩, .pub "none"), (⟨"keystatus", .msg⟩, .pub "NOT_INIT"), (⟨"mCSQ", .msg⟩, .pub "0"), (⟨"mChal", .msg⟩, .pub "none"), (⟨"OSID", .pub⟩, .pub "$OSID"), (⟨"USR", .pub⟩, .pub "$USR")]
def i13 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [32, 28, 33, 17, 19, 62])⟩
def s13 : ExecTrace := runStep transition s12 i13
def i14 : transition.Input := ⟨.isend, (.app "pair" [.pub "?KSQ", .app "pair" [.pub "$USR", .app "pair" [.pub "OK", .app "pair" [.pub "?CD_j_plus_1.1", .app "hmac" [.app "pair" [.app "h" [.pub "0"], .app "pair" [.pub "$USR", .app "senc" [.app "pair" [.fresh 52, .app "pair" [.fresh 53, .app "pair" [.app "h" [.pub "0"], .app "pair" [.pub "$USR", .app "pair" [.pub "NOT_INIT", .fresh 30]]]]], .fresh 5]]], .fresh 53]]]]] : GTerm).eval sig⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"cid", .fresh⟩, .fresh 72), (⟨"linkid", .fresh⟩, .fresh 12), (⟨"uid", .fresh⟩, .fresh 6), (⟨"us", .fresh⟩, .fresh 54), (⟨"uu", .fresh⟩, .fresh 8), (⟨"AK", .msg⟩, .fresh 2), (⟨"CDSK", .msg⟩, .fresh 52), (⟨"CD_j_plus_1", .msg⟩, .pub "?CD_j_plus_1.1"), (⟨"KSQ", .msg⟩, .pub "?KSQ"), (⟨"MDSK", .msg⟩, .fresh 53), (⟨"SKCM_j", .msg⟩, .app "pair" [.app "h" [.pub "0"], .app "pair" [.pub "$USR", .app "senc" [.app "pair" [.fresh 52, .app "pair" [.fresh 53, .app "pair" [.app "h" [.pub "0"], .app "pair" [.pub "$USR", .app "pair" [.pub "NOT_INIT", .fresh 30]]]]], .fresh 5]]]), (⟨"cCSQ", .msg⟩, .pub "0"), (⟨"cChal", .msg⟩, .pub "none"), (⟨"mCSQ", .msg⟩, .pub "0"), (⟨"OSID", .pub⟩, .pub "$OSID"), (⟨"USR", .pub⟩, .pub "$USR")]
def i15 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [56, 37, 16, 71])⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"CD", .fresh⟩, .fresh 75), (⟨"linkid", .fresh⟩, .fresh 12), (⟨"oid", .fresh⟩, .fresh 7), (⟨"os", .fresh⟩, .fresh 64), (⟨"ou", .fresh⟩, .fresh 9), (⟨"AK", .msg⟩, .fresh 2), (⟨"KSQ", .msg⟩, .app "h" [.app "h" [.pub "0"]]), (⟨"cCSQ", .msg⟩, .app "h" [.pub "0"]), (⟨"cChal", .msg⟩, .pub "none"), (⟨"mCS", .msg⟩, .app "pair" [.app "h" [.pub "0"], .pub "none"]), (⟨"OSID", .pub⟩, .pub "$OSID"), (⟨"USR", .pub⟩, .pub "$USR")]
def i16 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [66, 43, 17])⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"oid", .fresh⟩, .fresh 7), (⟨"os", .fresh⟩, .fresh 64), (⟨"ou", .fresh⟩, .fresh 9), (⟨"KSQ", .msg⟩, .app "h" [.app "h" [.pub "0"]]), (⟨"cCS", .msg⟩, .app "pair" [.app "h" [.pub "0"], .pub "none"]), (⟨"mCS", .msg⟩, .app "pair" [.app "h" [.pub "0"], .pub "none"]), (⟨"newChal", .msg⟩, .app "pair" [.app "h" [.app "h" [.pub "0"]], .app "pair" [.app "h" [.app "h" [.pub "0"]], .app "pair" [.pub "$USR", .fresh 75]]])]
def i17 : transition.Input := ⟨.rule ⟨21, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [77, 78])⟩
def s17 : ExecTrace := runStep transition s16 i17
def i18 : transition.Input := ⟨.isend, (.app "pair" [.app "h" [.app "h" [.pub "0"]], .app "pair" [.pub "$USR", .fresh 75]] : GTerm).eval sig⟩
def s18 : ExecTrace := runStep transition s17 i18
def bs19 : TamarinDyLean.Replay.Bindings := [(⟨"cinvar", .fresh⟩, .fresh 85), (⟨"linkid", .fresh⟩, .fresh 12), (⟨"uid", .fresh⟩, .fresh 6), (⟨"us", .fresh⟩, .fresh 54), (⟨"uu", .fresh⟩, .fresh 8), (⟨"AK", .msg⟩, .fresh 2), (⟨"CD", .msg⟩, .fresh 75), (⟨"CDSK", .msg⟩, .fresh 52), (⟨"CSQ", .msg⟩, .app "h" [.app "h" [.pub "0"]]), (⟨"MDSK", .msg⟩, .fresh 53), (⟨"cCS", .msg⟩, .app "pair" [.app "h" [.pub "0"], .pub "none"]), (⟨"mCS", .msg⟩, .app "pair" [.app "h" [.pub "0"], .pub "none"]), (⟨"ASDU", .pub⟩, .pub "$ASDU"), (⟨"OSID", .pub⟩, .pub "$OSID"), (⟨"USR", .pub⟩, .pub "$USR")]
def i19 : transition.Input := ⟨.rule ⟨16, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs19, [74, 16, 57, 84])⟩
def s19 : ExecTrace := runStep transition s18 i19
def i20 : transition.Input := ⟨.isend, (.app "pair" [.app "h" [.app "h" [.pub "0"]], .app "pair" [.pub "$USR", .app "hmac" [.app "pair" [.app "h" [.app "h" [.pub "0"]], .app "pair" [.app "pair" [.app "h" [.app "h" [.pub "0"]], .app "pair" [.pub "$USR", .fresh 75]], .pub "$ASDU"]], .fresh 52]]] : GTerm).eval sig⟩
def s20 : ExecTrace := runStep transition s19 i20
def bs21 : TamarinDyLean.Replay.Bindings := [(⟨"linkid", .fresh⟩, .fresh 12), (⟨"oid", .fresh⟩, .fresh 7), (⟨"os", .fresh⟩, .fresh 64), (⟨"ou", .fresh⟩, .fresh 9), (⟨"AC", .msg⟩, .app "pair" [.app "h" [.app "h" [.pub "0"]], .app "pair" [.pub "$USR", .fresh 75]]), (⟨"AK", .msg⟩, .fresh 2), (⟨"CDSK", .msg⟩, .fresh 52), (⟨"CSQ", .msg⟩, .app "h" [.app "h" [.pub "0"]]), (⟨"KSQ", .msg⟩, .app "h" [.app "h" [.pub "0"]]), (⟨"MDSK", .msg⟩, .fresh 53), (⟨"mCS", .msg⟩, .app "pair" [.app "h" [.pub "0"], .pub "none"]), (⟨"uCSQ", .msg⟩, .app "h" [.app "h" [.pub "0"]]), (⟨"ASDU", .pub⟩, .pub "$ASDU"), (⟨"OSID", .pub⟩, .pub "$OSID"), (⟨"USR", .pub⟩, .pub "$USR")]
def i21 : transition.Input := ⟨.rule ⟨19, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs21, [82, 47, 68, 17, 79, 91])⟩
def s21 : ExecTrace := runStep transition s20 i21

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.pub "$USR") _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig DNP3_incorrect.Authority_Key.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig DNP3_incorrect.Initial_key_pre_distribution.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig DNP3_incorrect.CountUp.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig DNP3_incorrect.S2_SKS_session_key_status.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig DNP3_incorrect.CountUp.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (Deriv.sound sig s6 (.app "pair" [.app "h" [.pub "0"], .app "pair" [.pub "$USR", .app "pair" [.pub "NOT_INIT", .app "snd" [.app "snd" [.app "snd" [.sent 34]]]]]]) _ (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig DNP3_incorrect.CountUp.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig DNP3_incorrect.CountUp.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig DNP3_incorrect.S1_SKSR_session_key_status_request.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig DNP3_incorrect.S3_SKC_session_key_change.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (Deriv.sound sig s11 (.app "pair" [.app "h" [.pub "0"], .app "pair" [.pub "$USR", .app "snd" [.app "snd" [.sent 60]]]]) _ (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig DNP3_incorrect.S4_SKS_session_key_status.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (Deriv.sound sig s13 (.app "pair" [.pub "?KSQ", .app "pair" [.pub "$USR", .app "pair" [.pub "OK", .app "pair" [.pub "?CD_j_plus_1.1", .app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 69]]]]]]]]) _ (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig DNP3_incorrect.S5_receive_SKS_confirmation.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig DNP3_incorrect.A2_C_AC_Authentication_Challenge.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig DNP3_incorrect.A_OutstationWaitForReply_TimeoutorError.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (Deriv.sound sig s17 (.app "pair" [.app "h" [.app "h" [.pub "0"]], .app "pair" [.pub "$USR", .app "snd" [.app "snd" [.sent 80]]]]) _ (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (TamarinDyLean.Replay.wf sig DNP3_incorrect.A3_C_AR_Authentication_Reply.deep bs19 (by native_decide) (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (Deriv.sound sig s19 (.app "pair" [.app "h" [.app "h" [.pub "0"]], .app "pair" [.pub "$USR", .app "snd" [.app "snd" [.sent 89]]]]) _ (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (TamarinDyLean.Replay.wf sig DNP3_incorrect.A4_idle_receive_C_AC_aggressive.deep bs21 (by native_decide) (by native_decide))

theorem reachable : s21.Reachable transition := r21

theorem linear : Linear TamarinDyLean.DFact s21 := linear_of_nodup s21 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s21).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s21 DNP3_incorrect.asdu_agreement_implies_mode_agreement.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s21))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s21 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem refutation : ¬ DNP3_incorrect.asdu_agreement_implies_mode_agreement := fun h => TamarinDyLean.ev_false (actionAt_iff s21) (by native_decide) (((semantics_iff DNP3_incorrect.asdu_agreement_implies_mode_agreement.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s21 reachable linear restrictions_hold)
end DNP3_incorrect.Replay
