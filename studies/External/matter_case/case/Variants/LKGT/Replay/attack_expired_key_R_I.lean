-- The replay of Tamarin's trace for lemma `attack_expired_key_R_I` of `corpus-large/matter-case/case+LKGT.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `External.matter_case.case.Variants.LKGT.ReplayModel`. Regenerate instead of editing.
import External.matter_case.case.Variants.LKGT.ReplayModel

set_option tamarin.corpusLemmas true
set_option tamarin.flags "LKGT"

namespace MatterCASE.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"fid", .fresh⟩, .fresh 1), (⟨"ipk", .fresh⟩, .fresh 2), (⟨"rootSk", .fresh⟩, .fresh 0)]
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"fid", .msg⟩, .fresh 1), (⟨"ipk", .msg⟩, .fresh 2), (⟨"rootPk", .msg⟩, .app "pk" [.fresh 0])]
def i2 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [4])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"NOsK", .fresh⟩, .fresh 10), (⟨"fid", .fresh⟩, .fresh 1), (⟨"nid", .fresh⟩, .fresh 9), (⟨"rootSk", .msg⟩, .fresh 0)]
def i3 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [5])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"fid", .msg⟩, .fresh 1), (⟨"ipk", .msg⟩, .fresh 2), (⟨"rootPk", .msg⟩, .app "pk" [.fresh 0])]
def i4 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [4])⟩
def s4 : ExecTrace := runStep transition s3 i4
def i5 : transition.Input := ⟨.isend, (.app "pair" [.pub "Sigma1", .app "pair" [.pub "?iRand", .app "pair" [.pub "?iSid", .app "pair" [.app "hmac" [.fresh 2, .app "pair" [.pub "?iRand", .app "pair" [.app "pk" [.fresh 0], .app "pair" [.fresh 1, .fresh 9]]]], .app "pair" [.pub "g", .pub "noResumption"]]]]] : GTerm).eval sig⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"fid", .fresh⟩, .fresh 1), (⟨"rEphsK", .fresh⟩, .fresh 19), (⟨"rRand", .fresh⟩, .fresh 20), (⟨"rSid", .fresh⟩, .fresh 21), (⟨"resId", .fresh⟩, .fresh 22), (⟨"iEphpK", .msg⟩, .pub "g"), (⟨"iRand", .msg⟩, .pub "?iRand"), (⟨"iSid", .msg⟩, .pub "?iSid"), (⟨"ipk", .msg⟩, .fresh 2), (⟨"nocR", .msg⟩, .app "pair" [.app "pair" [.fresh 9, .app "pair" [.fresh 1, .app "pk" [.fresh 10]]], .app "sign" [.app "pair" [.fresh 9, .app "pair" [.fresh 1, .app "pk" [.fresh 10]]], .fresh 0]]), (⟨"rNOsK", .msg⟩, .fresh 10), (⟨"rNid", .msg⟩, .fresh 9), (⟨"rootPk", .msg⟩, .app "pk" [.fresh 0])]
def i6 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [18, 12, 4])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"NOsK", .fresh⟩, .fresh 28), (⟨"fid", .fresh⟩, .fresh 1), (⟨"nid", .fresh⟩, .fresh 27), (⟨"rootSk", .msg⟩, .fresh 0)]
def i7 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [5])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"NOsK", .msg⟩, .fresh 28), (⟨"fid", .msg⟩, .fresh 1), (⟨"nid", .msg⟩, .fresh 27), (⟨"noc", .msg⟩, .app "pair" [.app "pair" [.fresh 27, .app "pair" [.fresh 1, .app "pk" [.fresh 28]]], .app "sign" [.app "pair" [.fresh 27, .app "pair" [.fresh 1, .app "pk" [.fresh 28]]], .fresh 0]])]
def i8 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [30])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"NOsK", .msg⟩, .fresh 28), (⟨"fid", .msg⟩, .fresh 1), (⟨"nid", .msg⟩, .fresh 27), (⟨"noc", .msg⟩, .app "pair" [.app "pair" [.fresh 27, .app "pair" [.fresh 1, .app "pk" [.fresh 28]]], .app "sign" [.app "pair" [.fresh 27, .app "pair" [.fresh 1, .app "pk" [.fresh 28]]], .fresh 0]])]
def i9 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [30])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"NOsK", .msg⟩, .fresh 28), (⟨"fid", .msg⟩, .fresh 1), (⟨"nid", .msg⟩, .fresh 27), (⟨"noc", .msg⟩, .app "pair" [.app "pair" [.fresh 27, .app "pair" [.fresh 1, .app "pk" [.fresh 28]]], .app "sign" [.app "pair" [.fresh 27, .app "pair" [.fresh 1, .app "pk" [.fresh 28]]], .fresh 0]])]
def i10 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [30])⟩
def s10 : ExecTrace := runStep transition s9 i10
def i11 : transition.Input := ⟨.isend, (.app "pair" [.pub "Sigma3", .app "aead_enc" [.app "kdf" [.app "exp" [.pub "g", .fresh 19], .app "pair" [.fresh 2, .app "h" [.app "pair" [.app "pair" [.pub "Sigma1", .app "pair" [.pub "?iRand", .app "pair" [.pub "?iSid", .app "pair" [.app "hmac" [.fresh 2, .app "pair" [.pub "?iRand", .app "pair" [.app "pk" [.fresh 0], .app "pair" [.fresh 1, .fresh 9]]]], .app "pair" [.pub "g", .pub "noResumption"]]]]], .app "pair" [.pub "Sigma2", .app "pair" [.fresh 20, .app "pair" [.fresh 21, .app "pair" [.app "exp" [.pub "g", .fresh 19], .app "aead_enc" [.app "kdf" [.app "exp" [.pub "g", .fresh 19], .app "pair" [.fresh 2, .app "pair" [.fresh 20, .app "pair" [.app "exp" [.pub "g", .fresh 19], .app "h" [.app "pair" [.pub "Sigma1", .app "pair" [.pub "?iRand", .app "pair" [.pub "?iSid", .app "pair" [.app "hmac" [.fresh 2, .app "pair" [.pub "?iRand", .app "pair" [.app "pk" [.fresh 0], .app "pair" [.fresh 1, .fresh 9]]]], .app "pair" [.pub "g", .pub "noResumption"]]]]]]]]], .pub "Sigma2"], .app "pair" [.app "pair" [.app "pair" [.fresh 9, .app "pair" [.fresh 1, .app "pk" [.fresh 10]]], .app "sign" [.app "pair" [.fresh 9, .app "pair" [.fresh 1, .app "pk" [.fresh 10]]], .fresh 0]], .app "pair" [.app "sign" [.app "pair" [.app "pair" [.app "pair" [.fresh 9, .app "pair" [.fresh 1, .app "pk" [.fresh 10]]], .app "sign" [.app "pair" [.fresh 9, .app "pair" [.fresh 1, .app "pk" [.fresh 10]]], .fresh 0]], .app "pair" [.app "exp" [.pub "g", .fresh 19], .pub "g"]], .fresh 10], .fresh 22]], .pub "empty", .pub "NCASE_Sigma2N"]]]]]]]], .pub "Sigma3"], .app "pair" [.app "pair" [.app "pair" [.fresh 27, .app "pair" [.fresh 1, .app "pk" [.fresh 28]]], .app "sign" [.app "pair" [.fresh 27, .app "pair" [.fresh 1, .app "pk" [.fresh 28]]], .fresh 0]], .app "sign" [.app "pair" [.app "pair" [.app "pair" [.fresh 27, .app "pair" [.fresh 1, .app "pk" [.fresh 28]]], .app "sign" [.app "pair" [.fresh 27, .app "pair" [.fresh 1, .app "pk" [.fresh 28]]], .fresh 0]], .app "pair" [.pub "g", .app "exp" [.pub "g", .fresh 19]]], .fresh 28]], .pub "empty", .pub "NCASE_Sigma3N"]] : GTerm).eval sig⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"fid", .fresh⟩, .fresh 1), (⟨"rEphsK", .fresh⟩, .fresh 19), (⟨"resId", .fresh⟩, .fresh 22), (⟨"Msg1", .msg⟩, .app "pair" [.pub "Sigma1", .app "pair" [.pub "?iRand", .app "pair" [.pub "?iSid", .app "pair" [.app "hmac" [.fresh 2, .app "pair" [.pub "?iRand", .app "pair" [.app "pk" [.fresh 0], .app "pair" [.fresh 1, .fresh 9]]]], .app "pair" [.pub "g", .pub "noResumption"]]]]]), (⟨"Msg2", .msg⟩, .app "pair" [.pub "Sigma2", .app "pair" [.fresh 20, .app "pair" [.fresh 21, .app "pair" [.app "exp" [.pub "g", .fresh 19], .app "aead_enc" [.app "kdf" [.app "exp" [.pub "g", .fresh 19], .app "pair" [.fresh 2, .app "pair" [.fresh 20, .app "pair" [.app "exp" [.pub "g", .fresh 19], .app "h" [.app "pair" [.pub "Sigma1", .app "pair" [.pub "?iRand", .app "pair" [.pub "?iSid", .app "pair" [.app "hmac" [.fresh 2, .app "pair" [.pub "?iRand", .app "pair" [.app "pk" [.fresh 0], .app "pair" [.fresh 1, .fresh 9]]]], .app "pair" [.pub "g", .pub "noResumption"]]]]]]]]], .pub "Sigma2"], .app "pair" [.app "pair" [.app "pair" [.fresh 9, .app "pair" [.fresh 1, .app "pk" [.fresh 10]]], .app "sign" [.app "pair" [.fresh 9, .app "pair" [.fresh 1, .app "pk" [.fresh 10]]], .fresh 0]], .app "pair" [.app "sign" [.app "pair" [.app "pair" [.app "pair" [.fresh 9, .app "pair" [.fresh 1, .app "pk" [.fresh 10]]], .app "sign" [.app "pair" [.fresh 9, .app "pair" [.fresh 1, .app "pk" [.fresh 10]]], .fresh 0]], .app "pair" [.app "exp" [.pub "g", .fresh 19], .pub "g"]], .fresh 10], .fresh 22]], .pub "empty", .pub "NCASE_Sigma2N"]]]]]), (⟨"certSigI", .msg⟩, .app "sign" [.app "pair" [.fresh 27, .app "pair" [.fresh 1, .app "pk" [.fresh 28]]], .fresh 0]), (⟨"iEphpK", .msg⟩, .pub "g"), (⟨"iNid", .msg⟩, .fresh 27), (⟨"ipk", .msg⟩, .fresh 2), (⟨"pkI", .msg⟩, .app "pk" [.fresh 28]), (⟨"rNid", .msg⟩, .fresh 9), (⟨"rootPk", .msg⟩, .app "pk" [.fresh 0]), (⟨"s2k", .msg⟩, .app "kdf" [.app "exp" [.pub "g", .fresh 19], .app "pair" [.fresh 2, .app "pair" [.fresh 20, .app "pair" [.app "exp" [.pub "g", .fresh 19], .app "h" [.app "pair" [.pub "Sigma1", .app "pair" [.pub "?iRand", .app "pair" [.pub "?iSid", .app "pair" [.app "hmac" [.fresh 2, .app "pair" [.pub "?iRand", .app "pair" [.app "pk" [.fresh 0], .app "pair" [.fresh 1, .fresh 9]]]], .app "pair" [.pub "g", .pub "noResumption"]]]]]]]]], .pub "Sigma2"]), (⟨"sig3", .msg⟩, .app "sign" [.app "pair" [.app "pair" [.app "pair" [.fresh 27, .app "pair" [.fresh 1, .app "pk" [.fresh 28]]], .app "sign" [.app "pair" [.fresh 27, .app "pair" [.fresh 1, .app "pk" [.fresh 28]]], .fresh 0]], .app "pair" [.pub "g", .app "exp" [.pub "g", .fresh 19]]], .fresh 28])]
def i12 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [24, 39, 4])⟩
def s12 : ExecTrace := runStep transition s11 i12

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig MatterCASE.Fabric_Setup.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig MatterCASE.IPK_Leak.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig MatterCASE.Node_Commission.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig MatterCASE.IPK_Leak.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (Deriv.sound sig s4 (.app "pair" [.pub "Sigma1", .app "pair" [.pub "?iRand", .app "pair" [.pub "?iSid", .app "pair" [.app "hmac" [.sent 16, .app "pair" [.pub "?iRand", .app "pair" [.app "snd" [.sent 6], .app "pair" [.app "fst" [.sent 6], .app "fst" [.app "fst" [.sent 14]]]]]], .app "pair" [.pub "g", .pub "noResumption"]]]]]) _ (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig MatterCASE.R_Sigma2.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig MatterCASE.Node_Commission.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig MatterCASE.Expire_NOC.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig MatterCASE.NOsK_Leak.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig MatterCASE.NOsK_Leak.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (Deriv.sound sig s10 (.app "pair" [.pub "Sigma3", .app "aead_enc" [.app "kdf" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.sent 26]]]], .app "pair" [.sent 16, .app "h" [.app "pair" [.app "pair" [.pub "Sigma1", .app "pair" [.pub "?iRand", .app "pair" [.pub "?iSid", .app "pair" [.app "hmac" [.sent 16, .app "pair" [.pub "?iRand", .app "pair" [.app "snd" [.sent 6], .app "pair" [.app "fst" [.sent 6], .app "fst" [.app "fst" [.sent 14]]]]]], .app "pair" [.pub "g", .pub "noResumption"]]]]], .app "pair" [.pub "Sigma2", .app "pair" [.app "fst" [.app "snd" [.sent 26]], .app "pair" [.app "fst" [.app "snd" [.app "snd" [.sent 26]]], .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.sent 26]]]], .app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 26]]]]]]]]]]], .pub "Sigma3"], .app "pair" [.app "pair" [.app "pair" [.app "fst" [.app "fst" [.sent 32]], .app "pair" [.app "fst" [.sent 6], .app "snd" [.app "snd" [.app "fst" [.sent 32]]]]], .app "snd" [.sent 32]], .app "sign" [.app "pair" [.app "pair" [.app "pair" [.app "fst" [.app "fst" [.sent 32]], .app "pair" [.app "fst" [.sent 6], .app "snd" [.app "snd" [.app "fst" [.sent 32]]]]], .app "snd" [.sent 32]], .app "pair" [.pub "g", .app "fst" [.app "snd" [.app "snd" [.app "snd" [.sent 26]]]]]], .sent 37]], .pub "empty", .pub "NCASE_Sigma3N"]]) _ (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig MatterCASE.R_Finish.deep bs12 (by native_decide) (by native_decide))

theorem reachable : s12.Reachable transition := r12

theorem linear : Linear TamarinDyLean.DFact s12 := linear_of_nodup s12 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s12).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s12 MatterCASE.attack_expired_key_R_I.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s12))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s12 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : MatterCASE.attack_expired_key_R_I := (semantics_iff MatterCASE.attack_expired_key_R_I.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s12, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s12) (by native_decide)⟩
end MatterCASE.Replay
