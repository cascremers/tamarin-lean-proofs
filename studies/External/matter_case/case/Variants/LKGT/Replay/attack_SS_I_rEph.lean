-- The replay of Tamarin's trace for lemma `attack_SS_I_rEph` of `corpus-large/matter-case/case+LKGT.spthy` (spthy2lean replay,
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
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"NOsK", .fresh⟩, .fresh 8), (⟨"fid", .fresh⟩, .fresh 1), (⟨"nid", .fresh⟩, .fresh 7), (⟨"rootSk", .msg⟩, .fresh 0)]
def i2 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [5])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"NOsK", .fresh⟩, .fresh 14), (⟨"fid", .fresh⟩, .fresh 1), (⟨"nid", .fresh⟩, .fresh 13), (⟨"rootSk", .msg⟩, .fresh 0)]
def i3 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [5])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"fid", .fresh⟩, .fresh 1), (⟨"iEphsK", .fresh⟩, .fresh 19), (⟨"iRand", .fresh⟩, .fresh 20), (⟨"iSid", .fresh⟩, .fresh 21), (⟨"iNOsK", .msg⟩, .fresh 8), (⟨"iNid", .msg⟩, .fresh 7), (⟨"ipk", .msg⟩, .fresh 2), (⟨"nocI", .msg⟩, .app "pair" [.app "pair" [.fresh 7, .app "pair" [.fresh 1, .app "pk" [.fresh 8]]], .app "sign" [.app "pair" [.fresh 7, .app "pair" [.fresh 1, .app "pk" [.fresh 8]]], .fresh 0]]), (⟨"rNid", .msg⟩, .fresh 13), (⟨"rootPk", .msg⟩, .app "pk" [.fresh 0])]
def i4 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [10, 17, 4])⟩
def s4 : ExecTrace := runStep transition s3 i4
def i5 : transition.Input := ⟨.isend, (.app "pair" [.pub "Sigma1", .app "pair" [.fresh 20, .app "pair" [.fresh 21, .app "pair" [.app "hmac" [.fresh 2, .app "pair" [.fresh 20, .app "pair" [.app "pk" [.fresh 0], .app "pair" [.fresh 1, .fresh 13]]]], .app "pair" [.app "exp" [.pub "g", .fresh 19], .pub "noResumption"]]]]] : GTerm).eval sig⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"fid", .fresh⟩, .fresh 1), (⟨"rEphsK", .fresh⟩, .fresh 28), (⟨"rRand", .fresh⟩, .fresh 29), (⟨"rSid", .fresh⟩, .fresh 30), (⟨"resId", .fresh⟩, .fresh 31), (⟨"iEphpK", .msg⟩, .app "exp" [.pub "g", .fresh 19]), (⟨"iRand", .msg⟩, .fresh 20), (⟨"iSid", .msg⟩, .fresh 21), (⟨"ipk", .msg⟩, .fresh 2), (⟨"nocR", .msg⟩, .app "pair" [.app "pair" [.fresh 13, .app "pair" [.fresh 1, .app "pk" [.fresh 14]]], .app "sign" [.app "pair" [.fresh 13, .app "pair" [.fresh 1, .app "pk" [.fresh 14]]], .fresh 0]]), (⟨"rNOsK", .msg⟩, .fresh 14), (⟨"rNid", .msg⟩, .fresh 13), (⟨"rootPk", .msg⟩, .app "pk" [.fresh 0])]
def i6 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [27, 16, 4])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"rEphsK", .fresh⟩, .fresh 28), (⟨"rEphpK", .msg⟩, .app "exp" [.pub "g", .fresh 28]), (⟨"rNid", .msg⟩, .fresh 13)]
def i7 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [34])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"rEphsK", .fresh⟩, .fresh 28), (⟨"rEphpK", .msg⟩, .app "exp" [.pub "g", .fresh 28]), (⟨"rNid", .msg⟩, .fresh 13)]
def i8 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [34])⟩
def s8 : ExecTrace := runStep transition s7 i8
def i9 : transition.Input := ⟨.isend, (.app "exp" [.pub "g", .app "mult" [.fresh 19, .fresh 28]] : GTerm).eval sig⟩
def s9 : ExecTrace := runStep transition s8 i9
def i10 : transition.Input := ⟨.isend, (.app "pair" [.pub "Sigma2", .app "pair" [.fresh 29, .app "pair" [.pub "?rSid", .app "pair" [.app "exp" [.pub "g", .fresh 28], .app "aead_enc" [.app "kdf" [.app "exp" [.pub "g", .app "mult" [.fresh 19, .fresh 28]], .app "pair" [.fresh 2, .app "pair" [.fresh 29, .app "pair" [.app "exp" [.pub "g", .fresh 28], .app "h" [.app "pair" [.pub "Sigma1", .app "pair" [.fresh 20, .app "pair" [.fresh 21, .app "pair" [.app "hmac" [.fresh 2, .app "pair" [.fresh 20, .app "pair" [.app "pk" [.fresh 0], .app "pair" [.fresh 1, .fresh 13]]]], .app "pair" [.app "exp" [.pub "g", .fresh 19], .pub "noResumption"]]]]]]]]], .pub "Sigma2"], .app "pair" [.app "pair" [.app "pair" [.fresh 13, .app "pair" [.fresh 1, .app "pk" [.fresh 14]]], .app "sign" [.app "pair" [.fresh 13, .app "pair" [.fresh 1, .app "pk" [.fresh 14]]], .fresh 0]], .app "pair" [.app "sign" [.app "pair" [.app "pair" [.app "pair" [.fresh 13, .app "pair" [.fresh 1, .app "pk" [.fresh 14]]], .app "sign" [.app "pair" [.fresh 13, .app "pair" [.fresh 1, .app "pk" [.fresh 14]]], .fresh 0]], .app "pair" [.app "exp" [.pub "g", .fresh 28], .app "exp" [.pub "g", .fresh 19]]], .fresh 14], .fresh 31]], .pub "empty", .pub "NCASE_Sigma2N"]]]]] : GTerm).eval sig⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"fid", .fresh⟩, .fresh 1), (⟨"iEphsK", .fresh⟩, .fresh 19), (⟨"Msg1", .msg⟩, .app "pair" [.pub "Sigma1", .app "pair" [.fresh 20, .app "pair" [.fresh 21, .app "pair" [.app "hmac" [.fresh 2, .app "pair" [.fresh 20, .app "pair" [.app "pk" [.fresh 0], .app "pair" [.fresh 1, .fresh 13]]]], .app "pair" [.app "exp" [.pub "g", .fresh 19], .pub "noResumption"]]]]]), (⟨"certSigR", .msg⟩, .app "sign" [.app "pair" [.fresh 13, .app "pair" [.fresh 1, .app "pk" [.fresh 14]]], .fresh 0]), (⟨"iNOsK", .msg⟩, .fresh 8), (⟨"iNid", .msg⟩, .fresh 7), (⟨"ipk", .msg⟩, .fresh 2), (⟨"nocI", .msg⟩, .app "pair" [.app "pair" [.fresh 7, .app "pair" [.fresh 1, .app "pk" [.fresh 8]]], .app "sign" [.app "pair" [.fresh 7, .app "pair" [.fresh 1, .app "pk" [.fresh 8]]], .fresh 0]]), (⟨"pkR", .msg⟩, .app "pk" [.fresh 14]), (⟨"rEphpK", .msg⟩, .app "exp" [.pub "g", .fresh 28]), (⟨"rNid", .msg⟩, .fresh 13), (⟨"rRand", .msg⟩, .fresh 29), (⟨"rSid", .msg⟩, .pub "?rSid"), (⟨"resId", .msg⟩, .fresh 31), (⟨"rootPk", .msg⟩, .app "pk" [.fresh 0]), (⟨"sig2", .msg⟩, .app "sign" [.app "pair" [.app "pair" [.app "pair" [.fresh 13, .app "pair" [.fresh 1, .app "pk" [.fresh 14]]], .app "sign" [.app "pair" [.fresh 13, .app "pair" [.fresh 1, .app "pk" [.fresh 14]]], .fresh 0]], .app "pair" [.app "exp" [.pub "g", .fresh 28], .app "exp" [.pub "g", .fresh 19]]], .fresh 14])]
def i11 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [23, 43, 10, 4])⟩
def s11 : ExecTrace := runStep transition s10 i11

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig MatterCASE.Fabric_Setup.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig MatterCASE.Node_Commission.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig MatterCASE.Node_Commission.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig MatterCASE.I_Sigma1.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (Deriv.sound sig s4 (.app "pair" [.pub "Sigma1", .app "pair" [.app "fst" [.app "snd" [.sent 25]], .app "pair" [.app "fst" [.app "snd" [.app "snd" [.sent 25]]], .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.sent 25]]]], .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 25]]]]], .pub "noResumption"]]]]]) _ (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig MatterCASE.R_Sigma2.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig MatterCASE.rEphsk_Leak.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig MatterCASE.rEphsk_Leak.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (Deriv.sound sig s8 (.app "exp" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 25]]]]], .sent 39]) _ (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (Deriv.sound sig s9 (.app "pair" [.pub "Sigma2", .app "pair" [.app "fst" [.app "snd" [.sent 35]], .app "pair" [.pub "?rSid", .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.sent 35]]]], .app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 35]]]]]]]]) _ (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig MatterCASE.I_Sigma3.deep bs11 (by native_decide) (by native_decide))

theorem reachable : s11.Reachable transition := r11

theorem linear : Linear TamarinDyLean.DFact s11 := linear_of_nodup s11 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s11).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s11 MatterCASE.attack_SS_I_rEph.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s11))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s11 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : MatterCASE.attack_SS_I_rEph := (semantics_iff MatterCASE.attack_SS_I_rEph.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s11, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s11) (by native_decide)⟩
end MatterCASE.Replay
