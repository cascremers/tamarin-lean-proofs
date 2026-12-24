-- The replay of Tamarin's trace for lemma `no_commit_after_peer_expiry_I` of `corpus-large/matter-case/case+LKGT.spthy` (spthy2lean replay,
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
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"NOsK", .msg⟩, .fresh 14), (⟨"fid", .msg⟩, .fresh 1), (⟨"nid", .msg⟩, .fresh 13), (⟨"noc", .msg⟩, .app "pair" [.app "pair" [.fresh 13, .app "pair" [.fresh 1, .app "pk" [.fresh 14]]], .app "sign" [.app "pair" [.fresh 13, .app "pair" [.fresh 1, .app "pk" [.fresh 14]]], .fresh 0]])]
def i4 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [16])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"fid", .fresh⟩, .fresh 1), (⟨"iEphsK", .fresh⟩, .fresh 20), (⟨"iRand", .fresh⟩, .fresh 21), (⟨"iSid", .fresh⟩, .fresh 22), (⟨"iNOsK", .msg⟩, .fresh 8), (⟨"iNid", .msg⟩, .fresh 7), (⟨"ipk", .msg⟩, .fresh 2), (⟨"nocI", .msg⟩, .app "pair" [.app "pair" [.fresh 7, .app "pair" [.fresh 1, .app "pk" [.fresh 8]]], .app "sign" [.app "pair" [.fresh 7, .app "pair" [.fresh 1, .app "pk" [.fresh 8]]], .fresh 0]]), (⟨"rNid", .msg⟩, .fresh 13), (⟨"rootPk", .msg⟩, .app "pk" [.fresh 0])]
def i5 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [10, 17, 4])⟩
def s5 : ExecTrace := runStep transition s4 i5
def i6 : transition.Input := ⟨.isend, (.app "pair" [.pub "Sigma1", .app "pair" [.fresh 21, .app "pair" [.fresh 22, .app "pair" [.app "hmac" [.fresh 2, .app "pair" [.fresh 21, .app "pair" [.app "pk" [.fresh 0], .app "pair" [.fresh 1, .fresh 13]]]], .app "pair" [.app "exp" [.pub "g", .fresh 20], .pub "noResumption"]]]]] : GTerm).eval sig⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"fid", .fresh⟩, .fresh 1), (⟨"rEphsK", .fresh⟩, .fresh 29), (⟨"rRand", .fresh⟩, .fresh 30), (⟨"rSid", .fresh⟩, .fresh 31), (⟨"resId", .fresh⟩, .fresh 32), (⟨"iEphpK", .msg⟩, .app "exp" [.pub "g", .fresh 20]), (⟨"iRand", .msg⟩, .fresh 21), (⟨"iSid", .msg⟩, .fresh 22), (⟨"ipk", .msg⟩, .fresh 2), (⟨"nocR", .msg⟩, .app "pair" [.app "pair" [.fresh 13, .app "pair" [.fresh 1, .app "pk" [.fresh 14]]], .app "sign" [.app "pair" [.fresh 13, .app "pair" [.fresh 1, .app "pk" [.fresh 14]]], .fresh 0]]), (⟨"rNOsK", .msg⟩, .fresh 14), (⟨"rNid", .msg⟩, .fresh 13), (⟨"rootPk", .msg⟩, .app "pk" [.fresh 0])]
def i7 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [28, 16, 4])⟩
def s7 : ExecTrace := runStep transition s6 i7
def i8 : transition.Input := ⟨.isend, (.app "pair" [.pub "Sigma2", .app "pair" [.fresh 30, .app "pair" [.pub "?rSid", .app "pair" [.app "exp" [.pub "g", .fresh 29], .app "aead_enc" [.app "kdf" [.app "exp" [.pub "g", .app "mult" [.fresh 20, .fresh 29]], .app "pair" [.fresh 2, .app "pair" [.fresh 30, .app "pair" [.app "exp" [.pub "g", .fresh 29], .app "h" [.app "pair" [.pub "Sigma1", .app "pair" [.fresh 21, .app "pair" [.fresh 22, .app "pair" [.app "hmac" [.fresh 2, .app "pair" [.fresh 21, .app "pair" [.app "pk" [.fresh 0], .app "pair" [.fresh 1, .fresh 13]]]], .app "pair" [.app "exp" [.pub "g", .fresh 20], .pub "noResumption"]]]]]]]]], .pub "Sigma2"], .app "pair" [.app "pair" [.app "pair" [.fresh 13, .app "pair" [.fresh 1, .app "pk" [.fresh 14]]], .app "sign" [.app "pair" [.fresh 13, .app "pair" [.fresh 1, .app "pk" [.fresh 14]]], .fresh 0]], .app "pair" [.app "sign" [.app "pair" [.app "pair" [.app "pair" [.fresh 13, .app "pair" [.fresh 1, .app "pk" [.fresh 14]]], .app "sign" [.app "pair" [.fresh 13, .app "pair" [.fresh 1, .app "pk" [.fresh 14]]], .fresh 0]], .app "pair" [.app "exp" [.pub "g", .fresh 29], .app "exp" [.pub "g", .fresh 20]]], .fresh 14], .fresh 32]], .pub "empty", .pub "NCASE_Sigma2N"]]]]] : GTerm).eval sig⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"fid", .fresh⟩, .fresh 1), (⟨"iEphsK", .fresh⟩, .fresh 20), (⟨"Msg1", .msg⟩, .app "pair" [.pub "Sigma1", .app "pair" [.fresh 21, .app "pair" [.fresh 22, .app "pair" [.app "hmac" [.fresh 2, .app "pair" [.fresh 21, .app "pair" [.app "pk" [.fresh 0], .app "pair" [.fresh 1, .fresh 13]]]], .app "pair" [.app "exp" [.pub "g", .fresh 20], .pub "noResumption"]]]]]), (⟨"certSigR", .msg⟩, .app "sign" [.app "pair" [.fresh 13, .app "pair" [.fresh 1, .app "pk" [.fresh 14]]], .fresh 0]), (⟨"iNOsK", .msg⟩, .fresh 8), (⟨"iNid", .msg⟩, .fresh 7), (⟨"ipk", .msg⟩, .fresh 2), (⟨"nocI", .msg⟩, .app "pair" [.app "pair" [.fresh 7, .app "pair" [.fresh 1, .app "pk" [.fresh 8]]], .app "sign" [.app "pair" [.fresh 7, .app "pair" [.fresh 1, .app "pk" [.fresh 8]]], .fresh 0]]), (⟨"pkR", .msg⟩, .app "pk" [.fresh 14]), (⟨"rEphpK", .msg⟩, .app "exp" [.pub "g", .fresh 29]), (⟨"rNid", .msg⟩, .fresh 13), (⟨"rRand", .msg⟩, .fresh 30), (⟨"rSid", .msg⟩, .pub "?rSid"), (⟨"resId", .msg⟩, .fresh 32), (⟨"rootPk", .msg⟩, .app "pk" [.fresh 0]), (⟨"sig2", .msg⟩, .app "sign" [.app "pair" [.app "pair" [.app "pair" [.fresh 13, .app "pair" [.fresh 1, .app "pk" [.fresh 14]]], .app "sign" [.app "pair" [.fresh 13, .app "pair" [.fresh 1, .app "pk" [.fresh 14]]], .fresh 0]], .app "pair" [.app "exp" [.pub "g", .fresh 29], .app "exp" [.pub "g", .fresh 20]]], .fresh 14])]
def i9 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [24, 38, 10, 4])⟩
def s9 : ExecTrace := runStep transition s8 i9

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig MatterCASE.Fabric_Setup.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig MatterCASE.Node_Commission.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig MatterCASE.Node_Commission.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig MatterCASE.Expire_NOC.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig MatterCASE.I_Sigma1.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (Deriv.sound sig s5 (.app "pair" [.pub "Sigma1", .app "pair" [.app "fst" [.app "snd" [.sent 26]], .app "pair" [.app "fst" [.app "snd" [.app "snd" [.sent 26]]], .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.sent 26]]]], .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 26]]]]], .pub "noResumption"]]]]]) _ (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig MatterCASE.R_Sigma2.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (Deriv.sound sig s7 (.app "pair" [.pub "Sigma2", .app "pair" [.app "fst" [.app "snd" [.sent 36]], .app "pair" [.pub "?rSid", .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.sent 36]]]], .app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 36]]]]]]]]) _ (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig MatterCASE.I_Sigma3.deep bs9 (by native_decide) (by native_decide))

theorem reachable : s9.Reachable transition := r9

theorem linear : Linear TamarinDyLean.DFact s9 := linear_of_nodup s9 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s9).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s9 MatterCASE.no_commit_after_peer_expiry_I.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s9))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s9 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem refutation : ¬ MatterCASE.no_commit_after_peer_expiry_I := fun h => TamarinDyLean.ev_false (actionAt_iff s9) (by native_decide) (((semantics_iff MatterCASE.no_commit_after_peer_expiry_I.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s9 reachable linear restrictions_hold)
end MatterCASE.Replay
