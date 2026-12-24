-- The replay of Tamarin's trace for lemma `attack_destId_IPK` of `corpus-large/matter-case/case+LKGT.spthy` (spthy2lean replay,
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
def i5 : transition.Input := ⟨.isend, (.app "pair" [.pub "Sigma1", .app "pair" [.pub "?iRand", .app "pair" [.pub "?iSid", .app "pair" [.app "hmac" [.fresh 2, .app "pair" [.pub "?iRand", .app "pair" [.app "pk" [.fresh 0], .app "pair" [.fresh 1, .fresh 9]]]], .app "pair" [.pub "?iEphpK", .pub "noResumption"]]]]] : GTerm).eval sig⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"fid", .fresh⟩, .fresh 1), (⟨"rEphsK", .fresh⟩, .fresh 19), (⟨"rRand", .fresh⟩, .fresh 20), (⟨"rSid", .fresh⟩, .fresh 21), (⟨"resId", .fresh⟩, .fresh 22), (⟨"iEphpK", .msg⟩, .pub "?iEphpK"), (⟨"iRand", .msg⟩, .pub "?iRand"), (⟨"iSid", .msg⟩, .pub "?iSid"), (⟨"ipk", .msg⟩, .fresh 2), (⟨"nocR", .msg⟩, .app "pair" [.app "pair" [.fresh 9, .app "pair" [.fresh 1, .app "pk" [.fresh 10]]], .app "sign" [.app "pair" [.fresh 9, .app "pair" [.fresh 1, .app "pk" [.fresh 10]]], .fresh 0]]), (⟨"rNOsK", .msg⟩, .fresh 10), (⟨"rNid", .msg⟩, .fresh 9), (⟨"rootPk", .msg⟩, .app "pk" [.fresh 0])]
def i6 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [18, 12, 4])⟩
def s6 : ExecTrace := runStep transition s5 i6

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig MatterCASE.Fabric_Setup.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig MatterCASE.IPK_Leak.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig MatterCASE.Node_Commission.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig MatterCASE.IPK_Leak.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (Deriv.sound sig s4 (.app "pair" [.pub "Sigma1", .app "pair" [.pub "?iRand", .app "pair" [.pub "?iSid", .app "pair" [.app "hmac" [.sent 16, .app "pair" [.pub "?iRand", .app "pair" [.app "snd" [.sent 6], .app "pair" [.app "fst" [.sent 6], .app "fst" [.app "fst" [.sent 14]]]]]], .app "pair" [.pub "?iEphpK", .pub "noResumption"]]]]]) _ (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig MatterCASE.R_Sigma2.deep bs6 (by native_decide) (by native_decide))

theorem reachable : s6.Reachable transition := r6

theorem linear : Linear TamarinDyLean.DFact s6 := linear_of_nodup s6 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s6).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s6 MatterCASE.attack_destId_IPK.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s6))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s6 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : MatterCASE.attack_destId_IPK := (semantics_iff MatterCASE.attack_destId_IPK.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s6, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s6) (by native_decide)⟩
end MatterCASE.Replay
