-- The replay of Tamarin's trace for lemma `SANITY_AttackerCreateDynamicStateRatchetCompromisedContinued` of `corpus-large/pcs-impossibility/Proposal_PCS_Proof_DEF5_UpdateDynStateAReceiver.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `TamarinCorpus.corpus_large.pcs_impossibility.Proposal_PCS_Proof_DEF5_UpdateDynStateAReceiver`. Regenerate instead of editing.
import TamarinCorpus.corpus_large.pcs_impossibility.Proposal_PCS_Proof_DEF5_UpdateDynStateAReceiver

set_option tamarin.corpusLemmas true

namespace Proposal.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 0)]
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"did", .fresh⟩, .fresh 3), (⟨"uid", .fresh⟩, .fresh 0)]
def i2 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [2])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"did", .fresh⟩, .fresh 3), (⟨"uid", .fresh⟩, .fresh 0)]
def i3 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [5])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 8)]
def i4 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"did", .fresh⟩, .fresh 11), (⟨"uid", .fresh⟩, .fresh 8)]
def i5 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [10])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"cid", .fresh⟩, .fresh 17), (⟨"idA", .fresh⟩, .fresh 3), (⟨"idB", .fresh⟩, .fresh 11), (⟨"next_rk", .fresh⟩, .fresh 15), (⟨"rk", .fresh⟩, .fresh 14), (⟨"sid", .fresh⟩, .fresh 16), (⟨"uidA", .fresh⟩, .fresh 0), (⟨"uidB", .fresh⟩, .fresh 8)]
def i6 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [7, 13])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"idA", .fresh⟩, .fresh 3), (⟨"idB", .fresh⟩, .fresh 11), (⟨"new_rootkey", .fresh⟩, .fresh 21), (⟨"sid", .fresh⟩, .fresh 16), (⟨"uidA", .fresh⟩, .fresh 0), (⟨"uidB", .fresh⟩, .fresh 8), (⟨"latest", .msg⟩, .fresh 15), (⟨"old_keys", .msg⟩, .fresh 14)]
def i7 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [19])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"cid", .fresh⟩, .fresh 17), (⟨"idA", .fresh⟩, .fresh 3), (⟨"idB", .fresh⟩, .fresh 11), (⟨"new_rootkey", .fresh⟩, .fresh 21), (⟨"sid", .fresh⟩, .fresh 16), (⟨"uidA", .fresh⟩, .fresh 0), (⟨"uidB", .fresh⟩, .fresh 8), (⟨"latest", .msg⟩, .fresh 15), (⟨"old_keys", .msg⟩, .fresh 14)]
def i8 : transition.Input := ⟨.rule ⟨15, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [20, 24])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"cid", .fresh⟩, .fresh 17), (⟨"idA", .fresh⟩, .fresh 3), (⟨"idB", .fresh⟩, .fresh 11), (⟨"new_rootkey", .fresh⟩, .fresh 27), (⟨"sid", .fresh⟩, .fresh 16), (⟨"uidA", .fresh⟩, .fresh 0), (⟨"uidB", .fresh⟩, .fresh 8), (⟨"latest", .msg⟩, .fresh 21), (⟨"old_keys", .msg⟩, .app "pair" [.fresh 14, .fresh 15])]
def i9 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [26])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"cid", .fresh⟩, .fresh 31), (⟨"idA", .fresh⟩, .fresh 3), (⟨"idB", .fresh⟩, .fresh 11), (⟨"sid", .fresh⟩, .fresh 16), (⟨"uidA", .fresh⟩, .fresh 0), (⟨"uidB", .fresh⟩, .fresh 8), (⟨"latest", .msg⟩, .fresh 21), (⟨"old_keys", .msg⟩, .app "pair" [.fresh 14, .fresh 15])]
def i10 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [23])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"idA", .fresh⟩, .fresh 3), (⟨"idB", .fresh⟩, .fresh 11), (⟨"new_rootkey", .fresh⟩, .fresh 27), (⟨"sid", .fresh⟩, .fresh 16), (⟨"uidA", .fresh⟩, .fresh 0), (⟨"uidB", .fresh⟩, .fresh 8), (⟨"latest", .msg⟩, .fresh 21), (⟨"old_keys", .msg⟩, .app "pair" [.fresh 14, .fresh 15])]
def i11 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [34, 30])⟩
def s11 : ExecTrace := runStep transition s10 i11

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig Proposal.CreateUser.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig Proposal.CreateUserDevice.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig Proposal.CompromiseDevice.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig Proposal.CreateUser.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig Proposal.CreateUserDevice.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig Proposal.AttackerCreateDynamicStateA.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig Proposal.UpdateDynamicStateB_Sender.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig Proposal.AttackerUpdateDynamicStateA_Receiver.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig Proposal.AttackerUpdateDynamicStateA_Sender.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig Proposal.CompromiseDynamicStateB.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig Proposal.UpdateDynamicStateB_Receiver.deep bs11 (by native_decide) (by native_decide))

theorem reachable : s11.Reachable transition := r11

theorem linear : Linear TamarinDyLean.DFact s11 := linear_of_nodup s11 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s11).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s11 Proposal.SANITY_AttackerCreateDynamicStateRatchetCompromisedContinued.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s11))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s11 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : Proposal.SANITY_AttackerCreateDynamicStateRatchetCompromisedContinued := (semantics_iff Proposal.SANITY_AttackerCreateDynamicStateRatchetCompromisedContinued.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s11, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s11) (by native_decide)⟩
end Proposal.Replay
