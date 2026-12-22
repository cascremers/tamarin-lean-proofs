-- The replay of Tamarin's trace for lemma `SANITY_DynamicStateLossBPossible` of `corpus-large/pcs-impossibility/Proposal_PCS_Proof_DEF5_UpdateDynStateAReceiver.spthy` (spthy2lean replay,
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
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 6)]
def i3 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"did", .fresh⟩, .fresh 9), (⟨"uid", .fresh⟩, .fresh 6)]
def i4 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [8])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"idA", .fresh⟩, .fresh 3), (⟨"idB", .fresh⟩, .fresh 9), (⟨"next_rk", .fresh⟩, .fresh 13), (⟨"rk", .fresh⟩, .fresh 12), (⟨"sid", .fresh⟩, .fresh 14), (⟨"uidA", .fresh⟩, .fresh 0), (⟨"uidB", .fresh⟩, .fresh 6)]
def i5 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [5, 11])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"cid", .fresh⟩, .fresh 18), (⟨"idA", .fresh⟩, .fresh 3), (⟨"idB", .fresh⟩, .fresh 9), (⟨"sid", .fresh⟩, .fresh 14), (⟨"uidA", .fresh⟩, .fresh 0), (⟨"uidB", .fresh⟩, .fresh 6), (⟨"latest", .msg⟩, .fresh 13), (⟨"old_keys", .msg⟩, .fresh 12)]
def i6 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [17])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"idA", .fresh⟩, .fresh 3), (⟨"idB", .fresh⟩, .fresh 9), (⟨"new_rootkey", .fresh⟩, .fresh 22), (⟨"sid", .fresh⟩, .fresh 14), (⟨"uidA", .fresh⟩, .fresh 0), (⟨"uidB", .fresh⟩, .fresh 6), (⟨"latest", .msg⟩, .fresh 13), (⟨"old_keys", .msg⟩, .fresh 12)]
def i7 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [21])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"idA", .fresh⟩, .fresh 3), (⟨"idB", .fresh⟩, .fresh 9), (⟨"new_rootkey", .fresh⟩, .fresh 22), (⟨"sid", .fresh⟩, .fresh 14), (⟨"uidA", .fresh⟩, .fresh 0), (⟨"uidB", .fresh⟩, .fresh 6), (⟨"latest", .msg⟩, .fresh 13), (⟨"old_keys", .msg⟩, .fresh 12)]
def i8 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [16, 25])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"cid", .fresh⟩, .fresh 28), (⟨"idA", .fresh⟩, .fresh 3), (⟨"idB", .fresh⟩, .fresh 9), (⟨"sid", .fresh⟩, .fresh 14), (⟨"uidA", .fresh⟩, .fresh 0), (⟨"uidB", .fresh⟩, .fresh 6), (⟨"latest", .msg⟩, .fresh 22), (⟨"old_keys", .msg⟩, .app "pair" [.fresh 12, .fresh 13])]
def i9 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [27])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"idA", .fresh⟩, .fresh 3), (⟨"idB", .fresh⟩, .fresh 9), (⟨"new_rootkey", .fresh⟩, .fresh 32), (⟨"sid", .fresh⟩, .fresh 14), (⟨"uidA", .fresh⟩, .fresh 0), (⟨"uidB", .fresh⟩, .fresh 6), (⟨"latest", .msg⟩, .fresh 22), (⟨"old_keys", .msg⟩, .app "pair" [.fresh 12, .fresh 13])]
def i10 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [31])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"idA", .fresh⟩, .fresh 3), (⟨"idB", .fresh⟩, .fresh 9), (⟨"new_rootkey", .fresh⟩, .fresh 32), (⟨"sid", .fresh⟩, .fresh 14), (⟨"uidA", .fresh⟩, .fresh 0), (⟨"uidB", .fresh⟩, .fresh 6), (⟨"latest", .msg⟩, .fresh 22), (⟨"old_keys", .msg⟩, .app "pair" [.fresh 12, .fresh 13])]
def i11 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [24, 35])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"cid", .fresh⟩, .fresh 38), (⟨"idA", .fresh⟩, .fresh 3), (⟨"idB", .fresh⟩, .fresh 9), (⟨"sid", .fresh⟩, .fresh 14), (⟨"uidA", .fresh⟩, .fresh 0), (⟨"uidB", .fresh⟩, .fresh 6), (⟨"latest", .msg⟩, .fresh 32), (⟨"old_keys", .msg⟩, .app "pair" [.app "pair" [.fresh 12, .fresh 13], .fresh 22])]
def i12 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [37])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"idA", .fresh⟩, .fresh 3), (⟨"idB", .fresh⟩, .fresh 9), (⟨"sid", .fresh⟩, .fresh 14), (⟨"uidA", .fresh⟩, .fresh 0), (⟨"uidB", .fresh⟩, .fresh 6), (⟨"latest", .msg⟩, .fresh 32), (⟨"old_keys", .msg⟩, .app "pair" [.app "pair" [.fresh 12, .fresh 13], .fresh 22])]
def i13 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [41])⟩
def s13 : ExecTrace := runStep transition s12 i13

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig Proposal.CreateUser.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig Proposal.CreateUserDevice.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig Proposal.CreateUser.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig Proposal.CreateUserDevice.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig Proposal.CreateDynamicState.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig Proposal.CompromiseDynamicStateB.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig Proposal.UpdateDynamicStateB_Sender.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig Proposal.UpdateDynamicStateA_Receiver.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig Proposal.CompromiseDynamicStateA.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig Proposal.UpdateDynamicStateA_Sender.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig Proposal.UpdateDynamicStateB_Receiver.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig Proposal.CompromiseDynamicStateB.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig Proposal.DynamicStateLossB.deep bs13 (by native_decide) (by native_decide))

theorem reachable : s13.Reachable transition := r13

theorem linear : Linear TamarinDyLean.DFact s13 := linear_of_nodup s13 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s13).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s13 Proposal.SANITY_DynamicStateLossBPossible.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s13))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s13 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : Proposal.SANITY_DynamicStateLossBPossible := (semantics_iff Proposal.SANITY_DynamicStateLossBPossible.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s13, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s13) (by native_decide)⟩
end Proposal.Replay
