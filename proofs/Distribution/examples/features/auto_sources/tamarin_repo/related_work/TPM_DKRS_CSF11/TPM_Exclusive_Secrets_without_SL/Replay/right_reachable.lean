-- The replay of Tamarin's trace for lemma `right_reachable` of `examples/features/auto-sources/tamarin-repo/related_work/TPM_DKRS_CSF11/TPM_Exclusive_Secrets-without-SL.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.features.auto_sources.tamarin_repo.related_work.TPM_DKRS_CSF11.TPM_Exclusive_Secrets_without_SL.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.features.auto_sources.tamarin_repo.related_work.TPM_DKRS_CSF11.TPM_Exclusive_Secrets_without_SL.ReplayModel

set_option tamarin.corpusLemmas true

namespace TPM_Exclusive_Secrets.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def i1 : transition.Input := ⟨.isend, (.pub "$a.1" : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"aik", .fresh⟩, .fresh 2)]
def i2 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .pub "pcr0"), (⟨"y", .msg⟩, .pub "$a.1")]
def i3 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [4, 1])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"ska", .fresh⟩, .fresh 9), (⟨"a", .pub⟩, .pub "$a.1")]
def i4 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"ska", .fresh⟩, .fresh 12), (⟨"a", .pub⟩, .pub "$a")]
def i5 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"aik", .msg⟩, .fresh 2), (⟨"sk", .msg⟩, .fresh 12), (⟨"x", .msg⟩, .app "h" [.app "pair" [.pub "pcr0", .pub "$a"]])]
def i6 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [5, 14])⟩
def s6 : ExecTrace := runStep transition s5 i6
def i7 : transition.Input := ⟨.isend, (.app "sign" [.app "pair" [.pub "certkey", .app "pair" [.app "h" [.app "pair" [.pub "pcr0", .pub "$a"]], .app "pk" [.fresh 12]]], .fresh 2] : GTerm).eval sig⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"aik", .msg⟩, .fresh 2), (⟨"sk", .msg⟩, .fresh 9), (⟨"x", .msg⟩, .app "h" [.app "pair" [.pub "pcr0", .pub "$a.1"]])]
def i8 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [5, 11])⟩
def s8 : ExecTrace := runStep transition s7 i8
def i9 : transition.Input := ⟨.isend, (.app "sign" [.app "pair" [.pub "certkey", .app "pair" [.app "h" [.app "pair" [.pub "pcr0", .pub "$a.1"]], .app "pk" [.fresh 9]]], .fresh 2] : GTerm).eval sig⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"s0", .fresh⟩, .fresh 23), (⟨"s1", .fresh⟩, .fresh 24), (⟨"aik", .msg⟩, .fresh 2), (⟨"pk0", .msg⟩, .app "pk" [.fresh 12]), (⟨"pk1", .msg⟩, .app "pk" [.fresh 9]), (⟨"x0", .msg⟩, .app "h" [.app "pair" [.pub "pcr0", .pub "$a"]]), (⟨"x1", .msg⟩, .app "h" [.app "pair" [.pub "pcr0", .pub "$a.1"]])]
def i10 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [5, 18, 22])⟩
def s10 : ExecTrace := runStep transition s9 i10
def i11 : transition.Input := ⟨.isend, (.app "aenc" [.fresh 24, .app "pk" [.fresh 9]] : GTerm).eval sig⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"m", .msg⟩, .fresh 24), (⟨"sk", .msg⟩, .fresh 9), (⟨"x", .msg⟩, .app "h" [.app "pair" [.pub "pcr0", .pub "$a.1"]])]
def i12 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [8, 11, 29])⟩
def s12 : ExecTrace := runStep transition s11 i12
def i13 : transition.Input := ⟨.isend, (.fresh 24 : GTerm).eval sig⟩
def s13 : ExecTrace := runStep transition s12 i13

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.pub "$a.1") _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig TPM_Exclusive_Secrets.PCR_Init.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig TPM_Exclusive_Secrets.PCR_Extend.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig TPM_Exclusive_Secrets.PCR_CreateKey.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig TPM_Exclusive_Secrets.PCR_CreateKey.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig TPM_Exclusive_Secrets.PCR_CertKey.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (Deriv.sound sig s6 (.sent 16) _ (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig TPM_Exclusive_Secrets.PCR_CertKey.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (Deriv.sound sig s8 (.sent 20) _ (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig TPM_Exclusive_Secrets.Alice_Init.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (Deriv.sound sig s10 (.sent 27) _ (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig TPM_Exclusive_Secrets.PCR_Unbind.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (Deriv.sound sig s12 (.sent 32) _ (by native_decide))

theorem reachable : s13.Reachable transition := r13

theorem linear : Linear TamarinDyLean.DFact s13 := linear_of_nodup s13 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s13).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s13 TPM_Exclusive_Secrets.right_reachable.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s13))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s13 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : TPM_Exclusive_Secrets.right_reachable := (semantics_iff TPM_Exclusive_Secrets.right_reachable.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s13, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s13) (by native_decide)⟩
end TPM_Exclusive_Secrets.Replay
