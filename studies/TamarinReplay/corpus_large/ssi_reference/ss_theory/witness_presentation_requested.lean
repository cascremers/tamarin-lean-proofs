-- The replay of Tamarin's trace for lemma `witness_presentation_requested` of `corpus-large/ssi-reference/ss_theory.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `TamarinCorpus.corpus_large.ssi_reference.ss_theory`. Regenerate instead of editing.
import TamarinCorpus.corpus_large.ssi_reference.ss_theory

set_option tamarin.corpusLemmas true

namespace Reference_SSI.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"pdata", .fresh⟩, .fresh 0), (⟨"skI", .fresh⟩, .fresh 1)]
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"pid", .fresh⟩, .fresh 11), (⟨"h", .msg⟩, .pub "holder"), (⟨"v", .msg⟩, .pub "verifier")]
def i2 : transition.Input := ⟨.rule ⟨15, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [3, 6])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"n", .fresh⟩, .fresh 15), (⟨"reqAttrs", .fresh⟩, .fresh 14), (⟨"h", .msg⟩, .pub "holder"), (⟨"pid", .msg⟩, .fresh 11), (⟨"v", .msg⟩, .pub "verifier"), (⟨"w", .msg⟩, .pub "wallet")]
def i3 : transition.Input := ⟨.rule ⟨16, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [13, 3, 4, 6])⟩
def s3 : ExecTrace := runStep transition s2 i3

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig Reference_SSI.Setup_System.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig Reference_SSI.P2_Request_Service.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig Reference_SSI.P2_Create_Presentation_Request.deep bs3 (by native_decide) (by native_decide))

theorem reachable : s3.Reachable transition := r3

theorem linear : Linear TamarinDyLean.DFact s3 := linear_of_nodup s3 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s3).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s3 Reference_SSI.witness_presentation_requested.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s3))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s3 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : Reference_SSI.witness_presentation_requested := (semantics_iff Reference_SSI.witness_presentation_requested.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s3, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s3) (by native_decide)⟩
end Reference_SSI.Replay
