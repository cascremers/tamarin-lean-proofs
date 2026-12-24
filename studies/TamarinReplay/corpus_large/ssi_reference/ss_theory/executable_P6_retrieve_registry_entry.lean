-- The replay of Tamarin's trace for lemma `executable_P6_retrieve_registry_entry` of `corpus-large/ssi-reference/ss_theory.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `TamarinCorpus.corpus_large.ssi_reference.ss_theory`. Regenerate instead of editing.
import TamarinCorpus.corpus_large.ssi_reference.ss_theory

set_option tamarin.corpusLemmas true

namespace Reference_SSI.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"pdata", .fresh⟩, .fresh 0), (⟨"skI", .fresh⟩, .fresh 1)]
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"ctype", .msg⟩, .pub "credentialType"), (⟨"i", .msg⟩, .pub "issuer"), (⟨"skI", .msg⟩, .fresh 1)]
def i2 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [5, 8, 10, 9])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"ctype", .msg⟩, .pub "credentialType"), (⟨"i", .msg⟩, .pub "issuer"), (⟨"pkI", .msg⟩, .app "pk" [.fresh 1])]
def i3 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [12, 5, 9, 10])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"a", .msg⟩, .pub "issuer"), (⟨"ctype", .msg⟩, .pub "credentialType"), (⟨"i", .msg⟩, .pub "issuer"), (⟨"pkI", .msg⟩, .app "pk" [.fresh 1])]
def i4 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [5, 14])⟩
def s4 : ExecTrace := runStep transition s3 i4

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig Reference_SSI.Setup_System.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig Reference_SSI.P7_Request_Issuer_Registration.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig Reference_SSI.P7_Register_Issuer.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig Reference_SSI.P6_Retrieve_Registry_Entry_As_Issuer.deep bs4 (by native_decide) (by native_decide))

theorem reachable : s4.Reachable transition := r4

theorem linear : Linear TamarinDyLean.DFact s4 := linear_of_nodup s4 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s4).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s4 Reference_SSI.executable_P6_retrieve_registry_entry.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s4))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s4 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : Reference_SSI.executable_P6_retrieve_registry_entry := (semantics_iff Reference_SSI.executable_P6_retrieve_registry_entry.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s4, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s4) (by native_decide)⟩
end Reference_SSI.Replay
