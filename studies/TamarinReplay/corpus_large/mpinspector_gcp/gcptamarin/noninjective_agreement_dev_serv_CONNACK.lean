-- The replay of Tamarin's trace for lemma `noninjective_agreement_dev_serv_CONNACK` of `corpus-large/mpinspector-gcp/gcptamarin.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `TamarinCorpus.corpus_large.mpinspector_gcp.gcptamarin`. Regenerate instead of editing.
import TamarinCorpus.corpus_large.mpinspector_gcp.gcptamarin

set_option tamarin.corpusLemmas true

namespace GCPIOT.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"Server", .pub⟩, .pub "$Server")]
def i1 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"Server", .pub⟩, .pub "$Server")]
def i2 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"deviceId", .fresh⟩, .fresh 7), (⟨"keyFmt", .fresh⟩, .fresh 8), (⟨"skDev", .fresh⟩, .fresh 6), (⟨"Server", .pub⟩, .pub "$Server"), (⟨"projectId", .pub⟩, .pub "$projectId"), (⟨"region", .pub⟩, .pub "$region"), (⟨"registryId", .pub⟩, .pub "$registryId")]
def i3 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [5])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"deviceId", .fresh⟩, .fresh 7), (⟨"pkDev", .msg⟩, .app "pk" [.fresh 6]), (⟨"Server", .pub⟩, .pub "$Server"), (⟨"projectId", .pub⟩, .pub "$projectId"), (⟨"region", .pub⟩, .pub "$region"), (⟨"registryId", .pub⟩, .pub "$registryId")]
def i4 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [1, 11])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"deviceId", .fresh⟩, .fresh 7), (⟨"key", .fresh⟩, .fresh 14), (⟨"keyFmt", .fresh⟩, .fresh 8), (⟨"skDev", .fresh⟩, .fresh 6), (⟨"pkDevInServer", .msg⟩, .app "pk" [.fresh 6]), (⟨"Server", .pub⟩, .pub "$Server"), (⟨"projectId", .pub⟩, .pub "$projectId"), (⟨"region", .pub⟩, .pub "$region"), (⟨"registryId", .pub⟩, .pub "$registryId")]
def i5 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [13, 10])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"deviceId", .fresh⟩, .fresh 7), (⟨"key", .fresh⟩, .fresh 14), (⟨"keyFmt", .fresh⟩, .fresh 8), (⟨"session", .fresh⟩, .fresh 19), (⟨"skDev", .fresh⟩, .fresh 6), (⟨"Server", .pub⟩, .pub "$Server"), (⟨"projectId", .pub⟩, .pub "$projectId"), (⟨"region", .pub⟩, .pub "$region"), (⟨"registryId", .pub⟩, .pub "$registryId")]
def i6 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [17])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"deviceId", .fresh⟩, .fresh 7), (⟨"key", .fresh⟩, .fresh 14), (⟨"Server", .pub⟩, .pub "$Server")]
def i7 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [18])⟩
def s7 : ExecTrace := runStep transition s6 i7
def i8 : transition.Input := ⟨.isend, (.app "senc" [.pub "0", .fresh 14] : GTerm).eval sig⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"deviceId", .fresh⟩, .fresh 7), (⟨"key", .fresh⟩, .fresh 14), (⟨"keyFmt", .fresh⟩, .fresh 8), (⟨"session", .fresh⟩, .fresh 19), (⟨"skDev", .fresh⟩, .fresh 6), (⟨"Server", .pub⟩, .pub "$Server"), (⟨"projectId", .pub⟩, .pub "$projectId"), (⟨"region", .pub⟩, .pub "$region"), (⟨"registryId", .pub⟩, .pub "$registryId")]
def i9 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [21, 26])⟩
def s9 : ExecTrace := runStep transition s8 i9

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig GCPIOT.init_server.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig GCPIOT.init_server.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig GCPIOT.init_dev.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig GCPIOT.register_dev_in_serv.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig GCPIOT.magical_process_of_key_negotiation.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig GCPIOT.dev_send_connect.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig GCPIOT.reveal_tls_key.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (Deriv.sound sig s7 (.app "senc" [.pub "0", .sent 24]) _ (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig GCPIOT.dev_recv_connack.deep bs9 (by native_decide) (by native_decide))

theorem reachable : s9.Reachable transition := r9

theorem linear : Linear TamarinDyLean.DFact s9 := linear_of_nodup s9 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s9).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s9 GCPIOT.noninjective_agreement_dev_serv_CONNACK.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s9))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s9 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem refutation : ¬ GCPIOT.noninjective_agreement_dev_serv_CONNACK := fun h => TamarinDyLean.ev_false (actionAt_iff s9) (by native_decide) (((semantics_iff GCPIOT.noninjective_agreement_dev_serv_CONNACK.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s9 reachable linear restrictions_hold)
end GCPIOT.Replay
