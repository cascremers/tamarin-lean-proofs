-- The replay of Tamarin's trace for lemma `executable_P5_request_based_issuance` of `corpus-large/ssi-reference/ss_theory.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `TamarinCorpus.corpus_large.ssi_reference.ss_theory`. Regenerate instead of editing.
import TamarinCorpus.corpus_large.ssi_reference.ss_theory

set_option tamarin.corpusLemmas true

namespace Reference_SSI.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"pdata", .fresh⟩, .fresh 0), (⟨"skI", .fresh⟩, .fresh 1)]
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"iid", .fresh⟩, .fresh 11), (⟨"h", .msg⟩, .pub "holder"), (⟨"i", .msg⟩, .pub "issuer")]
def i2 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [3, 5])⟩
def s2 : ExecTrace := runStep transition s1 i2
def i3 : transition.Input := ⟨.isend, (.app "cred_req" [.pub "holder", .pub "issuer", .fresh 11, .pub "credentialType"] : GTerm).eval sig⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"ctype", .msg⟩, .pub "credentialType"), (⟨"h", .msg⟩, .pub "holder"), (⟨"i", .msg⟩, .pub "issuer"), (⟨"iid", .msg⟩, .fresh 11)]
def i4 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [13, 16, 3, 5])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"reqAttrs", .fresh⟩, .fresh 19), (⟨"ctype", .msg⟩, .pub "credentialType"), (⟨"h", .msg⟩, .pub "holder"), (⟨"i", .msg⟩, .pub "issuer"), (⟨"iid", .msg⟩, .fresh 11)]
def i5 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [18, 5, 3])⟩
def s5 : ExecTrace := runStep transition s4 i5
def i6 : transition.Input := ⟨.isend, (.app "data_req" [.pub "issuer", .pub "holder", .fresh 11, .pub "credentialType", .fresh 19] : GTerm).eval sig⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"ctype", .msg⟩, .pub "credentialType"), (⟨"h", .msg⟩, .pub "holder"), (⟨"i", .msg⟩, .pub "issuer"), (⟨"iid", .msg⟩, .fresh 11), (⟨"pdata", .msg⟩, .fresh 0), (⟨"reqAttrs", .msg⟩, .fresh 19)]
def i7 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [21, 24, 7, 3, 5])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"ctype", .msg⟩, .pub "credentialType"), (⟨"h", .msg⟩, .pub "holder"), (⟨"i", .msg⟩, .pub "issuer"), (⟨"iid", .msg⟩, .fresh 11), (⟨"pdata", .msg⟩, .fresh 0), (⟨"reqAttrs", .msg⟩, .fresh 19)]
def i8 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [26, 3, 5, 7])⟩
def s8 : ExecTrace := runStep transition s7 i8
def i9 : transition.Input := ⟨.isend, (.app "secure_data_msg" [.pub "issuer", .pub "holder", .fresh 11, .pub "credentialType", .fresh 19, .fresh 0] : GTerm).eval sig⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"ctype", .msg⟩, .pub "credentialType"), (⟨"h", .msg⟩, .pub "holder"), (⟨"i", .msg⟩, .pub "issuer"), (⟨"iid", .msg⟩, .fresh 11), (⟨"pdata", .msg⟩, .fresh 0), (⟨"reqAttrs", .msg⟩, .fresh 19)]
def i10 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [28, 31, 5, 3])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"ctype", .msg⟩, .pub "credentialType"), (⟨"i", .msg⟩, .pub "issuer"), (⟨"skI", .msg⟩, .fresh 1)]
def i11 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [5, 8, 10, 9])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"ctype", .msg⟩, .pub "credentialType"), (⟨"i", .msg⟩, .pub "issuer"), (⟨"pkI", .msg⟩, .app "pk" [.fresh 1])]
def i12 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [35, 5, 9, 10])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"meta", .fresh⟩, .fresh 38), (⟨"ctype", .msg⟩, .pub "credentialType"), (⟨"h", .msg⟩, .pub "holder"), (⟨"i", .msg⟩, .pub "issuer"), (⟨"iid", .msg⟩, .fresh 11), (⟨"pdata", .msg⟩, .fresh 0), (⟨"reqAttrs", .msg⟩, .fresh 19), (⟨"skI", .msg⟩, .fresh 1), (⟨"w", .msg⟩, .pub "wallet")]
def i13 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [33, 5, 3, 4, 8, 37])⟩
def s13 : ExecTrace := runStep transition s12 i13

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig Reference_SSI.Setup_System.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig Reference_SSI.P5_Request_Credential.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (Deriv.sound sig s2 (.sent 14) _ (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig Reference_SSI.P5_Receive_Credential_Request.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig Reference_SSI.P1_Request_Personal_Data.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (Deriv.sound sig s5 (.sent 22) _ (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig Reference_SSI.P1_Select_Requested_Personal_Data.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig Reference_SSI.P1_Present_Selected_Personal_Data.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (Deriv.sound sig s8 (.sent 29) _ (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig Reference_SSI.P1_Receive_Selected_Personal_Data.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig Reference_SSI.P7_Request_Issuer_Registration.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig Reference_SSI.P7_Register_Issuer.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig Reference_SSI.P5_Issue_Credential.deep bs13 (by native_decide) (by native_decide))

theorem reachable : s13.Reachable transition := r13

theorem linear : Linear TamarinDyLean.DFact s13 := linear_of_nodup s13 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s13).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s13 Reference_SSI.executable_P5_request_based_issuance.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s13))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s13 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : Reference_SSI.executable_P5_request_based_issuance := (semantics_iff Reference_SSI.executable_P5_request_based_issuance.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s13, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s13) (by native_decide)⟩
end Reference_SSI.Replay
