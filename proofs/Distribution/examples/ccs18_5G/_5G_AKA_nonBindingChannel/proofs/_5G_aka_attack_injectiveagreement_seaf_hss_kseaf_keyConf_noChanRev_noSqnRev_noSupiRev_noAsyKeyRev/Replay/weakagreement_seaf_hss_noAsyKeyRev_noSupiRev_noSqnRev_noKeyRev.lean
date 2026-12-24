-- The replay of Tamarin's trace for lemma `weakagreement_seaf_hss_noAsyKeyRev_noSupiRev_noSqnRev_noKeyRev` of `examples/ccs18-5G/5G-AKA-nonBindingChannel/proofs/5G_aka_attack_injectiveagreement_seaf_hss_kseaf_keyConf_noChanRev_noSqnRev_noSupiRev_noAsyKeyRev.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel.proofs._5G_aka_attack_injectiveagreement_seaf_hss_kseaf_keyConf_noChanRev_noSqnRev_noSupiRev_noAsyKeyRev.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel.proofs._5G_aka_attack_injectiveagreement_seaf_hss_kseaf_keyConf_noChanRev_noSqnRev_noSupiRev_noAsyKeyRev.ReplayModel

set_option tamarin.corpusLemmas true

namespace «5G_aka».Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def i1 : transition.Input := ⟨.random, 32⟩
def s1 : ExecTrace := runStep transition s0 i1
def i2 : transition.Input := ⟨.isend, (.pub "?RES_star" : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
def i3 : transition.Input := ⟨.isend, (.app "pair" [.pub "?conc_supi", .pub "?b"] : GTerm).eval sig⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"idSN", .fresh⟩, .fresh 6)]
def i4 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"idSN", .fresh⟩, .fresh 6), (⟨"tid", .fresh⟩, .fresh 10), (⟨"SNID", .msg⟩, .app "pair" [.pub "5G", .fresh 6]), (⟨"conc_supi", .msg⟩, .pub "?conc_supi"), (⟨"idHN", .msg⟩, .pub "?b")]
def i5 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [8, 5])⟩
def s5 : ExecTrace := runStep transition s4 i5
def i6 : transition.Input := ⟨.isend, (.app "pair" [.pub "?b", .app "pair" [.fresh 6, .app "pair" [.pub "aca", .app "pair" [.pub "confirm", .pub "?supi"]]]] : GTerm).eval sig⟩
def s6 : ExecTrace := runStep transition s5 i6
def i7 : transition.Input := ⟨.isend, (.app "pair" [.pub "?b", .app "pair" [.fresh 6, .app "pair" [.pub "aia", .app "pair" [.fresh 0, .app "pair" [.app "SHA256" [.pub "?RES_star", .fresh 0], .app "pair" [.pub "?K_seaf", .pub "?AUTN"]]]]]] : GTerm).eval sig⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .pub "?b"), (⟨"B", .msg⟩, .fresh 6), (⟨"x", .msg⟩, .app "pair" [.pub "aca", .app "pair" [.pub "confirm", .pub "?supi"]])]
def i8 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [15])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .pub "?b"), (⟨"B", .msg⟩, .fresh 6), (⟨"m", .msg⟩, .app "pair" [.pub "aca", .app "pair" [.pub "confirm", .pub "?supi"]])]
def i9 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [19])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .pub "?b"), (⟨"B", .msg⟩, .fresh 6), (⟨"x", .msg⟩, .app "pair" [.pub "aia", .app "pair" [.fresh 0, .app "pair" [.app "SHA256" [.pub "?RES_star", .fresh 0], .app "pair" [.pub "?K_seaf", .pub "?AUTN"]]]])]
def i10 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [17])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .pub "?b"), (⟨"B", .msg⟩, .fresh 6), (⟨"m", .msg⟩, .app "pair" [.pub "aia", .app "pair" [.fresh 0, .app "pair" [.app "SHA256" [.pub "?RES_star", .fresh 0], .app "pair" [.pub "?K_seaf", .pub "?AUTN"]]]])]
def i11 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [23])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"idSN", .fresh⟩, .fresh 6), (⟨"tid", .fresh⟩, .fresh 10), (⟨"AUTN", .msg⟩, .pub "?AUTN"), (⟨"HXRES_star", .msg⟩, .app "SHA256" [.pub "?RES_star", .fresh 0]), (⟨"K_seaf", .msg⟩, .pub "?K_seaf"), (⟨"RAND", .msg⟩, .fresh 0), (⟨"SNID", .msg⟩, .app "pair" [.pub "5G", .fresh 6]), (⟨"conc_supi", .msg⟩, .pub "?conc_supi"), (⟨"idHN", .msg⟩, .pub "?b")]
def i12 : transition.Input := ⟨.rule ⟨15, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [12, 25])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"idSN", .fresh⟩, .fresh 6), (⟨"tid", .fresh⟩, .fresh 10), (⟨"K_seaf", .msg⟩, .pub "?K_seaf"), (⟨"RAND", .msg⟩, .fresh 0), (⟨"RES_star", .msg⟩, .pub "?RES_star"), (⟨"SNID", .msg⟩, .app "pair" [.pub "5G", .fresh 6]), (⟨"conc_supi", .msg⟩, .pub "?conc_supi"), (⟨"idHN", .msg⟩, .pub "?b")]
def i13 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [27, 3])⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"RAND", .fresh⟩, .fresh 0), (⟨"idSN", .fresh⟩, .fresh 6), (⟨"tid", .fresh⟩, .fresh 10), (⟨"K_seaf", .msg⟩, .pub "?K_seaf"), (⟨"RES_star", .msg⟩, .pub "?RES_star"), (⟨"conc_supi", .msg⟩, .pub "?conc_supi"), (⟨"idHN", .msg⟩, .pub "?b"), (⟨"supi", .msg⟩, .pub "?supi")]
def i14 : transition.Input := ⟨.rule ⟨21, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [30, 21])⟩
def s14 : ExecTrace := runStep transition s13 i14

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (trivial)
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.pub "?RES_star") _ (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (Deriv.sound sig s2 (.app "pair" [.pub "?conc_supi", .pub "?b"]) _ (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig «5G_aka».init_servNet.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig «5G_aka».seaf_receive_attachReq_send_air.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (Deriv.sound sig s5 (.app "pair" [.pub "?b", .app "pair" [.app "snd" [.sent 9], .app "pair" [.pub "aca", .app "pair" [.pub "confirm", .pub "?supi"]]]]) _ (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (Deriv.sound sig s6 (.app "pair" [.pub "?b", .app "pair" [.app "snd" [.sent 9], .app "pair" [.pub "aia", .app "pair" [.sent 1, .app "pair" [.app "SHA256" [.pub "?RES_star", .sent 1], .app "pair" [.pub "?K_seaf", .pub "?AUTN"]]]]]]) _ (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig «5G_aka».secureChannel_compromised_in.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig «5G_aka».receive_secure.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig «5G_aka».secureChannel_compromised_in.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig «5G_aka».receive_secure.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig «5G_aka».seaf_receive_aia_send_authReq.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig «5G_aka».seaf_receive_authResp_send_ac.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig «5G_aka».seaf_receive_aca.deep bs14 (by native_decide) (by native_decide))

theorem reachable : s14.Reachable transition := r14

theorem linear : Linear TamarinDyLean.DFact s14 := linear_of_nodup s14 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s14).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s14 «5G_aka».weakagreement_seaf_hss_noAsyKeyRev_noSupiRev_noSqnRev_noKeyRev.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s14))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s14 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem refutation : ¬ «5G_aka».weakagreement_seaf_hss_noAsyKeyRev_noSupiRev_noSqnRev_noKeyRev := fun h => TamarinDyLean.ev_false (actionAt_iff s14) (by native_decide) (((semantics_iff «5G_aka».weakagreement_seaf_hss_noAsyKeyRev_noSupiRev_noSqnRev_noKeyRev.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s14 reachable linear restrictions_hold)
end «5G_aka».Replay
