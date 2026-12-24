-- The replay of Tamarin's trace for lemma `secrecy_ue_kseaf_noChanRev_noSupiRev_noSqnRev_noAsyKeyRev` of `examples/ccs18-5G/5G-AKA-nonBindingChannel/proofs/5G_aka_attack_secrecy_ue_kseaf_noChanRev_noSupiRev_noSqnRev_noAsyKeyRev.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel.proofs._5G_aka_attack_secrecy_ue_kseaf_noChanRev_noSupiRev_noSqnRev_noAsyKeyRev.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel.proofs._5G_aka_attack_secrecy_ue_kseaf_noChanRev_noSupiRev_noSqnRev_noAsyKeyRev.ReplayModel

set_option tamarin.corpusLemmas true

namespace «5G_aka».Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def i1 : transition.Input := ⟨.isend, (.pub "1" : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"idHN", .fresh⟩, .fresh 3), (⟨"sk_HN", .fresh⟩, .fresh 2)]
def i2 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"idHN", .fresh⟩, .fresh 3), (⟨"k", .fresh⟩, .fresh 9), (⟨"sk_HN", .fresh⟩, .fresh 2), (⟨"sqn_root", .fresh⟩, .fresh 10), (⟨"supi", .fresh⟩, .fresh 8)]
def i3 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [5])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"R", .fresh⟩, .fresh 15), (⟨"idHN", .fresh⟩, .fresh 3), (⟨"k", .fresh⟩, .fresh 9), (⟨"sqn_root", .fresh⟩, .fresh 10), (⟨"supi", .fresh⟩, .fresh 8), (⟨"tid", .fresh⟩, .fresh 16), (⟨"pk_HN", .msg⟩, .app "pk" [.fresh 2])]
def i4 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [12, 6])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"R", .fresh⟩, .fresh 20), (⟨"idHN", .fresh⟩, .fresh 3), (⟨"k", .fresh⟩, .fresh 9), (⟨"sqn_root", .fresh⟩, .fresh 10), (⟨"supi", .fresh⟩, .fresh 8), (⟨"tid", .fresh⟩, .fresh 21), (⟨"pk_HN", .msg⟩, .app "pk" [.fresh 2])]
def i5 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [12, 6])⟩
def s5 : ExecTrace := runStep transition s4 i5
def i6 : transition.Input := ⟨.isend, (.app "pair" [.app "aenc" [.app "pair" [.fresh 8, .fresh 20], .app "pk" [.fresh 2]], .fresh 3] : GTerm).eval sig⟩
def s6 : ExecTrace := runStep transition s5 i6
def i7 : transition.Input := ⟨.isend, (.app "pair" [.pub "?conc_supi", .fresh 3] : GTerm).eval sig⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"idHN", .fresh⟩, .fresh 3), (⟨"k", .fresh⟩, .fresh 9), (⟨"sqn_root", .fresh⟩, .fresh 10), (⟨"supi", .fresh⟩, .fresh 8)]
def i8 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [12])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"idSN", .fresh⟩, .fresh 31)]
def i9 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"idSN", .fresh⟩, .fresh 31), (⟨"tid", .fresh⟩, .fresh 35), (⟨"SNID", .msg⟩, .app "pair" [.pub "5G", .fresh 31]), (⟨"conc_supi", .msg⟩, .app "aenc" [.app "pair" [.fresh 8, .fresh 20], .app "pk" [.fresh 2]]), (⟨"idHN", .msg⟩, .fresh 3)]
def i10 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [33, 26])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .fresh 31), (⟨"B", .msg⟩, .fresh 3), (⟨"m", .msg⟩, .app "pair" [.pub "air", .app "pair" [.app "pair" [.app "aenc" [.app "pair" [.fresh 8, .fresh 20], .app "pk" [.fresh 2]], .fresh 3], .app "pair" [.pub "5G", .fresh 31]]])]
def i11 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [38])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .fresh 31), (⟨"B", .msg⟩, .fresh 3), (⟨"m", .msg⟩, .app "pair" [.pub "air", .app "pair" [.app "pair" [.app "aenc" [.app "pair" [.fresh 8, .fresh 20], .app "pk" [.fresh 2]], .fresh 3], .app "pair" [.pub "5G", .fresh 31]]])]
def i12 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [40])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"R", .fresh⟩, .fresh 20), (⟨"RAND", .fresh⟩, .fresh 43), (⟨"idHN", .fresh⟩, .fresh 3), (⟨"k", .fresh⟩, .fresh 9), (⟨"sk_HN", .fresh⟩, .fresh 2), (⟨"sqn_root", .fresh⟩, .fresh 10), (⟨"supi", .fresh⟩, .fresh 8), (⟨"tid", .fresh⟩, .fresh 44), (⟨"SqnHSS", .msg⟩, .app "union" [.fresh 10, .pub "1"]), (⟨"count", .msg⟩, .pub "1"), (⟨"idSN", .msg⟩, .fresh 31)]
def i13 : transition.Input := ⟨.rule ⟨14, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [5, 42, 12, 14, 1])⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .fresh 3), (⟨"B", .msg⟩, .fresh 31), (⟨"m", .msg⟩, .app "pair" [.pub "aia", .app "pair" [.fresh 43, .app "pair" [.app "SHA256" [.app "KDF" [.app "pair" [.app "f3" [.fresh 9, .fresh 43], .app "f4" [.fresh 9, .fresh 43]], .app "pair" [.app "pair" [.pub "5G", .fresh 31], .app "pair" [.app "f2" [.fresh 9, .fresh 43], .fresh 43]]], .fresh 43], .app "pair" [.app "KDF" [.app "KDF" [.app "pair" [.app "f3" [.fresh 9, .fresh 43], .app "f4" [.fresh 9, .fresh 43]], .app "pair" [.app "pair" [.pub "5G", .fresh 31], .app "xor" [.app "f5" [.fresh 9, .fresh 43], .app "union" [.fresh 10, .app "union" [.pub "1", .pub "1"]]]]], .app "pair" [.pub "5G", .fresh 31]], .app "pair" [.app "xor" [.app "f5" [.fresh 9, .fresh 43], .app "union" [.fresh 10, .app "union" [.pub "1", .pub "1"]]], .app "f1" [.fresh 9, .app "pair" [.app "union" [.fresh 10, .app "union" [.pub "1", .pub "1"]], .fresh 43]]]]]]])]
def i14 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [48])⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .fresh 3), (⟨"B", .msg⟩, .fresh 31), (⟨"m", .msg⟩, .app "pair" [.pub "aia", .app "pair" [.fresh 43, .app "pair" [.app "SHA256" [.app "KDF" [.app "pair" [.app "f3" [.fresh 9, .fresh 43], .app "f4" [.fresh 9, .fresh 43]], .app "pair" [.app "pair" [.pub "5G", .fresh 31], .app "pair" [.app "f2" [.fresh 9, .fresh 43], .fresh 43]]], .fresh 43], .app "pair" [.app "KDF" [.app "KDF" [.app "pair" [.app "f3" [.fresh 9, .fresh 43], .app "f4" [.fresh 9, .fresh 43]], .app "pair" [.app "pair" [.pub "5G", .fresh 31], .app "xor" [.app "f5" [.fresh 9, .fresh 43], .app "union" [.fresh 10, .app "union" [.pub "1", .pub "1"]]]]], .app "pair" [.pub "5G", .fresh 31]], .app "pair" [.app "xor" [.app "f5" [.fresh 9, .fresh 43], .app "union" [.fresh 10, .app "union" [.pub "1", .pub "1"]]], .app "f1" [.fresh 9, .app "pair" [.app "union" [.fresh 10, .app "union" [.pub "1", .pub "1"]], .fresh 43]]]]]]])]
def i15 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [50])⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"idSN", .fresh⟩, .fresh 31), (⟨"tid", .fresh⟩, .fresh 53), (⟨"SNID", .msg⟩, .app "pair" [.pub "5G", .fresh 31]), (⟨"conc_supi", .msg⟩, .pub "?conc_supi"), (⟨"idHN", .msg⟩, .fresh 3)]
def i16 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [33, 28])⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"idSN", .fresh⟩, .fresh 31), (⟨"tid", .fresh⟩, .fresh 53), (⟨"AUTN", .msg⟩, .app "pair" [.app "xor" [.app "f5" [.fresh 9, .fresh 43], .app "union" [.fresh 10, .app "union" [.pub "1", .pub "1"]]], .app "f1" [.fresh 9, .app "pair" [.app "union" [.fresh 10, .app "union" [.pub "1", .pub "1"]], .fresh 43]]]), (⟨"HXRES_star", .msg⟩, .app "SHA256" [.app "KDF" [.app "pair" [.app "f3" [.fresh 9, .fresh 43], .app "f4" [.fresh 9, .fresh 43]], .app "pair" [.app "pair" [.pub "5G", .fresh 31], .app "pair" [.app "f2" [.fresh 9, .fresh 43], .fresh 43]]], .fresh 43]), (⟨"K_seaf", .msg⟩, .app "KDF" [.app "KDF" [.app "pair" [.app "f3" [.fresh 9, .fresh 43], .app "f4" [.fresh 9, .fresh 43]], .app "pair" [.app "pair" [.pub "5G", .fresh 31], .app "xor" [.app "f5" [.fresh 9, .fresh 43], .app "union" [.fresh 10, .app "union" [.pub "1", .pub "1"]]]]], .app "pair" [.pub "5G", .fresh 31]]), (⟨"RAND", .msg⟩, .fresh 43), (⟨"SNID", .msg⟩, .app "pair" [.pub "5G", .fresh 31]), (⟨"conc_supi", .msg⟩, .pub "?conc_supi"), (⟨"idHN", .msg⟩, .fresh 3)]
def i17 : transition.Input := ⟨.rule ⟨15, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [55, 52])⟩
def s17 : ExecTrace := runStep transition s16 i17
def i18 : transition.Input := ⟨.isend, (.app "KDF" [.app "KDF" [.app "pair" [.app "f3" [.fresh 9, .pub "?RAND"], .app "f4" [.fresh 9, .pub "?RAND"]], .app "pair" [.app "pair" [.pub "5G", .pub "?idSN"], .app "xor" [.app "f5" [.fresh 9, .pub "?RAND"], .app "union" [.fresh 10, .app "union" [.pub "?dif", .pub "1"]]]]], .app "pair" [.pub "5G", .pub "?idSN"]] : GTerm).eval sig⟩
def s18 : ExecTrace := runStep transition s17 i18
def i19 : transition.Input := ⟨.isend, (.app "pair" [.pub "?RAND", .app "pair" [.app "pair" [.app "xor" [.app "f5" [.fresh 9, .pub "?RAND"], .app "union" [.fresh 10, .app "union" [.pub "?dif", .pub "1"]]], .app "f1" [.fresh 9, .app "pair" [.app "union" [.fresh 10, .app "union" [.pub "?dif", .pub "1"]], .pub "?RAND"]]], .app "pair" [.pub "5G", .pub "?idSN"]]] : GTerm).eval sig⟩
def s19 : ExecTrace := runStep transition s18 i19
def bs20 : TamarinDyLean.Replay.Bindings := [(⟨"idHN", .fresh⟩, .fresh 3), (⟨"k", .fresh⟩, .fresh 9), (⟨"sqn_root", .fresh⟩, .fresh 10), (⟨"supi", .fresh⟩, .fresh 8), (⟨"tid", .fresh⟩, .fresh 16), (⟨"RAND", .msg⟩, .pub "?RAND"), (⟨"SqnUE", .msg⟩, .app "union" [.fresh 10, .pub "1"]), (⟨"count", .msg⟩, .pub "1"), (⟨"dif", .msg⟩, .pub "?dif"), (⟨"idSN", .msg⟩, .pub "?idSN")]
def i20 : transition.Input := ⟨.rule ⟨16, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [18, 13, 63])⟩
def s20 : ExecTrace := runStep transition s19 i20

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.pub "1") _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig «5G_aka».init_homeNet.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig «5G_aka».add_subscription.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig «5G_aka».ue_send_attachReq.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig «5G_aka».ue_send_attachReq.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (Deriv.sound sig s5 (.app "pair" [.app "fst" [.sent 24], .app "fst" [.sent 7]]) _ (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (Deriv.sound sig s6 (.app "pair" [.pub "?conc_supi", .app "fst" [.sent 7]]) _ (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig «5G_aka».reveal_Ltk_Sym.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig «5G_aka».init_servNet.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig «5G_aka».seaf_receive_attachReq_send_air.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig «5G_aka».send_secure.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig «5G_aka».receive_secure.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig «5G_aka».hss_receive_air_send_aia.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig «5G_aka».send_secure.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig «5G_aka».receive_secure.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig «5G_aka».seaf_receive_attachReq_send_air.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig «5G_aka».seaf_receive_aia_send_authReq.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (Deriv.sound sig s17 (.app "KDF" [.app "KDF" [.app "pair" [.app "f3" [.sent 30, .pub "?RAND"], .app "f4" [.sent 30, .pub "?RAND"]], .app "pair" [.app "pair" [.pub "5G", .pub "?idSN"], .app "xor" [.app "f5" [.sent 30, .pub "?RAND"], .app "union" [.elem (.app "xor" [.app "fst" [.app "fst" [.app "snd" [.sent 59]]], .app "f5" [.sent 30, .app "fst" [.sent 59]]]) (.fresh 10), .app "union" [.pub "?dif", .pub "1"]]]]], .app "pair" [.pub "5G", .pub "?idSN"]]) _ (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (Deriv.sound sig s18 (.app "pair" [.pub "?RAND", .app "pair" [.app "pair" [.app "xor" [.app "f5" [.sent 30, .pub "?RAND"], .app "union" [.elem (.app "xor" [.app "fst" [.app "fst" [.app "snd" [.sent 59]]], .app "f5" [.sent 30, .app "fst" [.sent 59]]]) (.fresh 10), .app "union" [.pub "?dif", .pub "1"]]], .app "f1" [.sent 30, .app "pair" [.app "union" [.elem (.app "xor" [.app "fst" [.app "fst" [.app "snd" [.sent 59]]], .app "f5" [.sent 30, .app "fst" [.sent 59]]]) (.fresh 10), .app "union" [.pub "?dif", .pub "1"]], .pub "?RAND"]]], .app "pair" [.pub "5G", .pub "?idSN"]]]) _ (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (TamarinDyLean.Replay.wf sig «5G_aka».ue_receive_authReq_freshness_success_send_authResp.deep bs20 (by native_decide) (by native_decide))

theorem reachable : s20.Reachable transition := r20

theorem linear : Linear TamarinDyLean.DFact s20 := linear_of_nodup s20 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s20).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s20 «5G_aka».secrecy_ue_kseaf_noChanRev_noSupiRev_noSqnRev_noAsyKeyRev.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s20))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s20 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem refutation : ¬ «5G_aka».secrecy_ue_kseaf_noChanRev_noSupiRev_noSqnRev_noAsyKeyRev := fun h => TamarinDyLean.ev_false (actionAt_iff s20) (by native_decide) (((semantics_iff «5G_aka».secrecy_ue_kseaf_noChanRev_noSupiRev_noSqnRev_noAsyKeyRev.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s20 reachable linear restrictions_hold)
end «5G_aka».Replay
