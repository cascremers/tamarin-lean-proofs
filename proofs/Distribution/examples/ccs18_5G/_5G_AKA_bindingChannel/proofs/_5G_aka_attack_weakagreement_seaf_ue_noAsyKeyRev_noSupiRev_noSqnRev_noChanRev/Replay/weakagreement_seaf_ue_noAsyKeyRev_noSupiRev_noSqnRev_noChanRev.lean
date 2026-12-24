-- The replay of Tamarin's trace for lemma `weakagreement_seaf_ue_noAsyKeyRev_noSupiRev_noSqnRev_noChanRev` of `examples/ccs18-5G/5G-AKA-bindingChannel/proofs/5G_aka_attack_weakagreement_seaf_ue_noAsyKeyRev_noSupiRev_noSqnRev_noChanRev.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.ccs18_5G._5G_AKA_bindingChannel.proofs._5G_aka_attack_weakagreement_seaf_ue_noAsyKeyRev_noSupiRev_noSqnRev_noChanRev.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.ccs18_5G._5G_AKA_bindingChannel.proofs._5G_aka_attack_weakagreement_seaf_ue_noAsyKeyRev_noSupiRev_noSqnRev_noChanRev.ReplayModel

set_option tamarin.corpusLemmas true

namespace «5G_aka».Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def i1 : transition.Input := ⟨.isend, (.pub "1" : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"idSN", .fresh⟩, .fresh 2)]
def i2 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"idHN", .fresh⟩, .fresh 7), (⟨"sk_HN", .fresh⟩, .fresh 6)]
def i3 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"idHN", .fresh⟩, .fresh 7), (⟨"k", .fresh⟩, .fresh 13), (⟨"sk_HN", .fresh⟩, .fresh 6), (⟨"sqn_root", .fresh⟩, .fresh 14), (⟨"supi", .fresh⟩, .fresh 12)]
def i4 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [9])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"idHN", .fresh⟩, .fresh 7), (⟨"k", .fresh⟩, .fresh 13), (⟨"sqn_root", .fresh⟩, .fresh 14), (⟨"supi", .fresh⟩, .fresh 12)]
def i5 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [16])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"R", .fresh⟩, .fresh 21), (⟨"idHN", .fresh⟩, .fresh 7), (⟨"k", .fresh⟩, .fresh 13), (⟨"sqn_root", .fresh⟩, .fresh 14), (⟨"supi", .fresh⟩, .fresh 12), (⟨"tid", .fresh⟩, .fresh 22), (⟨"pk_HN", .msg⟩, .app "pk" [.fresh 6])]
def i6 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [16, 10])⟩
def s6 : ExecTrace := runStep transition s5 i6
def i7 : transition.Input := ⟨.isend, (.app "pair" [.app "aenc" [.app "pair" [.fresh 12, .fresh 21], .app "pk" [.fresh 6]], .fresh 7] : GTerm).eval sig⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"cid", .fresh⟩, .fresh 29), (⟨"idSN", .fresh⟩, .fresh 2), (⟨"tid", .fresh⟩, .fresh 28), (⟨"SNID", .msg⟩, .app "pair" [.pub "5G", .fresh 2]), (⟨"conc_supi", .msg⟩, .app "aenc" [.app "pair" [.fresh 12, .fresh 21], .app "pk" [.fresh 6]]), (⟨"idHN", .msg⟩, .fresh 7)]
def i8 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [4, 27])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"cid", .fresh⟩, .fresh 29), (⟨"A", .msg⟩, .fresh 2), (⟨"B", .msg⟩, .fresh 7), (⟨"m", .msg⟩, .app "pair" [.pub "air", .app "pair" [.app "pair" [.app "aenc" [.app "pair" [.fresh 12, .fresh 21], .app "pk" [.fresh 6]], .fresh 7], .app "pair" [.pub "5G", .fresh 2]]])]
def i9 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [32])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"cid", .fresh⟩, .fresh 29), (⟨"A", .msg⟩, .fresh 2), (⟨"B", .msg⟩, .fresh 7), (⟨"m", .msg⟩, .app "pair" [.pub "air", .app "pair" [.app "pair" [.app "aenc" [.app "pair" [.fresh 12, .fresh 21], .app "pk" [.fresh 6]], .fresh 7], .app "pair" [.pub "5G", .fresh 2]]])]
def i10 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [34])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"R", .fresh⟩, .fresh 21), (⟨"RAND", .fresh⟩, .fresh 37), (⟨"cid", .fresh⟩, .fresh 29), (⟨"idHN", .fresh⟩, .fresh 7), (⟨"k", .fresh⟩, .fresh 13), (⟨"sk_HN", .fresh⟩, .fresh 6), (⟨"sqn_root", .fresh⟩, .fresh 14), (⟨"supi", .fresh⟩, .fresh 12), (⟨"tid", .fresh⟩, .fresh 38), (⟨"SqnHSS", .msg⟩, .app "union" [.fresh 14, .pub "1"]), (⟨"count", .msg⟩, .pub "1"), (⟨"idSN", .msg⟩, .fresh 2)]
def i11 : transition.Input := ⟨.rule ⟨14, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [9, 36, 16, 18, 1])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"cid", .fresh⟩, .fresh 29), (⟨"A", .msg⟩, .fresh 7), (⟨"B", .msg⟩, .fresh 2), (⟨"m", .msg⟩, .app "pair" [.pub "aia", .app "pair" [.fresh 37, .app "pair" [.app "SHA256" [.app "KDF" [.app "pair" [.app "f3" [.fresh 13, .fresh 37], .app "f4" [.fresh 13, .fresh 37]], .app "pair" [.app "pair" [.pub "5G", .fresh 2], .app "pair" [.app "f2" [.fresh 13, .fresh 37], .fresh 37]]], .fresh 37], .app "pair" [.app "KDF" [.app "KDF" [.app "pair" [.app "f3" [.fresh 13, .fresh 37], .app "f4" [.fresh 13, .fresh 37]], .app "pair" [.app "pair" [.pub "5G", .fresh 2], .app "xor" [.app "f5" [.fresh 13, .fresh 37], .app "union" [.fresh 14, .app "union" [.pub "1", .pub "1"]]]]], .app "pair" [.pub "5G", .fresh 2]], .app "pair" [.app "xor" [.app "f5" [.fresh 13, .fresh 37], .app "union" [.fresh 14, .app "union" [.pub "1", .pub "1"]]], .app "f1" [.fresh 13, .app "pair" [.app "union" [.fresh 14, .app "union" [.pub "1", .pub "1"]], .fresh 37]]]]]]])]
def i12 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [42])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"cid", .fresh⟩, .fresh 29), (⟨"A", .msg⟩, .fresh 7), (⟨"B", .msg⟩, .fresh 2), (⟨"m", .msg⟩, .app "pair" [.pub "aia", .app "pair" [.fresh 37, .app "pair" [.app "SHA256" [.app "KDF" [.app "pair" [.app "f3" [.fresh 13, .fresh 37], .app "f4" [.fresh 13, .fresh 37]], .app "pair" [.app "pair" [.pub "5G", .fresh 2], .app "pair" [.app "f2" [.fresh 13, .fresh 37], .fresh 37]]], .fresh 37], .app "pair" [.app "KDF" [.app "KDF" [.app "pair" [.app "f3" [.fresh 13, .fresh 37], .app "f4" [.fresh 13, .fresh 37]], .app "pair" [.app "pair" [.pub "5G", .fresh 2], .app "xor" [.app "f5" [.fresh 13, .fresh 37], .app "union" [.fresh 14, .app "union" [.pub "1", .pub "1"]]]]], .app "pair" [.pub "5G", .fresh 2]], .app "pair" [.app "xor" [.app "f5" [.fresh 13, .fresh 37], .app "union" [.fresh 14, .app "union" [.pub "1", .pub "1"]]], .app "f1" [.fresh 13, .app "pair" [.app "union" [.fresh 14, .app "union" [.pub "1", .pub "1"]], .fresh 37]]]]]]])]
def i13 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [44])⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"cid", .fresh⟩, .fresh 29), (⟨"idSN", .fresh⟩, .fresh 2), (⟨"tid", .fresh⟩, .fresh 28), (⟨"AUTN", .msg⟩, .app "pair" [.app "xor" [.app "f5" [.fresh 13, .fresh 37], .app "union" [.fresh 14, .app "union" [.pub "1", .pub "1"]]], .app "f1" [.fresh 13, .app "pair" [.app "union" [.fresh 14, .app "union" [.pub "1", .pub "1"]], .fresh 37]]]), (⟨"HXRES_star", .msg⟩, .app "SHA256" [.app "KDF" [.app "pair" [.app "f3" [.fresh 13, .fresh 37], .app "f4" [.fresh 13, .fresh 37]], .app "pair" [.app "pair" [.pub "5G", .fresh 2], .app "pair" [.app "f2" [.fresh 13, .fresh 37], .fresh 37]]], .fresh 37]), (⟨"K_seaf", .msg⟩, .app "KDF" [.app "KDF" [.app "pair" [.app "f3" [.fresh 13, .fresh 37], .app "f4" [.fresh 13, .fresh 37]], .app "pair" [.app "pair" [.pub "5G", .fresh 2], .app "xor" [.app "f5" [.fresh 13, .fresh 37], .app "union" [.fresh 14, .app "union" [.pub "1", .pub "1"]]]]], .app "pair" [.pub "5G", .fresh 2]]), (⟨"RAND", .msg⟩, .fresh 37), (⟨"SNID", .msg⟩, .app "pair" [.pub "5G", .fresh 2]), (⟨"conc_supi", .msg⟩, .app "aenc" [.app "pair" [.fresh 12, .fresh 21], .app "pk" [.fresh 6]]), (⟨"idHN", .msg⟩, .fresh 7)]
def i14 : transition.Input := ⟨.rule ⟨15, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [31, 46])⟩
def s14 : ExecTrace := runStep transition s13 i14
def i15 : transition.Input := ⟨.isend, (.app "KDF" [.app "pair" [.app "f3" [.fresh 13, .fresh 37], .app "f4" [.fresh 13, .fresh 37]], .app "pair" [.app "pair" [.pub "5G", .fresh 2], .app "pair" [.app "f2" [.fresh 13, .fresh 37], .fresh 37]]] : GTerm).eval sig⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"cid", .fresh⟩, .fresh 29), (⟨"idSN", .fresh⟩, .fresh 2), (⟨"tid", .fresh⟩, .fresh 28), (⟨"K_seaf", .msg⟩, .app "KDF" [.app "KDF" [.app "pair" [.app "f3" [.fresh 13, .fresh 37], .app "f4" [.fresh 13, .fresh 37]], .app "pair" [.app "pair" [.pub "5G", .fresh 2], .app "xor" [.app "f5" [.fresh 13, .fresh 37], .app "union" [.fresh 14, .app "union" [.pub "1", .pub "1"]]]]], .app "pair" [.pub "5G", .fresh 2]]), (⟨"RAND", .msg⟩, .fresh 37), (⟨"RES_star", .msg⟩, .app "KDF" [.app "pair" [.app "f3" [.fresh 13, .fresh 37], .app "f4" [.fresh 13, .fresh 37]], .app "pair" [.app "pair" [.pub "5G", .fresh 2], .app "pair" [.app "f2" [.fresh 13, .fresh 37], .fresh 37]]]), (⟨"SNID", .msg⟩, .app "pair" [.pub "5G", .fresh 2]), (⟨"conc_supi", .msg⟩, .app "aenc" [.app "pair" [.fresh 12, .fresh 21], .app "pk" [.fresh 6]]), (⟨"idHN", .msg⟩, .fresh 7)]
def i16 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [48, 51])⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"cid", .fresh⟩, .fresh 29), (⟨"A", .msg⟩, .fresh 2), (⟨"B", .msg⟩, .fresh 7), (⟨"m", .msg⟩, .app "pair" [.pub "ac", .app "pair" [.app "KDF" [.app "pair" [.app "f3" [.fresh 13, .fresh 37], .app "f4" [.fresh 13, .fresh 37]], .app "pair" [.app "pair" [.pub "5G", .fresh 2], .app "pair" [.app "f2" [.fresh 13, .fresh 37], .fresh 37]]], .app "pair" [.app "pair" [.app "aenc" [.app "pair" [.fresh 12, .fresh 21], .app "pk" [.fresh 6]], .fresh 7], .app "pair" [.pub "5G", .fresh 2]]]])]
def i17 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [54])⟩
def s17 : ExecTrace := runStep transition s16 i17
def bs18 : TamarinDyLean.Replay.Bindings := [(⟨"cid", .fresh⟩, .fresh 29), (⟨"A", .msg⟩, .fresh 2), (⟨"B", .msg⟩, .fresh 7), (⟨"m", .msg⟩, .app "pair" [.pub "ac", .app "pair" [.app "KDF" [.app "pair" [.app "f3" [.fresh 13, .fresh 37], .app "f4" [.fresh 13, .fresh 37]], .app "pair" [.app "pair" [.pub "5G", .fresh 2], .app "pair" [.app "f2" [.fresh 13, .fresh 37], .fresh 37]]], .app "pair" [.app "pair" [.app "aenc" [.app "pair" [.fresh 12, .fresh 21], .app "pk" [.fresh 6]], .fresh 7], .app "pair" [.pub "5G", .fresh 2]]]])]
def i18 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [56])⟩
def s18 : ExecTrace := runStep transition s17 i18
def bs19 : TamarinDyLean.Replay.Bindings := [(⟨"RAND", .fresh⟩, .fresh 37), (⟨"cid", .fresh⟩, .fresh 29), (⟨"idHN", .fresh⟩, .fresh 7), (⟨"k", .fresh⟩, .fresh 13), (⟨"sk_HN", .fresh⟩, .fresh 6), (⟨"sqn_root", .fresh⟩, .fresh 14), (⟨"supi", .fresh⟩, .fresh 12), (⟨"tid", .fresh⟩, .fresh 38), (⟨"Sqn", .msg⟩, .app "union" [.fresh 14, .app "union" [.pub "1", .pub "1"]]), (⟨"XRES_star", .msg⟩, .app "KDF" [.app "pair" [.app "f3" [.fresh 13, .fresh 37], .app "f4" [.fresh 13, .fresh 37]], .app "pair" [.app "pair" [.pub "5G", .fresh 2], .app "pair" [.app "f2" [.fresh 13, .fresh 37], .fresh 37]]]), (⟨"idSN", .msg⟩, .fresh 2), (⟨"suci", .msg⟩, .app "pair" [.app "aenc" [.app "pair" [.fresh 12, .fresh 21], .app "pk" [.fresh 6]], .fresh 7])]
def i19 : transition.Input := ⟨.rule ⟨20, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs19, [40, 58])⟩
def s19 : ExecTrace := runStep transition s18 i19
def bs20 : TamarinDyLean.Replay.Bindings := [(⟨"cid", .fresh⟩, .fresh 29), (⟨"A", .msg⟩, .fresh 7), (⟨"B", .msg⟩, .fresh 2), (⟨"m", .msg⟩, .app "pair" [.pub "aca", .app "pair" [.pub "confirm", .fresh 12]])]
def i20 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [60])⟩
def s20 : ExecTrace := runStep transition s19 i20
def bs21 : TamarinDyLean.Replay.Bindings := [(⟨"cid", .fresh⟩, .fresh 29), (⟨"A", .msg⟩, .fresh 7), (⟨"B", .msg⟩, .fresh 2), (⟨"m", .msg⟩, .app "pair" [.pub "aca", .app "pair" [.pub "confirm", .fresh 12]])]
def i21 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs21, [62])⟩
def s21 : ExecTrace := runStep transition s20 i21
def bs22 : TamarinDyLean.Replay.Bindings := [(⟨"RAND", .fresh⟩, .fresh 37), (⟨"cid", .fresh⟩, .fresh 29), (⟨"idSN", .fresh⟩, .fresh 2), (⟨"tid", .fresh⟩, .fresh 28), (⟨"K_seaf", .msg⟩, .app "KDF" [.app "KDF" [.app "pair" [.app "f3" [.fresh 13, .fresh 37], .app "f4" [.fresh 13, .fresh 37]], .app "pair" [.app "pair" [.pub "5G", .fresh 2], .app "xor" [.app "f5" [.fresh 13, .fresh 37], .app "union" [.fresh 14, .app "union" [.pub "1", .pub "1"]]]]], .app "pair" [.pub "5G", .fresh 2]]), (⟨"RES_star", .msg⟩, .app "KDF" [.app "pair" [.app "f3" [.fresh 13, .fresh 37], .app "f4" [.fresh 13, .fresh 37]], .app "pair" [.app "pair" [.pub "5G", .fresh 2], .app "pair" [.app "f2" [.fresh 13, .fresh 37], .fresh 37]]]), (⟨"conc_supi", .msg⟩, .app "aenc" [.app "pair" [.fresh 12, .fresh 21], .app "pk" [.fresh 6]]), (⟨"idHN", .msg⟩, .fresh 7), (⟨"supi", .msg⟩, .fresh 12)]
def i22 : transition.Input := ⟨.rule ⟨21, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs22, [53, 64])⟩
def s22 : ExecTrace := runStep transition s21 i22

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.pub "1") _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig «5G_aka».init_servNet.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig «5G_aka».init_homeNet.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig «5G_aka».add_subscription.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig «5G_aka».reveal_Ltk_Sym.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig «5G_aka».ue_send_attachReq.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (Deriv.sound sig s6 (.app "pair" [.app "fst" [.sent 25], .app "fst" [.sent 11]]) _ (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig «5G_aka».seaf_receive_attachReq_send_air.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig «5G_aka».send_secure.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig «5G_aka».receive_secure.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig «5G_aka».hss_receive_air_send_aia.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig «5G_aka».send_secure.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig «5G_aka».receive_secure.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig «5G_aka».seaf_receive_aia_send_authReq.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (Deriv.sound sig s14 (.app "KDF" [.app "pair" [.app "f3" [.sent 20, .app "fst" [.sent 49]], .app "f4" [.sent 20, .app "fst" [.sent 49]]], .app "pair" [.app "pair" [.pub "5G", .app "snd" [.sent 5]], .app "pair" [.app "f2" [.sent 20, .app "fst" [.sent 49]], .app "fst" [.sent 49]]]]) _ (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig «5G_aka».seaf_receive_authResp_send_ac.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig «5G_aka».send_secure.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (TamarinDyLean.Replay.wf sig «5G_aka».receive_secure.deep bs18 (by native_decide) (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (TamarinDyLean.Replay.wf sig «5G_aka».hss_receive_ac_send_aca.deep bs19 (by native_decide) (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (TamarinDyLean.Replay.wf sig «5G_aka».send_secure.deep bs20 (by native_decide) (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (TamarinDyLean.Replay.wf sig «5G_aka».receive_secure.deep bs21 (by native_decide) (by native_decide))
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (TamarinDyLean.Replay.wf sig «5G_aka».seaf_receive_aca.deep bs22 (by native_decide) (by native_decide))

theorem reachable : s22.Reachable transition := r22

theorem linear : Linear TamarinDyLean.DFact s22 := linear_of_nodup s22 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s22).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s22 «5G_aka».weakagreement_seaf_ue_noAsyKeyRev_noSupiRev_noSqnRev_noChanRev.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s22))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s22 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem refutation : ¬ «5G_aka».weakagreement_seaf_ue_noAsyKeyRev_noSupiRev_noSqnRev_noChanRev := fun h => TamarinDyLean.ev_false (actionAt_iff s22) (by native_decide) (((semantics_iff «5G_aka».weakagreement_seaf_ue_noAsyKeyRev_noSupiRev_noSqnRev_noChanRev.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s22 reachable linear restrictions_hold)
end «5G_aka».Replay
