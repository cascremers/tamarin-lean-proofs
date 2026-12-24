-- Adapted from Distribution/examples/ccs18_5G/_5G_AKA_nonBindingChannel/_5G_AKA/AKADesyncProofs.lean.
/-
  The witness of `executability_desync` (exists-trace) of
  `examples/ccs18-5G/5G-AKA-bindingChannel/5G_AKA_fix.spthy`, on the trace of the replay (24 steps: the UE's sequence number runs ahead, the UE rejects the HSS's
  challenge as not fresh, and the HSS resynchronises). The replay cannot prove it: the restriction
  `greater_or_equal_than` (`not (Ex z. x + z = y)`, multisets) has no decidable evaluation, so here it
  is proven directly on the trace: its one `Greater_Or_Equal_Than(x, y)` has `x = '1' + '1' + '1' +
  sqn_root` (four elements) and `y = '1' + '1' + sqn_root` (three), and `x + z` has at least the
  elements of `x`. `subscribe_once` holds as the trace has one `Subscribe`. The formula is evaluated
  as by the replay; its `not (Ex #j. K(sqn_root)@j)` is about the actions `K(m)` of the attacker's
  `isend` steps (Tamarin's `K`), which the trace's list of actions decides.
-/
import Distribution.examples.ccs18_5G._5G_AKA_bindingChannel._5G_AKA_fix.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.ProtocolProofs.Multiset

open DY Tamarin
open Tamarin.Notation

namespace «5G_aka_fix»

namespace Desync

def s0 : ExecTrace := Trace.empty
theorem r0 : s0.Reachable transition := .base
def i1 : transition.Input := ⟨.isend, (.pub "1" : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.pub "1") _ (by native_decide))
def i2 : transition.Input := ⟨.isend, (.app "union" [.pub "1", .pub "1"] : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.app "union" [.pub "1", .pub "1"]) _ (by native_decide))
def i3 : transition.Input := ⟨.isend, (.app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]] : GTerm).eval sig⟩
def s3 : ExecTrace := runStep transition s2 i3
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (Deriv.sound sig s2 (.app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]) _ (by native_decide))
def i4 : transition.Input := ⟨.isend, (.app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]] : GTerm).eval sig⟩
def s4 : ExecTrace := runStep transition s3 i4
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (Deriv.sound sig s3 (.app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]) _ (by native_decide))
def i5 : transition.Input := ⟨.rule ⟨5, by decide⟩, ((⟨⟩ : init_homeNet.Vars), [])⟩
def s5 : ExecTrace := runStep transition s4 i5
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (trivial)
def i6 : transition.Input := ⟨.rule ⟨6, by decide⟩, (({ idHN := (.fresh 9 : GTerm).eval sig, sk_HN := (.fresh 8 : GTerm).eval sig } : add_subscription.Vars), [11])⟩
def s6 : ExecTrace := runStep transition s5 i6
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (⟨(by native_decide : Tamarin.isFresh ((.fresh 9 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 8 : GTerm).eval sig) = true)⟩)
def i7 : transition.Input := ⟨.rule ⟨12, by decide⟩, (({ supi := (.fresh 14 : GTerm).eval sig, idHN := (.fresh 9 : GTerm).eval sig, k := (.fresh 15 : GTerm).eval sig, sqn_root := (.fresh 16 : GTerm).eval sig, pk_HN := (.app "pk" [.fresh 8] : GTerm).eval sig } : ue_send_attachReq.Vars), [18, 12])⟩
def s7 : ExecTrace := runStep transition s6 i7
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (⟨(by native_decide : Tamarin.isFresh ((.fresh 14 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 9 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 15 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 16 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.app "pk" [.fresh 8]) (by native_decide)⟩)
def i8 : transition.Input := ⟨.rule ⟨11, by decide⟩, (({ supi := (.fresh 14 : GTerm).eval sig, idHN := (.fresh 9 : GTerm).eval sig, Sqn := (.app "union" [.fresh 16, .pub "1"] : GTerm).eval sig, sqn_root := (.fresh 16 : GTerm).eval sig, count := (.pub "1" : GTerm).eval sig, m := (.app "union" [.pub "1", .pub "1"] : GTerm).eval sig } : ue_sqn_increase.Vars), [19, 3])⟩
def s8 : ExecTrace := runStep transition s7 i8
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (⟨(by native_decide : Tamarin.isFresh ((.fresh 14 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 9 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.app "union" [.fresh 16, .pub "1"]) (by native_decide), (by native_decide : Tamarin.isFresh ((.fresh 16 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.pub "1") (by native_decide), GTerm.isNormal_eval sig (.app "union" [.pub "1", .pub "1"]) (by native_decide)⟩)
def i9 : transition.Input := ⟨.isend, (.app "pair" [.app "aenc" [.app "pair" [.fresh 14, .fresh 21], .app "pk" [.fresh 8]], .fresh 9] : GTerm).eval sig⟩
def s9 : ExecTrace := runStep transition s8 i9
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (Deriv.sound sig s8 (.app "pair" [.app "fst" [.sent 25], .app "fst" [.sent 13]]) _ (by native_decide))
def i10 : transition.Input := ⟨.rule ⟨4, by decide⟩, ((⟨⟩ : init_servNet.Vars), [])⟩
def s10 : ExecTrace := runStep transition s9 i10
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (trivial)
def i11 : transition.Input := ⟨.rule ⟨13, by decide⟩, (({ idSN := (.fresh 30 : GTerm).eval sig, SNID := (.app "pair" [.pub "5G", .fresh 30] : GTerm).eval sig, conc_supi := (.app "aenc" [.app "pair" [.fresh 14, .fresh 21], .app "pk" [.fresh 8]] : GTerm).eval sig, idHN := (.fresh 9 : GTerm).eval sig } : seaf_receive_attachReq_send_air.Vars), [32, 29])⟩
def s11 : ExecTrace := runStep transition s10 i11
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (⟨(by native_decide : Tamarin.isFresh ((.fresh 30 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.app "pair" [.pub "5G", .fresh 30]) (by native_decide), GTerm.isNormal_eval sig (.app "aenc" [.app "pair" [.fresh 14, .fresh 21], .app "pk" [.fresh 8]]) (by native_decide), GTerm.isNormal_eval sig (.fresh 9) (by native_decide)⟩)
def i12 : transition.Input := ⟨.rule ⟨0, by decide⟩, (({ cid := (.fresh 35 : GTerm).eval sig, A := (.fresh 30 : GTerm).eval sig, B := (.fresh 9 : GTerm).eval sig, m := (.app "pair" [.pub "air", .app "pair" [.app "pair" [.app "aenc" [.app "pair" [.fresh 14, .fresh 21], .app "pk" [.fresh 8]], .fresh 9], .app "pair" [.pub "5G", .fresh 30]]] : GTerm).eval sig } : send_secure.Vars), [38])⟩
def s12 : ExecTrace := runStep transition s11 i12
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (⟨(by native_decide : Tamarin.isFresh ((.fresh 35 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.fresh 30) (by native_decide), GTerm.isNormal_eval sig (.fresh 9) (by native_decide), GTerm.isNormal_eval sig (.app "pair" [.pub "air", .app "pair" [.app "pair" [.app "aenc" [.app "pair" [.fresh 14, .fresh 21], .app "pk" [.fresh 8]], .fresh 9], .app "pair" [.pub "5G", .fresh 30]]]) (by native_decide)⟩)
def i13 : transition.Input := ⟨.rule ⟨1, by decide⟩, (({ cid := (.fresh 35 : GTerm).eval sig, A := (.fresh 30 : GTerm).eval sig, B := (.fresh 9 : GTerm).eval sig, m := (.app "pair" [.pub "air", .app "pair" [.app "pair" [.app "aenc" [.app "pair" [.fresh 14, .fresh 21], .app "pk" [.fresh 8]], .fresh 9], .app "pair" [.pub "5G", .fresh 30]]] : GTerm).eval sig } : receive_secure.Vars), [40])⟩
def s13 : ExecTrace := runStep transition s12 i13
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (⟨(by native_decide : Tamarin.isFresh ((.fresh 35 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.fresh 30) (by native_decide), GTerm.isNormal_eval sig (.fresh 9) (by native_decide), GTerm.isNormal_eval sig (.app "pair" [.pub "air", .app "pair" [.app "pair" [.app "aenc" [.app "pair" [.fresh 14, .fresh 21], .app "pk" [.fresh 8]], .fresh 9], .app "pair" [.pub "5G", .fresh 30]]]) (by native_decide)⟩)
def i14 : transition.Input := ⟨.rule ⟨14, by decide⟩, (({ idHN := (.fresh 9 : GTerm).eval sig, sk_HN := (.fresh 8 : GTerm).eval sig, cid := (.fresh 35 : GTerm).eval sig, idSN := (.fresh 30 : GTerm).eval sig, supi := (.fresh 14 : GTerm).eval sig, R := (.fresh 21 : GTerm).eval sig, k := (.fresh 15 : GTerm).eval sig, sqn_root := (.fresh 16 : GTerm).eval sig, SqnHSS := (.app "union" [.fresh 16, .pub "1"] : GTerm).eval sig, count := (.pub "1" : GTerm).eval sig } : hss_receive_air_send_aia.Vars), [11, 42, 18, 20, 1])⟩
def s14 : ExecTrace := runStep transition s13 i14
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (⟨(by native_decide : Tamarin.isFresh ((.fresh 9 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 8 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 35 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.fresh 30) (by native_decide), (by native_decide : Tamarin.isFresh ((.fresh 14 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 21 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 15 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 16 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.app "union" [.fresh 16, .pub "1"]) (by native_decide), GTerm.isNormal_eval sig (.pub "1") (by native_decide)⟩)
def i15 : transition.Input := ⟨.rule ⟨0, by decide⟩, (({ cid := (.fresh 35 : GTerm).eval sig, A := (.fresh 9 : GTerm).eval sig, B := (.fresh 30 : GTerm).eval sig, m := (.app "pair" [.pub "aia", .app "pair" [.fresh 43, .app "pair" [.app "SHA256" [.app "KDF" [.app "pair" [.app "f3" [.fresh 15, .fresh 43], .app "f4" [.fresh 15, .fresh 43]], .app "pair" [.app "pair" [.pub "5G", .fresh 30], .app "pair" [.app "f2" [.fresh 15, .fresh 43], .fresh 43]]], .fresh 43], .app "pair" [.app "KDF" [.app "KDF" [.app "pair" [.app "f3" [.fresh 15, .fresh 43], .app "f4" [.fresh 15, .fresh 43]], .app "pair" [.app "pair" [.pub "5G", .fresh 30], .app "xor" [.app "f5" [.fresh 15, .fresh 43], .app "union" [.fresh 16, .app "union" [.pub "1", .pub "1"]]]]], .app "pair" [.pub "5G", .fresh 30]], .app "pair" [.app "xor" [.app "f5" [.fresh 15, .fresh 43], .app "union" [.fresh 16, .app "union" [.pub "1", .pub "1"]]], .app "f1" [.fresh 15, .app "pair" [.app "union" [.fresh 16, .app "union" [.pub "1", .pub "1"]], .app "pair" [.fresh 43, .app "pair" [.pub "5G", .fresh 30]]]]]]]]] : GTerm).eval sig } : send_secure.Vars), [48])⟩
def s15 : ExecTrace := runStep transition s14 i15
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (⟨(by native_decide : Tamarin.isFresh ((.fresh 35 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.fresh 9) (by native_decide), GTerm.isNormal_eval sig (.fresh 30) (by native_decide), GTerm.isNormal_eval sig (.app "pair" [.pub "aia", .app "pair" [.fresh 43, .app "pair" [.app "SHA256" [.app "KDF" [.app "pair" [.app "f3" [.fresh 15, .fresh 43], .app "f4" [.fresh 15, .fresh 43]], .app "pair" [.app "pair" [.pub "5G", .fresh 30], .app "pair" [.app "f2" [.fresh 15, .fresh 43], .fresh 43]]], .fresh 43], .app "pair" [.app "KDF" [.app "KDF" [.app "pair" [.app "f3" [.fresh 15, .fresh 43], .app "f4" [.fresh 15, .fresh 43]], .app "pair" [.app "pair" [.pub "5G", .fresh 30], .app "xor" [.app "f5" [.fresh 15, .fresh 43], .app "union" [.fresh 16, .app "union" [.pub "1", .pub "1"]]]]], .app "pair" [.pub "5G", .fresh 30]], .app "pair" [.app "xor" [.app "f5" [.fresh 15, .fresh 43], .app "union" [.fresh 16, .app "union" [.pub "1", .pub "1"]]], .app "f1" [.fresh 15, .app "pair" [.app "union" [.fresh 16, .app "union" [.pub "1", .pub "1"]], .app "pair" [.fresh 43, .app "pair" [.pub "5G", .fresh 30]]]]]]]]]) (by native_decide)⟩)
def i16 : transition.Input := ⟨.rule ⟨1, by decide⟩, (({ cid := (.fresh 35 : GTerm).eval sig, A := (.fresh 9 : GTerm).eval sig, B := (.fresh 30 : GTerm).eval sig, m := (.app "pair" [.pub "aia", .app "pair" [.fresh 43, .app "pair" [.app "SHA256" [.app "KDF" [.app "pair" [.app "f3" [.fresh 15, .fresh 43], .app "f4" [.fresh 15, .fresh 43]], .app "pair" [.app "pair" [.pub "5G", .fresh 30], .app "pair" [.app "f2" [.fresh 15, .fresh 43], .fresh 43]]], .fresh 43], .app "pair" [.app "KDF" [.app "KDF" [.app "pair" [.app "f3" [.fresh 15, .fresh 43], .app "f4" [.fresh 15, .fresh 43]], .app "pair" [.app "pair" [.pub "5G", .fresh 30], .app "xor" [.app "f5" [.fresh 15, .fresh 43], .app "union" [.fresh 16, .app "union" [.pub "1", .pub "1"]]]]], .app "pair" [.pub "5G", .fresh 30]], .app "pair" [.app "xor" [.app "f5" [.fresh 15, .fresh 43], .app "union" [.fresh 16, .app "union" [.pub "1", .pub "1"]]], .app "f1" [.fresh 15, .app "pair" [.app "union" [.fresh 16, .app "union" [.pub "1", .pub "1"]], .app "pair" [.fresh 43, .app "pair" [.pub "5G", .fresh 30]]]]]]]]] : GTerm).eval sig } : receive_secure.Vars), [50])⟩
def s16 : ExecTrace := runStep transition s15 i16
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (⟨(by native_decide : Tamarin.isFresh ((.fresh 35 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.fresh 9) (by native_decide), GTerm.isNormal_eval sig (.fresh 30) (by native_decide), GTerm.isNormal_eval sig (.app "pair" [.pub "aia", .app "pair" [.fresh 43, .app "pair" [.app "SHA256" [.app "KDF" [.app "pair" [.app "f3" [.fresh 15, .fresh 43], .app "f4" [.fresh 15, .fresh 43]], .app "pair" [.app "pair" [.pub "5G", .fresh 30], .app "pair" [.app "f2" [.fresh 15, .fresh 43], .fresh 43]]], .fresh 43], .app "pair" [.app "KDF" [.app "KDF" [.app "pair" [.app "f3" [.fresh 15, .fresh 43], .app "f4" [.fresh 15, .fresh 43]], .app "pair" [.app "pair" [.pub "5G", .fresh 30], .app "xor" [.app "f5" [.fresh 15, .fresh 43], .app "union" [.fresh 16, .app "union" [.pub "1", .pub "1"]]]]], .app "pair" [.pub "5G", .fresh 30]], .app "pair" [.app "xor" [.app "f5" [.fresh 15, .fresh 43], .app "union" [.fresh 16, .app "union" [.pub "1", .pub "1"]]], .app "f1" [.fresh 15, .app "pair" [.app "union" [.fresh 16, .app "union" [.pub "1", .pub "1"]], .app "pair" [.fresh 43, .app "pair" [.pub "5G", .fresh 30]]]]]]]]]) (by native_decide)⟩)
def i17 : transition.Input := ⟨.rule ⟨15, by decide⟩, (({ tid := (.fresh 34 : GTerm).eval sig, idSN := (.fresh 30 : GTerm).eval sig, SNID := (.app "pair" [.pub "5G", .fresh 30] : GTerm).eval sig, conc_supi := (.app "aenc" [.app "pair" [.fresh 14, .fresh 21], .app "pk" [.fresh 8]] : GTerm).eval sig, idHN := (.fresh 9 : GTerm).eval sig, cid := (.fresh 35 : GTerm).eval sig, RAND := (.fresh 43 : GTerm).eval sig, HXRES_star := (.app "SHA256" [.app "KDF" [.app "pair" [.app "f3" [.fresh 15, .fresh 43], .app "f4" [.fresh 15, .fresh 43]], .app "pair" [.app "pair" [.pub "5G", .fresh 30], .app "pair" [.app "f2" [.fresh 15, .fresh 43], .fresh 43]]], .fresh 43] : GTerm).eval sig, K_seaf := (.app "KDF" [.app "KDF" [.app "pair" [.app "f3" [.fresh 15, .fresh 43], .app "f4" [.fresh 15, .fresh 43]], .app "pair" [.app "pair" [.pub "5G", .fresh 30], .app "xor" [.app "f5" [.fresh 15, .fresh 43], .app "union" [.fresh 16, .app "union" [.pub "1", .pub "1"]]]]], .app "pair" [.pub "5G", .fresh 30]] : GTerm).eval sig, AUTN := (.app "pair" [.app "xor" [.app "f5" [.fresh 15, .fresh 43], .app "union" [.fresh 16, .app "union" [.pub "1", .pub "1"]]], .app "f1" [.fresh 15, .app "pair" [.app "union" [.fresh 16, .app "union" [.pub "1", .pub "1"]], .app "pair" [.fresh 43, .app "pair" [.pub "5G", .fresh 30]]]]] : GTerm).eval sig } : seaf_receive_aia_send_authReq.Vars), [37, 52])⟩
def s17 : ExecTrace := runStep transition s16 i17
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (⟨(by native_decide : Tamarin.isFresh ((.fresh 34 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 30 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.app "pair" [.pub "5G", .fresh 30]) (by native_decide), GTerm.isNormal_eval sig (.app "aenc" [.app "pair" [.fresh 14, .fresh 21], .app "pk" [.fresh 8]]) (by native_decide), GTerm.isNormal_eval sig (.fresh 9) (by native_decide), (by native_decide : Tamarin.isFresh ((.fresh 35 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.fresh 43) (by native_decide), GTerm.isNormal_eval sig (.app "SHA256" [.app "KDF" [.app "pair" [.app "f3" [.fresh 15, .fresh 43], .app "f4" [.fresh 15, .fresh 43]], .app "pair" [.app "pair" [.pub "5G", .fresh 30], .app "pair" [.app "f2" [.fresh 15, .fresh 43], .fresh 43]]], .fresh 43]) (by native_decide), GTerm.isNormal_eval sig (.app "KDF" [.app "KDF" [.app "pair" [.app "f3" [.fresh 15, .fresh 43], .app "f4" [.fresh 15, .fresh 43]], .app "pair" [.app "pair" [.pub "5G", .fresh 30], .app "xor" [.app "f5" [.fresh 15, .fresh 43], .app "union" [.fresh 16, .app "union" [.pub "1", .pub "1"]]]]], .app "pair" [.pub "5G", .fresh 30]]) (by native_decide), GTerm.isNormal_eval sig (.app "pair" [.app "xor" [.app "f5" [.fresh 15, .fresh 43], .app "union" [.fresh 16, .app "union" [.pub "1", .pub "1"]]], .app "f1" [.fresh 15, .app "pair" [.app "union" [.fresh 16, .app "union" [.pub "1", .pub "1"]], .app "pair" [.fresh 43, .app "pair" [.pub "5G", .fresh 30]]]]]) (by native_decide)⟩)
def i18 : transition.Input := ⟨.isend, (.app "pair" [.fresh 43, .app "pair" [.app "pair" [.app "xor" [.app "f5" [.fresh 15, .fresh 43], .app "union" [.fresh 16, .app "union" [.pub "1", .pub "1"]]], .app "f1" [.fresh 15, .app "pair" [.app "union" [.fresh 16, .app "union" [.pub "1", .pub "1"]], .app "pair" [.fresh 43, .app "pair" [.pub "5G", .fresh 30]]]]], .app "pair" [.pub "5G", .fresh 30]]] : GTerm).eval sig⟩
def s18 : ExecTrace := runStep transition s17 i18
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (Deriv.sound sig s17 (.app "pair" [.app "fst" [.sent 55], .app "pair" [.app "pair" [.app "fst" [.app "fst" [.app "snd" [.sent 55]]], .app "snd" [.app "fst" [.app "snd" [.sent 55]]]], .app "pair" [.pub "5G", .app "snd" [.sent 33]]]]) _ (by native_decide))
def i19 : transition.Input := ⟨.rule ⟨17, by decide⟩, (({ tid := (.fresh 22 : GTerm).eval sig, supi := (.fresh 14 : GTerm).eval sig, idHN := (.fresh 9 : GTerm).eval sig, k := (.fresh 15 : GTerm).eval sig, sqn_root := (.fresh 16 : GTerm).eval sig, SqnUE := (.app "union" [.fresh 16, .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]] : GTerm).eval sig, count := (.app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]] : GTerm).eval sig, RAND := (.fresh 43 : GTerm).eval sig, SqnHSS := (.app "union" [.fresh 16, .app "union" [.pub "1", .pub "1"]] : GTerm).eval sig, idSN := (.fresh 30 : GTerm).eval sig } : ue_receive_authReq_fail_freshness_send_sync_failure.Vars), [24, 27, 57, 7])⟩
def s19 : ExecTrace := runStep transition s18 i19
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (⟨(by native_decide : Tamarin.isFresh ((.fresh 22 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 14 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 9 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 15 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 16 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.app "union" [.fresh 16, .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]) (by native_decide), GTerm.isNormal_eval sig (.app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]) (by native_decide), GTerm.isNormal_eval sig (.fresh 43) (by native_decide), GTerm.isNormal_eval sig (.app "union" [.fresh 16, .app "union" [.pub "1", .pub "1"]]) (by native_decide), GTerm.isNormal_eval sig (.fresh 30) (by native_decide)⟩)
def i20 : transition.Input := ⟨.isend, (.app "pair" [.app "xor" [.app "f5_star" [.fresh 15, .fresh 43], .app "union" [.fresh 16, .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]], .app "f1_star" [.fresh 15, .app "pair" [.app "union" [.fresh 16, .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]], .fresh 43]]] : GTerm).eval sig⟩
def s20 : ExecTrace := runStep transition s19 i20
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (Deriv.sound sig s19 (.app "pair" [.app "fst" [.sent 60], .app "snd" [.sent 60]]) _ (by native_decide))
def i21 : transition.Input := ⟨.rule ⟨19, by decide⟩, (({ tid := (.fresh 34 : GTerm).eval sig, idSN := (.fresh 30 : GTerm).eval sig, SNID := (.app "pair" [.pub "5G", .fresh 30] : GTerm).eval sig, conc_supi := (.app "aenc" [.app "pair" [.fresh 14, .fresh 21], .app "pk" [.fresh 8]] : GTerm).eval sig, idHN := (.fresh 9 : GTerm).eval sig, RAND := (.fresh 43 : GTerm).eval sig, HXRES_star := (.app "SHA256" [.app "KDF" [.app "pair" [.app "f3" [.fresh 15, .fresh 43], .app "f4" [.fresh 15, .fresh 43]], .app "pair" [.app "pair" [.pub "5G", .fresh 30], .app "pair" [.app "f2" [.fresh 15, .fresh 43], .fresh 43]]], .fresh 43] : GTerm).eval sig, K_seaf := (.app "KDF" [.app "KDF" [.app "pair" [.app "f3" [.fresh 15, .fresh 43], .app "f4" [.fresh 15, .fresh 43]], .app "pair" [.app "pair" [.pub "5G", .fresh 30], .app "xor" [.app "f5" [.fresh 15, .fresh 43], .app "union" [.fresh 16, .app "union" [.pub "1", .pub "1"]]]]], .app "pair" [.pub "5G", .fresh 30]] : GTerm).eval sig, cid := (.fresh 35 : GTerm).eval sig, SqnUEXorAKS := (.app "xor" [.app "f5_star" [.fresh 15, .fresh 43], .app "union" [.fresh 16, .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]] : GTerm).eval sig, MACS := (.app "f1_star" [.fresh 15, .app "pair" [.app "union" [.fresh 16, .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]], .fresh 43]] : GTerm).eval sig } : seaf_receive_syncFailure_send_authSync.Vars), [54, 62])⟩
def s21 : ExecTrace := runStep transition s20 i21
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (⟨(by native_decide : Tamarin.isFresh ((.fresh 34 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 30 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.app "pair" [.pub "5G", .fresh 30]) (by native_decide), GTerm.isNormal_eval sig (.app "aenc" [.app "pair" [.fresh 14, .fresh 21], .app "pk" [.fresh 8]]) (by native_decide), GTerm.isNormal_eval sig (.fresh 9) (by native_decide), GTerm.isNormal_eval sig (.fresh 43) (by native_decide), GTerm.isNormal_eval sig (.app "SHA256" [.app "KDF" [.app "pair" [.app "f3" [.fresh 15, .fresh 43], .app "f4" [.fresh 15, .fresh 43]], .app "pair" [.app "pair" [.pub "5G", .fresh 30], .app "pair" [.app "f2" [.fresh 15, .fresh 43], .fresh 43]]], .fresh 43]) (by native_decide), GTerm.isNormal_eval sig (.app "KDF" [.app "KDF" [.app "pair" [.app "f3" [.fresh 15, .fresh 43], .app "f4" [.fresh 15, .fresh 43]], .app "pair" [.app "pair" [.pub "5G", .fresh 30], .app "xor" [.app "f5" [.fresh 15, .fresh 43], .app "union" [.fresh 16, .app "union" [.pub "1", .pub "1"]]]]], .app "pair" [.pub "5G", .fresh 30]]) (by native_decide), (by native_decide : Tamarin.isFresh ((.fresh 35 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.app "xor" [.app "f5_star" [.fresh 15, .fresh 43], .app "union" [.fresh 16, .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]]) (by native_decide), GTerm.isNormal_eval sig (.app "f1_star" [.fresh 15, .app "pair" [.app "union" [.fresh 16, .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]], .fresh 43]]) (by native_decide)⟩)
def i22 : transition.Input := ⟨.rule ⟨0, by decide⟩, (({ cid := (.fresh 35 : GTerm).eval sig, A := (.fresh 30 : GTerm).eval sig, B := (.fresh 9 : GTerm).eval sig, m := (.app "pair" [.pub "resync", .app "pair" [.fresh 43, .app "pair" [.app "xor" [.app "f5_star" [.fresh 15, .fresh 43], .app "union" [.fresh 16, .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]], .app "f1_star" [.fresh 15, .app "pair" [.app "union" [.fresh 16, .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]], .fresh 43]]]]] : GTerm).eval sig } : send_secure.Vars), [64])⟩
def s22 : ExecTrace := runStep transition s21 i22
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (⟨(by native_decide : Tamarin.isFresh ((.fresh 35 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.fresh 30) (by native_decide), GTerm.isNormal_eval sig (.fresh 9) (by native_decide), GTerm.isNormal_eval sig (.app "pair" [.pub "resync", .app "pair" [.fresh 43, .app "pair" [.app "xor" [.app "f5_star" [.fresh 15, .fresh 43], .app "union" [.fresh 16, .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]], .app "f1_star" [.fresh 15, .app "pair" [.app "union" [.fresh 16, .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]], .fresh 43]]]]]) (by native_decide)⟩)
def i23 : transition.Input := ⟨.rule ⟨1, by decide⟩, (({ cid := (.fresh 35 : GTerm).eval sig, A := (.fresh 30 : GTerm).eval sig, B := (.fresh 9 : GTerm).eval sig, m := (.app "pair" [.pub "resync", .app "pair" [.fresh 43, .app "pair" [.app "xor" [.app "f5_star" [.fresh 15, .fresh 43], .app "union" [.fresh 16, .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]], .app "f1_star" [.fresh 15, .app "pair" [.app "union" [.fresh 16, .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]], .fresh 43]]]]] : GTerm).eval sig } : receive_secure.Vars), [66])⟩
def s23 : ExecTrace := runStep transition s22 i23
theorem r23 : s23.Reachable transition := reachable_step r22 i23 (⟨(by native_decide : Tamarin.isFresh ((.fresh 35 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.fresh 30) (by native_decide), GTerm.isNormal_eval sig (.fresh 9) (by native_decide), GTerm.isNormal_eval sig (.app "pair" [.pub "resync", .app "pair" [.fresh 43, .app "pair" [.app "xor" [.app "f5_star" [.fresh 15, .fresh 43], .app "union" [.fresh 16, .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]], .app "f1_star" [.fresh 15, .app "pair" [.app "union" [.fresh 16, .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]], .fresh 43]]]]]) (by native_decide)⟩)
def i24 : transition.Input := ⟨.rule ⟨22, by decide⟩, (({ tid := (.fresh 44 : GTerm).eval sig, idHN := (.fresh 9 : GTerm).eval sig, supi := (.fresh 14 : GTerm).eval sig, suci := (.app "pair" [.app "aenc" [.app "pair" [.fresh 14, .fresh 21], .app "pk" [.fresh 8]], .fresh 9] : GTerm).eval sig, idSN := (.fresh 30 : GTerm).eval sig, SNID := (.app "pair" [.pub "5G", .fresh 30] : GTerm).eval sig, k := (.fresh 15 : GTerm).eval sig, SqnHSS := (.app "union" [.fresh 16, .app "union" [.pub "1", .pub "1"]] : GTerm).eval sig, XRES_star := (.app "KDF" [.app "pair" [.app "f3" [.fresh 15, .fresh 43], .app "f4" [.fresh 15, .fresh 43]], .app "pair" [.app "pair" [.pub "5G", .fresh 30], .app "pair" [.app "f2" [.fresh 15, .fresh 43], .fresh 43]]] : GTerm).eval sig, RAND := (.fresh 43 : GTerm).eval sig, sqn_root := (.fresh 16 : GTerm).eval sig, sk_HN := (.fresh 8 : GTerm).eval sig, cid := (.fresh 35 : GTerm).eval sig, count := (.app "union" [.pub "1", .pub "1"] : GTerm).eval sig, dif := (.pub "1" : GTerm).eval sig } : hss_receive_authSync.Vars), [46, 47, 68, 5])⟩
def s24 : ExecTrace := runStep transition s23 i24
theorem r24 : s24.Reachable transition := reachable_step r23 i24 (⟨(by native_decide : Tamarin.isFresh ((.fresh 44 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 9 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 14 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.app "pair" [.app "aenc" [.app "pair" [.fresh 14, .fresh 21], .app "pk" [.fresh 8]], .fresh 9]) (by native_decide), GTerm.isNormal_eval sig (.fresh 30) (by native_decide), GTerm.isNormal_eval sig (.app "pair" [.pub "5G", .fresh 30]) (by native_decide), (by native_decide : Tamarin.isFresh ((.fresh 15 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.app "union" [.fresh 16, .app "union" [.pub "1", .pub "1"]]) (by native_decide), GTerm.isNormal_eval sig (.app "KDF" [.app "pair" [.app "f3" [.fresh 15, .fresh 43], .app "f4" [.fresh 15, .fresh 43]], .app "pair" [.app "pair" [.pub "5G", .fresh 30], .app "pair" [.app "f2" [.fresh 15, .fresh 43], .fresh 43]]]) (by native_decide), (by native_decide : Tamarin.isFresh ((.fresh 43 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 16 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 8 : GTerm).eval sig) = true), (by native_decide : Tamarin.isFresh ((.fresh 35 : GTerm).eval sig) = true), GTerm.isNormal_eval sig (.app "union" [.pub "1", .pub "1"]) (by native_decide), GTerm.isNormal_eval sig (.pub "1") (by native_decide)⟩)

theorem reachable : s24.Reachable transition := r24

theorem linear : Linear Action s24 := linear_of_nodup s24 (by native_decide)

/-- `x + z` holds the elements of `x`; with at least two of them it is a union with at least as many
    elements, so it is not a value with fewer elements. -/
theorem mkUnion_ne_of_length {x y z : Bytes} (hx : 2 ≤ (unionArgs x).length)
    (hy : (unionArgs y).length < (unionArgs x).length) : mkUnion [x, z] ≠ y := by
  intro h
  have hlen : (unionArgs x).length ≤
      (([x, z].flatMap unionArgs).mergeSort (fun a b => compare a b != .gt)).length := by
    rw [List.length_mergeSort]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append]
    omega
  unfold mkUnion at h
  generalize ([x, z].flatMap unionArgs).mergeSort (fun a b => compare a b != .gt) = L at h hlen
  rcases L with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · simp only [List.length_nil] at hlen; omega
  · simp only [List.length_cons, List.length_nil] at hlen; omega
  · have := congrArg unionArgs h
    rw [unionArgs_union] at this
    rw [← this] at hy
    simp only [List.length_cons] at hy hlen
    omega

/-- The one `Greater_Or_Equal_Than` of the trace: its arguments. -/
def X0 : Bytes := (.app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .fresh 16]]] : GTerm).eval sig
def Y0 : Bytes := (.app "union" [.pub "1", .app "union" [.pub "1", .fresh 16]] : GTerm).eval sig

/-- The restrictions on the replayed trace. -/
theorem restrictions_hold : Restrictions s24 := by
  refine ⟨?_, ?_, trivial⟩
  · intro HN1 HN2 supi i j ⟨hi, hj⟩
    rw [actionAt_iff] at hi hj
    have hall : (actionsOf (A := Action) s24).all (fun p => (actionsOf (A := Action) s24).all (fun q =>
        match p.2, q.2 with
        | .user (.Subscribe s h), .user (.Subscribe s' h') =>
          !(decide (s = s')) || (decide (p.1 = q.1) && decide (h = h'))
        | _, _ => true)) = true := by native_decide
    have := List.all_eq_true.1 (List.all_eq_true.1 hall _ hi) _ hj
    simpa using this
  · intro x _ y i hi ⟨z, _, hz⟩
    rw [actionAt_iff] at hi
    have hall : (actionsOf (A := Action) s24).all (fun p => match p.2 with
        | .user (.Greater_Or_Equal_Than x y) => decide (x = X0 ∧ y = Y0)
        | _ => true) = true := by native_decide
    have := List.all_eq_true.1 hall _ hi
    simp only [decide_eq_true_eq] at this
    obtain ⟨rfl, rfl⟩ := this
    unfold Tamarin.app at hz
    simp only [sig_multiset, Bool.true_and, decide_true, ↓reduceIte] at hz
    exact mkUnion_ne_of_length (by native_decide) (by native_decide) hz

end Desync

open Desync

/-- **`executability_desync`**: the replayed trace satisfies the restrictions and the formula
    (evaluated as by the replay). -/
theorem executability_desync_proof : executability_desync :=
  ⟨s24, reachable, linear, restrictions_hold,
    (executability_desync.deep_iff s24).2 (TamarinDyLean.ev_true (actAt_iff s24) (by native_decide))⟩

end «5G_aka_fix»
