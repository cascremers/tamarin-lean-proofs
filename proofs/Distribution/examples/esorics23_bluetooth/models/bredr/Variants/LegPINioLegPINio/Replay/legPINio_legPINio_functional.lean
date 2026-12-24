-- The replay of Tamarin's trace for lemma `legPINio_legPINio_functional` of `examples/esorics23-bluetooth/models/bredr+LegPINioLegPINio.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.esorics23_bluetooth.models.bredr.Variants.LegPINioLegPINio.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.LegPINioLegPINio.ReplayModel

set_option tamarin.corpusLemmas true
set_option tamarin.flags "InitLeg,InitLegPINio,InoutInout,LegPINioLegPINio,RespLeg,RespLegPINio"
set_option tamarin.namespaceSuffix "_LegPINioLegPINio"

namespace BluetoothClassicPairing_LegPINioLegPINio.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def i1 : transition.Input := ⟨.isend, (.app "pair" [.pub "$idR", .pub "$capR"] : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
def i2 : transition.Input := ⟨.isend, (.app "pair" [.pub "$idR", .pub "$capI.1"] : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"cap", .pub⟩, .pub "$capI"), (⟨"id", .pub⟩, .pub "$idI")]
def i3 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"capI", .pub⟩, .pub "$capI"), (⟨"capR", .pub⟩, .pub "$capR"), (⟨"idI", .pub⟩, .pub "$idI"), (⟨"idR", .pub⟩, .pub "$idR")]
def i4 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [5, 1])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"capI", .pub⟩, .pub "$capI"), (⟨"capR", .pub⟩, .pub "$capR"), (⟨"idI", .pub⟩, .pub "$idI"), (⟨"idR", .pub⟩, .pub "$idR")]
def i5 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [8])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"pin", .fresh⟩, .fresh 12), (⟨"capI", .pub⟩, .pub "$capI"), (⟨"capR", .pub⟩, .pub "$capR"), (⟨"idI", .pub⟩, .pub "$idI"), (⟨"idR", .pub⟩, .pub "$idR")]
def i6 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [11])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"cap", .pub⟩, .pub "$capR.1"), (⟨"id", .pub⟩, .pub "$idI")]
def i7 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"capI", .pub⟩, .pub "$capI.1"), (⟨"capR", .pub⟩, .pub "$capR.1"), (⟨"idI", .pub⟩, .pub "$idR"), (⟨"idR", .pub⟩, .pub "$idI")]
def i8 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [18, 3])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"capI", .pub⟩, .pub "$capR.1"), (⟨"capR", .pub⟩, .pub "$capI.1"), (⟨"idI", .pub⟩, .pub "$idI"), (⟨"idR", .pub⟩, .pub "$idR")]
def i9 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [21])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"pin", .fresh⟩, .fresh 25), (⟨"capI", .pub⟩, .pub "$capI.1"), (⟨"capR", .pub⟩, .pub "$capR.1"), (⟨"idI", .pub⟩, .pub "$idR"), (⟨"idR", .pub⟩, .pub "$idI")]
def i10 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [24])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"passkeyi", .msg⟩, .fresh 12), (⟨"passkeyr", .msg⟩, .fresh 25)]
def i11 : transition.Input := ⟨.rule ⟨32, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [15, 14, 28, 27])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"in_rand", .fresh⟩, .fresh 33), (⟨"pin", .msg⟩, .fresh 12), (⟨"capI", .pub⟩, .pub "$capI"), (⟨"capR", .pub⟩, .pub "$capR"), (⟨"idI", .pub⟩, .pub "$idI"), (⟨"idR", .pub⟩, .pub "$idR")]
def i12 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [16, 31])⟩
def s12 : ExecTrace := runStep transition s11 i12
def i13 : transition.Input := ⟨.isend, (.fresh 33 : GTerm).eval sig⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"rand_i", .fresh⟩, .fresh 40), (⟨"Kinit", .msg⟩, .app "e22" [.fresh 12, .fresh 33]), (⟨"capI", .pub⟩, .pub "$capI"), (⟨"capR", .pub⟩, .pub "$capR"), (⟨"idI", .pub⟩, .pub "$idI"), (⟨"idR", .pub⟩, .pub "$idR")]
def i14 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [35])⟩
def s14 : ExecTrace := runStep transition s13 i14
def i15 : transition.Input := ⟨.isend, (.app "xor" [.app "e22" [.fresh 12, .fresh 33], .fresh 40] : GTerm).eval sig⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"in_rand", .msg⟩, .fresh 33), (⟨"pin", .msg⟩, .fresh 12), (⟨"capI", .pub⟩, .pub "$capI.1"), (⟨"capR", .pub⟩, .pub "$capR.1"), (⟨"idI", .pub⟩, .pub "$idR"), (⟨"idR", .pub⟩, .pub "$idI")]
def i16 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [29, 32, 39])⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"rand_r", .fresh⟩, .fresh 49), (⟨"Kinit", .msg⟩, .app "e22" [.fresh 12, .fresh 33]), (⟨"recvd_rand_i", .msg⟩, .app "xor" [.app "e22" [.fresh 12, .fresh 33], .fresh 40]), (⟨"capI", .pub⟩, .pub "$capR.1"), (⟨"capR", .pub⟩, .pub "$capI.1"), (⟨"idI", .pub⟩, .pub "$idI"), (⟨"idR", .pub⟩, .pub "$idR")]
def i17 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [47, 45])⟩
def s17 : ExecTrace := runStep transition s16 i17
def i18 : transition.Input := ⟨.isend, (.app "xor" [.app "e22" [.fresh 12, .fresh 33], .fresh 49] : GTerm).eval sig⟩
def s18 : ExecTrace := runStep transition s17 i18
def bs19 : TamarinDyLean.Replay.Bindings := [(⟨"rand_r", .fresh⟩, .fresh 49), (⟨"Kinit", .msg⟩, .app "e22" [.fresh 12, .fresh 33]), (⟨"rand_i", .msg⟩, .fresh 40), (⟨"capI", .pub⟩, .pub "$capR.1"), (⟨"capR", .pub⟩, .pub "$capI.1"), (⟨"idI", .pub⟩, .pub "$idI"), (⟨"idR", .pub⟩, .pub "$idR")]
def i19 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs19, [51])⟩
def s19 : ExecTrace := runStep transition s18 i19
def bs20 : TamarinDyLean.Replay.Bindings := [(⟨"rand_i", .fresh⟩, .fresh 40), (⟨"Kinit", .msg⟩, .app "e22" [.fresh 12, .fresh 33]), (⟨"recv_rand_r", .msg⟩, .app "xor" [.app "e22" [.fresh 12, .fresh 33], .fresh 49]), (⟨"capI", .pub⟩, .pub "$capI"), (⟨"capR", .pub⟩, .pub "$capR"), (⟨"idI", .pub⟩, .pub "$idI"), (⟨"idR", .pub⟩, .pub "$idR")]
def i20 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [42, 54])⟩
def s20 : ExecTrace := runStep transition s19 i20
def bs21 : TamarinDyLean.Replay.Bindings := [(⟨"au_rand_1", .fresh⟩, .fresh 59), (⟨"LK", .msg⟩, .app "xor" [.app "e21" [.fresh 40, .pub "$idI"], .app "e21" [.fresh 49, .pub "$idR"]]), (⟨"capI", .pub⟩, .pub "$capI"), (⟨"capR", .pub⟩, .pub "$capR"), (⟨"idI", .pub⟩, .pub "$idI"), (⟨"idR", .pub⟩, .pub "$idR")]
def i21 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs21, [58])⟩
def s21 : ExecTrace := runStep transition s20 i21
def i22 : transition.Input := ⟨.isend, (.fresh 59 : GTerm).eval sig⟩
def s22 : ExecTrace := runStep transition s21 i22
def bs23 : TamarinDyLean.Replay.Bindings := [(⟨"LK", .msg⟩, .app "xor" [.app "e21" [.fresh 40, .pub "$idI"], .app "e21" [.fresh 49, .pub "$idR"]]), (⟨"au_rand_1", .msg⟩, .fresh 59), (⟨"capI", .pub⟩, .pub "$capR.1"), (⟨"capR", .pub⟩, .pub "$capI.1"), (⟨"idI", .pub⟩, .pub "$idI"), (⟨"idR", .pub⟩, .pub "$idR")]
def i23 : transition.Input := ⟨.rule ⟨14, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs23, [56, 64])⟩
def s23 : ExecTrace := runStep transition s22 i23
def i24 : transition.Input := ⟨.isend, (.app "e1_sres" [.app "xor" [.app "e21" [.fresh 40, .pub "$idI"], .app "e21" [.fresh 49, .pub "$idR"]], .pub "$idR", .fresh 59] : GTerm).eval sig⟩
def s24 : ExecTrace := runStep transition s23 i24
def bs25 : TamarinDyLean.Replay.Bindings := [(⟨"au_rand_2", .fresh⟩, .fresh 71), (⟨"LK", .msg⟩, .app "xor" [.app "e21" [.fresh 40, .pub "$idI"], .app "e21" [.fresh 49, .pub "$idR"]]), (⟨"aco", .msg⟩, .app "e1_aco" [.app "xor" [.app "e21" [.fresh 40, .pub "$idI"], .app "e21" [.fresh 49, .pub "$idR"]], .pub "$idR", .fresh 59]), (⟨"sres", .msg⟩, .app "e1_sres" [.app "xor" [.app "e21" [.fresh 40, .pub "$idI"], .app "e21" [.fresh 49, .pub "$idR"]], .pub "$idR", .fresh 59]), (⟨"capI", .pub⟩, .pub "$capR.1"), (⟨"capR", .pub⟩, .pub "$capI.1"), (⟨"idI", .pub⟩, .pub "$idI"), (⟨"idR", .pub⟩, .pub "$idR")]
def i25 : transition.Input := ⟨.rule ⟨16, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs25, [66])⟩
def s25 : ExecTrace := runStep transition s24 i25
def i26 : transition.Input := ⟨.isend, (.fresh 71 : GTerm).eval sig⟩
def s26 : ExecTrace := runStep transition s25 i26
def bs27 : TamarinDyLean.Replay.Bindings := [(⟨"au_rand_1", .fresh⟩, .fresh 59), (⟨"LK", .msg⟩, .app "xor" [.app "e21" [.fresh 40, .pub "$idI"], .app "e21" [.fresh 49, .pub "$idR"]]), (⟨"capI", .pub⟩, .pub "$capI"), (⟨"capR", .pub⟩, .pub "$capR"), (⟨"idI", .pub⟩, .pub "$idI"), (⟨"idR", .pub⟩, .pub "$idR")]
def i27 : transition.Input := ⟨.rule ⟨15, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs27, [61, 70])⟩
def s27 : ExecTrace := runStep transition s26 i27
def bs28 : TamarinDyLean.Replay.Bindings := [(⟨"LK", .msg⟩, .app "xor" [.app "e21" [.fresh 40, .pub "$idI"], .app "e21" [.fresh 49, .pub "$idR"]]), (⟨"au_rand_2", .msg⟩, .fresh 71), (⟨"old_aco", .msg⟩, .app "e1_aco" [.app "xor" [.app "e21" [.fresh 40, .pub "$idI"], .app "e21" [.fresh 49, .pub "$idR"]], .pub "$idR", .fresh 59]), (⟨"capI", .pub⟩, .pub "$capI"), (⟨"capR", .pub⟩, .pub "$capR"), (⟨"idI", .pub⟩, .pub "$idI"), (⟨"idR", .pub⟩, .pub "$idR")]
def i28 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs28, [78, 76])⟩
def s28 : ExecTrace := runStep transition s27 i28
def bs29 : TamarinDyLean.Replay.Bindings := [(⟨"LK", .msg⟩, .app "xor" [.app "e21" [.fresh 40, .pub "$idI"], .app "e21" [.fresh 49, .pub "$idR"]]), (⟨"aco", .msg⟩, .app "e1_aco" [.app "xor" [.app "e21" [.fresh 40, .pub "$idI"], .app "e21" [.fresh 49, .pub "$idR"]], .pub "$idI", .fresh 71]), (⟨"capI", .pub⟩, .pub "$capI"), (⟨"capR", .pub⟩, .pub "$capR"), (⟨"idI", .pub⟩, .pub "$idI"), (⟨"idR", .pub⟩, .pub "$idR")]
def i29 : transition.Input := ⟨.rule ⟨19, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs29, [80])⟩
def s29 : ExecTrace := runStep transition s28 i29
def i30 : transition.Input := ⟨.isend, (.app "e1_sres" [.app "xor" [.app "e21" [.fresh 40, .pub "$idI"], .app "e21" [.fresh 49, .pub "$idR"]], .pub "$idI", .fresh 71] : GTerm).eval sig⟩
def s30 : ExecTrace := runStep transition s29 i30
def bs31 : TamarinDyLean.Replay.Bindings := [(⟨"au_rand_2", .fresh⟩, .fresh 71), (⟨"LK", .msg⟩, .app "xor" [.app "e21" [.fresh 40, .pub "$idI"], .app "e21" [.fresh 49, .pub "$idR"]]), (⟨"capI", .pub⟩, .pub "$capR.1"), (⟨"capR", .pub⟩, .pub "$capI.1"), (⟨"idI", .pub⟩, .pub "$idI"), (⟨"idR", .pub⟩, .pub "$idR")]
def i31 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs31, [73, 86])⟩
def s31 : ExecTrace := runStep transition s30 i31

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.app "pair" [.pub "$idR", .pub "$capR"]) _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.app "pair" [.pub "$idR", .pub "$capI.1"]) _ (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioLegPINio.CreateDevice.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioLegPINio.InitPreparePairing.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioLegPINio.InitPrepareLegPIN.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioLegPINio.InitDoLegPINio.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioLegPINio.CreateDevice.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioLegPINio.RespPreparePairing.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioLegPINio.RespPrepareLegPIN.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioLegPINio.RespDoLegPINio.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioLegPINio.UserInoutInitInoutResp.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioLegPINio.InitLegSendInRand.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (Deriv.sound sig s12 (.sent 37) _ (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioLegPINio.InitSendCompRand.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (Deriv.sound sig s14 (.sent 43) _ (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioLegPINio.RespLegSendInRand.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioLegPINio.RespSendCompRand.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (Deriv.sound sig s17 (.sent 52) _ (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioLegPINio.RespDeriveLK.deep bs19 (by native_decide) (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioLegPINio.InitDeriveLK.deep bs20 (by native_decide) (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioLegPINio.InitBeginAuthVerifier1.deep bs21 (by native_decide) (by native_decide))
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (Deriv.sound sig s21 (.sent 62) _ (by native_decide))
theorem r23 : s23.Reachable transition := reachable_step r22 i23 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioLegPINio.RespClaimantAuth1.deep bs23 (by native_decide) (by native_decide))
theorem r24 : s24.Reachable transition := reachable_step r23 i24 (Deriv.sound sig s23 (.sent 68) _ (by native_decide))
theorem r25 : s25.Reachable transition := reachable_step r24 i25 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioLegPINio.RespVerifierSendAuth2.deep bs25 (by native_decide) (by native_decide))
theorem r26 : s26.Reachable transition := reachable_step r25 i26 (Deriv.sound sig s25 (.sent 74) _ (by native_decide))
theorem r27 : s27.Reachable transition := reachable_step r26 i27 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioLegPINio.InitVerifierRecvAuth1.deep bs27 (by native_decide) (by native_decide))
theorem r28 : s28.Reachable transition := reachable_step r27 i28 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioLegPINio.InitClaimantAuth2.deep bs28 (by native_decide) (by native_decide))
theorem r29 : s29.Reachable transition := reachable_step r28 i29 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioLegPINio.InitLegFinishPairing.deep bs29 (by native_decide) (by native_decide))
theorem r30 : s30.Reachable transition := reachable_step r29 i30 (Deriv.sound sig s29 (.sent 82) _ (by native_decide))
theorem r31 : s31.Reachable transition := reachable_step r30 i31 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioLegPINio.RespVerifierRecvAuth2.deep bs31 (by native_decide) (by native_decide))

theorem reachable : s31.Reachable transition := r31

theorem linear : Linear TamarinDyLean.DFact s31 := linear_of_nodup s31 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s31).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s31 BluetoothClassicPairing_LegPINioLegPINio.legPINio_legPINio_functional.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s31))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s31 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : BluetoothClassicPairing_LegPINioLegPINio.legPINio_legPINio_functional := (semantics_iff BluetoothClassicPairing_LegPINioLegPINio.legPINio_legPINio_functional.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s31, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s31) (by native_decide)⟩
end BluetoothClassicPairing_LegPINioLegPINio.Replay
