import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.LegPINioSecNC.Theory
import TamarinDyLean.Replay.Semantics

/-! Functional trace witness for the published LegPINioSecNC BREDR pairing flags. -/

#tamarin_dylean BluetoothClassicPairing_LegPINioSecNC.deep as BluetoothClassicPairing_LegPINioSecNC.Replay
namespace BluetoothClassicPairing_LegPINioSecNC.Replay
open DY Tamarin
set_option maxRecDepth 8192
def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"cap", .pub⟩, .pub "cap"), (⟨"id", .pub⟩, .pub "alice")]
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def i2 : transition.Input := ⟨.isend, (.app "pair" [.pub "alice", .pub "cap"] : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice")]
def i3 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [1, 4])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice")]
def i4 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [6])⟩
def s4 : ExecTrace := runStep transition s3 i4
def i5 : transition.Input := ⟨.isend, (.app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .pub "g"], .app "e" [.pub "C", .app "DH_neutral" [], .pub "g"]] : GTerm).eval sig⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"rs", .fresh⟩, .fresh 12), (⟨"pkI", .msg⟩, .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .pub "g"], .app "e" [.pub "C", .app "DH_neutral" [], .pub "g"]]), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice")]
def i6 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [9, 11])⟩
def s6 : ExecTrace := runStep transition s5 i6
def i7 : transition.Input := ⟨.isend, (.app "DH_neutral" [] : GTerm).eval sig⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"rs", .fresh⟩, .fresh 12), (⟨"n", .msg⟩, .pub "g"), (⟨"pkIy", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .pub "g"]), (⟨"pkRx", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 12]]), (⟨"pkRy", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 12]]), (⟨"r", .msg⟩, .app "DH_neutral" []), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice")]
def i8 : transition.Input := ⟨.rule ⟨19, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [14, 17])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"nr", .fresh⟩, .fresh 20), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 12]]), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .pub "g"]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 12]]), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice")]
def i9 : transition.Input := ⟨.rule ⟨22, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [19])⟩
def s9 : ExecTrace := runStep transition s8 i9
def i10 : transition.Input := ⟨.isend, (.pub "ni" : GTerm).eval sig⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"nr", .fresh⟩, .fresh 20), (⟨"Cr", .msg⟩, .app "hmac_sha256" [.fresh 20, .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 12]], .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .pub "g"], .pub "0"]]]), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 12]]), (⟨"ni", .msg⟩, .pub "ni"), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .pub "g"]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 12]]), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice")]
def i11 : transition.Input := ⟨.rule ⟨23, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [22, 25])⟩
def s11 : ExecTrace := runStep transition s10 i11
def i12 : transition.Input := ⟨.isend, (.app "pair" [.pub "alice", .pub "cap"] : GTerm).eval sig⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice")]
def i13 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [1, 32])⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice")]
def i14 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [34])⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"pin", .fresh⟩, .fresh 38), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice")]
def i15 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [37])⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"passkeyi", .msg⟩, .fresh 38), (⟨"passkeyr", .msg⟩, .app "sha256" [.app "pair" [.pub "ni", .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .pub "g"], .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 12]], .fresh 20]]]])]
def i16 : transition.Input := ⟨.rule ⟨27, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [41, 40, 29, 28])⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"nr", .fresh⟩, .fresh 20), (⟨"code", .msg⟩, .app "sha256" [.app "pair" [.pub "ni", .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .pub "g"], .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 12]], .fresh 20]]]]), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 12]]), (⟨"ni", .msg⟩, .pub "ni"), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .pub "g"]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 12]]), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice")]
def i17 : transition.Input := ⟨.rule ⟨24, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [27, 45])⟩
def s17 : ExecTrace := runStep transition s16 i17
def i18 : transition.Input := ⟨.isend, (.app "hmac_sha256" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 12]], .app "pair" [.pub "ni", .app "pair" [.fresh 20, .app "pair" [.pub "0", .app "pair" [.pub "cap", .app "pair" [.pub "alice", .pub "alice"]]]]]] : GTerm).eval sig⟩
def s18 : ExecTrace := runStep transition s17 i18
def bs19 : TamarinDyLean.Replay.Bindings := [(⟨"nr", .fresh⟩, .fresh 20), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 12]]), (⟨"ni", .msg⟩, .pub "ni"), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .pub "g"]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 12]]), (⟨"ri", .msg⟩, .pub "0"), (⟨"rr", .msg⟩, .pub "0"), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice")]
def i19 : transition.Input := ⟨.rule ⟨25, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs19, [47, 49])⟩
def s19 : ExecTrace := runStep transition s18 i19
def i20 : transition.Input := ⟨.isend, (.app "senc" [.pub "init", .app "hmac_sha256" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 12]], .app "pair" [.pub "ni", .app "pair" [.fresh 20, .app "pair" [.pub "bredr", .app "pair" [.pub "alice", .pub "alice"]]]]]] : GTerm).eval sig⟩
def s20 : ExecTrace := runStep transition s19 i20
def bs21 : TamarinDyLean.Replay.Bindings := [(⟨"nr", .fresh⟩, .fresh 20), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 12]]), (⟨"ni", .msg⟩, .pub "ni"), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .pub "g"]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 12]]), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice")]
def i21 : transition.Input := ⟨.rule ⟨26, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs21, [51, 54])⟩
def s21 : ExecTrace := runStep transition s20 i21
def bs22 : TamarinDyLean.Replay.Bindings := [(⟨"in_rand", .fresh⟩, .fresh 58), (⟨"pin", .msg⟩, .app "sha256" [.app "pair" [.pub "ni", .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .pub "g"], .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 12]], .fresh 20]]]]), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice")]
def i22 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs22, [42, 44])⟩
def s22 : ExecTrace := runStep transition s21 i22
def bs23 : TamarinDyLean.Replay.Bindings := [(⟨"rand_i", .fresh⟩, .fresh 63), (⟨"Kinit", .msg⟩, .app "e22" [.app "sha256" [.app "pair" [.pub "ni", .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .pub "g"], .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 12]], .fresh 20]]]], .fresh 58]), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice")]
def i23 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs23, [60])⟩
def s23 : ExecTrace := runStep transition s22 i23
def i24 : transition.Input := ⟨.isend, (.app "xor" [.app "e22" [.app "sha256" [.app "pair" [.pub "ni", .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .pub "g"], .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 12]], .fresh 20]]]], .fresh 58], .fresh 63] : GTerm).eval sig⟩
def s24 : ExecTrace := runStep transition s23 i24
def bs25 : TamarinDyLean.Replay.Bindings := [(⟨"rand_i", .fresh⟩, .fresh 63), (⟨"Kinit", .msg⟩, .app "e22" [.app "sha256" [.app "pair" [.pub "ni", .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .pub "g"], .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 12]], .fresh 20]]]], .fresh 58]), (⟨"recv_rand_r", .msg⟩, .app "xor" [.app "e22" [.app "sha256" [.app "pair" [.pub "ni", .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .pub "g"], .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 12]], .fresh 20]]]], .fresh 58], .fresh 63]), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice")]
def i25 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs25, [65, 68])⟩
def s25 : ExecTrace := runStep transition s24 i25
def bs26 : TamarinDyLean.Replay.Bindings := [(⟨"au_rand_1", .fresh⟩, .fresh 71), (⟨"LK", .msg⟩, .app "zero" []), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice")]
def i26 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs26, [70])⟩
def s26 : ExecTrace := runStep transition s25 i26
def i27 : transition.Input := ⟨.isend, (.app "e1_sres" [.app "zero" [], .pub "alice", .fresh 71] : GTerm).eval sig⟩
def s27 : ExecTrace := runStep transition s26 i27
def bs28 : TamarinDyLean.Replay.Bindings := [(⟨"au_rand_1", .fresh⟩, .fresh 71), (⟨"LK", .msg⟩, .app "zero" []), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice")]
def i28 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs28, [73, 76])⟩
def s28 : ExecTrace := runStep transition s27 i28
def i29 : transition.Input := ⟨.isend, (.pub "au2" : GTerm).eval sig⟩
def s29 : ExecTrace := runStep transition s28 i29
def bs30 : TamarinDyLean.Replay.Bindings := [(⟨"LK", .msg⟩, .app "zero" []), (⟨"au_rand_2", .msg⟩, .pub "au2"), (⟨"old_aco", .msg⟩, .app "e1_aco" [.app "zero" [], .pub "alice", .fresh 71]), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice")]
def i30 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs30, [78, 80])⟩
def s30 : ExecTrace := runStep transition s29 i30
def bs31 : TamarinDyLean.Replay.Bindings := [(⟨"LK", .msg⟩, .app "zero" []), (⟨"aco", .msg⟩, .app "e1_aco" [.app "zero" [], .pub "alice", .pub "au2"]), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice")]
def i31 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs31, [82])⟩
def s31 : ExecTrace := runStep transition s30 i31
theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioSecNC.CreateDevice.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.app "pair" [.pub "alice", .pub "cap"]) _ (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioSecNC.RespPreparePairing.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioSecNC.RespPrepareSecNC.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (Deriv.sound sig s4 (.app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .pub "g"], .app "e" [.pub "C", .app "DH_neutral" [], .pub "g"]]) _ (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioSecNC.RespSendPublicKey.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (Deriv.sound sig s6 (.app "DH_neutral" []) _ (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioSecNC.RespDeriveNormalDHKey.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioSecNC.RespSecNCSendConfirm.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (Deriv.sound sig s9 (.pub "ni") _ (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioSecNC.RespSecNCSendRandom.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (Deriv.sound sig s11 (.app "pair" [.pub "alice", .pub "cap"]) _ (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioSecNC.InitPreparePairing.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioSecNC.InitPrepareLegPIN.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioSecNC.InitDoLegPINio.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioSecNC.UserInoutInitConfirmResp.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioSecNC.RespSecNCDone.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (Deriv.sound sig s17 (.app "f3" [.app "fst" [.sent 15], .pub "ni", .sent 30, .pub "0", .pub "cap", .pub "alice", .pub "alice"]) _ (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioSecNC.RespDHKeyCheck.deep bs19 (by native_decide) (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (Deriv.sound sig s19 (.app "senc" [.pub "init", .app "f2" [.app "fst" [.sent 15], .pub "ni", .sent 30, .pub "bredr", .pub "alice", .pub "alice"]]) _ (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioSecNC.RespSecSendmsg.deep bs21 (by native_decide) (by native_decide))
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioSecNC.InitLegSendInRand.deep bs22 (by native_decide) (by native_decide))
theorem r23 : s23.Reachable transition := reachable_step r22 i23 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioSecNC.InitSendCompRand.deep bs23 (by native_decide) (by native_decide))
theorem r24 : s24.Reachable transition := reachable_step r23 i24 (Deriv.sound sig s23 (.sent 66) _ (by native_decide))
theorem r25 : s25.Reachable transition := reachable_step r24 i25 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioSecNC.InitDeriveLK.deep bs25 (by native_decide) (by native_decide))
theorem r26 : s26.Reachable transition := reachable_step r25 i26 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioSecNC.InitBeginAuthVerifier1.deep bs26 (by native_decide) (by native_decide))
theorem r27 : s27.Reachable transition := reachable_step r26 i27 (Deriv.sound sig s26 (.app "e1_sres" [.app "zero" [], .pub "alice", .sent 74]) _ (by native_decide))
theorem r28 : s28.Reachable transition := reachable_step r27 i28 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioSecNC.InitVerifierRecvAuth1.deep bs28 (by native_decide) (by native_decide))
theorem r29 : s29.Reachable transition := reachable_step r28 i29 (Deriv.sound sig s28 (.pub "au2") _ (by native_decide))
theorem r30 : s30.Reachable transition := reachable_step r29 i30 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioSecNC.InitClaimantAuth2.deep bs30 (by native_decide) (by native_decide))
theorem r31 : s31.Reachable transition := reachable_step r30 i31 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioSecNC.InitLegFinishPairing.deep bs31 (by native_decide) (by native_decide))
#tamarin_model_correspondence
namespace At31
theorem reachable : s31.Reachable transition := r31
theorem linear : Linear TamarinDyLean.DFact s31 := linear_of_nodup s31 (by native_decide)
theorem restrictions_hold : theoryData.restrictionsHold s31 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
namespace Claim1
theorem proof : BluetoothClassicPairing_LegPINioSecNC.legPINio_secNC_functional := (semantics_iff BluetoothClassicPairing_LegPINioSecNC.legPINio_secNC_functional.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s31, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s31) (by native_decide)⟩
end Claim1
end At31
end BluetoothClassicPairing_LegPINioSecNC.Replay

namespace BluetoothClassicPairing_LegPINioSecNC

/-- Both roles complete pairing in the published LegPINioSecNC configuration. -/
theorem legPINio_secNC_functional_proof : legPINio_secNC_functional := Replay.At31.Claim1.proof

end BluetoothClassicPairing_LegPINioSecNC
