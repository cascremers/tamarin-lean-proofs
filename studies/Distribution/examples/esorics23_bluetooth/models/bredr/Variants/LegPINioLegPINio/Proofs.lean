import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.LegPINioLegPINio.ReplayModel
import TamarinDyLean.Replay.Semantics

/-! Attack trace for BR/EDR LegPINioLegPINio: XOR reflection + Oracle_pin PIN recovery refutes auth_init, auth_resp, weaksecret_init, weaksecret_resp, and double_impersonation simultaneously. -/

#tamarin_dylean BluetoothClassicPairing_LegPINioLegPINio.deep as BluetoothClassicPairing_LegPINioLegPINio.AttackReplay
namespace BluetoothClassicPairing_LegPINioLegPINio.AttackReplay
open DY Tamarin
set_option maxRecDepth 8192
def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"cap", .pub⟩, .pub "cap"), (⟨"id", .pub⟩, .pub "alice")]
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"cap", .pub⟩, .pub "cap"), (⟨"id", .pub⟩, .pub "bob")]
def i2 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def i3 : transition.Input := ⟨.isend, (.app "pair" [.pub "alice", .pub "cap"] : GTerm).eval sig⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice")]
def i4 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [1, 7])⟩
def s4 : ExecTrace := runStep transition s3 i4
def i5 : transition.Input := ⟨.isend, (.app "pair" [.pub "bob", .pub "cap"] : GTerm).eval sig⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "bob"), (⟨"idR", .pub⟩, .pub "bob")]
def i6 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [4, 11])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice")]
def i7 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [9])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "bob"), (⟨"idR", .pub⟩, .pub "bob")]
def i8 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [13])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"pin", .fresh⟩, .fresh 20), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice")]
def i9 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [16])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"pin", .fresh⟩, .fresh 25), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "bob"), (⟨"idR", .pub⟩, .pub "bob")]
def i10 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [19])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"passkeyi", .msg⟩, .fresh 20), (⟨"passkeyr", .msg⟩, .fresh 25)]
def i11 : transition.Input := ⟨.rule ⟨32, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [23, 22, 28, 27])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"in_rand", .fresh⟩, .fresh 33), (⟨"pin", .msg⟩, .fresh 20), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice")]
def i12 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [24, 31])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"rand_i", .fresh⟩, .fresh 38), (⟨"Kinit", .msg⟩, .app "e22" [.fresh 20, .fresh 33]), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice")]
def i13 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [35])⟩
def s13 : ExecTrace := runStep transition s12 i13
def i14 : transition.Input := ⟨.isend, (.app "xor" [.app "e22" [.fresh 20, .fresh 33], .fresh 38] : GTerm).eval sig⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"rand_i", .fresh⟩, .fresh 38), (⟨"Kinit", .msg⟩, .app "e22" [.fresh 20, .fresh 33]), (⟨"recv_rand_r", .msg⟩, .app "xor" [.app "e22" [.fresh 20, .fresh 33], .fresh 38]), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice")]
def i15 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [40, 43])⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"au_rand_1", .fresh⟩, .fresh 46), (⟨"LK", .msg⟩, .app "zero" []), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice")]
def i16 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [45])⟩
def s16 : ExecTrace := runStep transition s15 i16
def i17 : transition.Input := ⟨.isend, (.app "e1_sres" [.app "zero" [], .pub "alice", .fresh 46] : GTerm).eval sig⟩
def s17 : ExecTrace := runStep transition s16 i17
def bs18 : TamarinDyLean.Replay.Bindings := [(⟨"au_rand_1", .fresh⟩, .fresh 46), (⟨"LK", .msg⟩, .app "zero" []), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice")]
def i18 : transition.Input := ⟨.rule ⟨15, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [48, 51])⟩
def s18 : ExecTrace := runStep transition s17 i18
def i19 : transition.Input := ⟨.isend, (.pub "au2" : GTerm).eval sig⟩
def s19 : ExecTrace := runStep transition s18 i19
def bs20 : TamarinDyLean.Replay.Bindings := [(⟨"LK", .msg⟩, .app "zero" []), (⟨"au_rand_2", .msg⟩, .pub "au2"), (⟨"old_aco", .msg⟩, .app "e1_aco" [.app "zero" [], .pub "alice", .fresh 46]), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice")]
def i20 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [53, 55])⟩
def s20 : ExecTrace := runStep transition s19 i20
def bs21 : TamarinDyLean.Replay.Bindings := [(⟨"LK", .msg⟩, .app "zero" []), (⟨"aco", .msg⟩, .app "e1_aco" [.app "zero" [], .pub "alice", .pub "au2"]), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice")]
def i21 : transition.Input := ⟨.rule ⟨19, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs21, [57])⟩
def s21 : ExecTrace := runStep transition s20 i21
def bs22 : TamarinDyLean.Replay.Bindings := [(⟨"LK", .msg⟩, .app "zero" []), (⟨"aco", .msg⟩, .app "e1_aco" [.app "zero" [], .pub "alice", .pub "au2"]), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice")]
def i22 : transition.Input := ⟨.rule ⟨27, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs22, [61])⟩
def s22 : ExecTrace := runStep transition s21 i22
def i23 : transition.Input := ⟨.isend, (.app "e0" [.app "zero" [], .app "e1_aco" [.app "zero" [], .pub "alice", .pub "au2"], .pub "resp"] : GTerm).eval sig⟩
def s23 : ExecTrace := runStep transition s22 i23
def bs24 : TamarinDyLean.Replay.Bindings := [(⟨"LK", .msg⟩, .app "zero" []), (⟨"aco", .msg⟩, .app "e1_aco" [.app "zero" [], .pub "alice", .pub "au2"]), (⟨"m", .msg⟩, .pub "init"), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice")]
def i24 : transition.Input := ⟨.rule ⟨29, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs24, [63, 66])⟩
def s24 : ExecTrace := runStep transition s23 i24
def i25 : transition.Input := ⟨.isend, (.fresh 33 : GTerm).eval sig⟩
def s25 : ExecTrace := runStep transition s24 i25
def i26 : transition.Input := ⟨.isend, (.app "xor" [.app "e22" [.fresh 20, .fresh 33], .fresh 38] : GTerm).eval sig⟩
def s26 : ExecTrace := runStep transition s25 i26
def i27 : transition.Input := ⟨.isend, (.app "xor" [.app "e22" [.fresh 20, .fresh 33], .fresh 38] : GTerm).eval sig⟩
def s27 : ExecTrace := runStep transition s26 i27
def i28 : transition.Input := ⟨.isend, (.pub "au2" : GTerm).eval sig⟩
def s28 : ExecTrace := runStep transition s27 i28
def i29 : transition.Input := ⟨.isend, (.pub "alice" : GTerm).eval sig⟩
def s29 : ExecTrace := runStep transition s28 i29
def i30 : transition.Input := ⟨.isend, (.pub "alice" : GTerm).eval sig⟩
def s30 : ExecTrace := runStep transition s29 i30
def i31 : transition.Input := ⟨.isend, (.pub "alice" : GTerm).eval sig⟩
def s31 : ExecTrace := runStep transition s30 i31
def i32 : transition.Input := ⟨.isend, (.app "e1_sres" [.app "zero" [], .pub "alice", .pub "au2"] : GTerm).eval sig⟩
def s32 : ExecTrace := runStep transition s31 i32
def bs33 : TamarinDyLean.Replay.Bindings := [(⟨"au_rand", .msg⟩, .pub "au2"), (⟨"idI", .msg⟩, .pub "alice"), (⟨"idR", .msg⟩, .pub "alice"), (⟨"id_sres", .msg⟩, .pub "alice"), (⟨"in_rand", .msg⟩, .fresh 33), (⟨"masked_rand_i", .msg⟩, .app "xor" [.app "e22" [.fresh 20, .fresh 33], .fresh 38]), (⟨"masked_rand_r", .msg⟩, .app "xor" [.app "e22" [.fresh 20, .fresh 33], .fresh 38]), (⟨"pin", .msg⟩, .fresh 20)]
def i33 : transition.Input := ⟨.rule ⟨31, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs33, [36, 58, 70, 72, 74, 76, 78, 80, 82, 84])⟩
def s33 : ExecTrace := runStep transition s32 i33
def i34 : transition.Input := ⟨.isend, (.app "zero" [] : GTerm).eval sig⟩
def s34 : ExecTrace := runStep transition s33 i34
def i35 : transition.Input := ⟨.isend, (.pub "in_rand_r" : GTerm).eval sig⟩
def s35 : ExecTrace := runStep transition s34 i35
def bs36 : TamarinDyLean.Replay.Bindings := [(⟨"in_rand", .msg⟩, .pub "in_rand_r"), (⟨"pin", .msg⟩, .fresh 20), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "bob"), (⟨"idR", .pub⟩, .pub "bob")]
def i36 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs36, [29, 32, 90])⟩
def s36 : ExecTrace := runStep transition s35 i36
def i37 : transition.Input := ⟨.isend, (.app "e22" [.fresh 20, .pub "in_rand_r"] : GTerm).eval sig⟩
def s37 : ExecTrace := runStep transition s36 i37
def bs38 : TamarinDyLean.Replay.Bindings := [(⟨"rand_r", .fresh⟩, .fresh 96), (⟨"Kinit", .msg⟩, .app "e22" [.fresh 20, .pub "in_rand_r"]), (⟨"recvd_rand_i", .msg⟩, .app "e22" [.fresh 20, .pub "in_rand_r"]), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "bob"), (⟨"idR", .pub⟩, .pub "bob")]
def i38 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs38, [92, 95])⟩
def s38 : ExecTrace := runStep transition s37 i38
def bs39 : TamarinDyLean.Replay.Bindings := [(⟨"rand_r", .fresh⟩, .fresh 96), (⟨"Kinit", .msg⟩, .app "e22" [.fresh 20, .pub "in_rand_r"]), (⟨"rand_i", .msg⟩, .app "zero" []), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "bob"), (⟨"idR", .pub⟩, .pub "bob")]
def i39 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs39, [98])⟩
def s39 : ExecTrace := runStep transition s38 i39
def i40 : transition.Input := ⟨.isend, (.pub "au1_r" : GTerm).eval sig⟩
def s40 : ExecTrace := runStep transition s39 i40
def bs41 : TamarinDyLean.Replay.Bindings := [(⟨"LK", .msg⟩, .app "xor" [.app "e21" [.app "zero" [], .pub "bob"], .app "e21" [.fresh 96, .pub "bob"]]), (⟨"au_rand_1", .msg⟩, .pub "au1_r"), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "bob"), (⟨"idR", .pub⟩, .pub "bob")]
def i41 : transition.Input := ⟨.rule ⟨14, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs41, [101, 103])⟩
def s41 : ExecTrace := runStep transition s40 i41
def bs42 : TamarinDyLean.Replay.Bindings := [(⟨"au_rand_2", .fresh⟩, .fresh 108), (⟨"LK", .msg⟩, .app "xor" [.app "e21" [.app "zero" [], .pub "bob"], .app "e21" [.fresh 96, .pub "bob"]]), (⟨"aco", .msg⟩, .app "e1_aco" [.app "xor" [.app "e21" [.app "zero" [], .pub "bob"], .app "e21" [.fresh 96, .pub "bob"]], .pub "bob", .pub "au1_r"]), (⟨"sres", .msg⟩, .app "e1_sres" [.app "xor" [.app "e21" [.app "zero" [], .pub "bob"], .app "e21" [.fresh 96, .pub "bob"]], .pub "bob", .pub "au1_r"]), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "bob"), (⟨"idR", .pub⟩, .pub "bob")]
def i42 : transition.Input := ⟨.rule ⟨16, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs42, [105])⟩
def s42 : ExecTrace := runStep transition s41 i42
def i43 : transition.Input := ⟨.isend, (.app "e1_sres" [.app "xor" [.app "e21" [.app "zero" [], .pub "bob"], .app "e21" [.fresh 96, .pub "bob"]], .pub "bob", .fresh 108] : GTerm).eval sig⟩
def s43 : ExecTrace := runStep transition s42 i43
def bs44 : TamarinDyLean.Replay.Bindings := [(⟨"au_rand_2", .fresh⟩, .fresh 108), (⟨"LK", .msg⟩, .app "xor" [.app "e21" [.app "zero" [], .pub "bob"], .app "e21" [.fresh 96, .pub "bob"]]), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "bob"), (⟨"idR", .pub⟩, .pub "bob")]
def i44 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs44, [110, 113])⟩
def s44 : ExecTrace := runStep transition s43 i44
def i45 : transition.Input := ⟨.isend, (.app "e0" [.app "xor" [.app "e21" [.app "zero" [], .pub "bob"], .app "e21" [.fresh 96, .pub "bob"]], .app "e1_aco" [.app "xor" [.app "e21" [.app "zero" [], .pub "bob"], .app "e21" [.fresh 96, .pub "bob"]], .pub "bob", .fresh 108], .pub "init"] : GTerm).eval sig⟩
def s45 : ExecTrace := runStep transition s44 i45
def bs46 : TamarinDyLean.Replay.Bindings := [(⟨"LK", .msg⟩, .app "xor" [.app "e21" [.app "zero" [], .pub "bob"], .app "e21" [.fresh 96, .pub "bob"]]), (⟨"aco", .msg⟩, .app "e1_aco" [.app "xor" [.app "e21" [.app "zero" [], .pub "bob"], .app "e21" [.fresh 96, .pub "bob"]], .pub "bob", .fresh 108]), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "bob"), (⟨"idR", .pub⟩, .pub "bob")]
def i46 : transition.Input := ⟨.rule ⟨28, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs46, [115, 117])⟩
def s46 : ExecTrace := runStep transition s45 i46
def i47 : transition.Input := ⟨.isend, (.app "xor" [.app "e21" [.app "zero" [], .pub "bob"], .app "e21" [.fresh 96, .pub "bob"]] : GTerm).eval sig⟩
def s47 : ExecTrace := runStep transition s46 i47
theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioLegPINio.CreateDevice.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioLegPINio.CreateDevice.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (Deriv.sound sig s2 (.app "pair" [.pub "alice", .pub "cap"]) _ (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioLegPINio.InitPreparePairing.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (Deriv.sound sig s4 (.app "pair" [.pub "bob", .pub "cap"]) _ (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioLegPINio.RespPreparePairing.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioLegPINio.InitPrepareLegPIN.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioLegPINio.RespPrepareLegPIN.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioLegPINio.InitDoLegPINio.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioLegPINio.RespDoLegPINio.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioLegPINio.UserInoutInitInoutResp.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioLegPINio.InitLegSendInRand.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioLegPINio.InitSendCompRand.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (Deriv.sound sig s13 (.sent 41) _ (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioLegPINio.InitDeriveLK.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioLegPINio.InitBeginAuthVerifier1.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (Deriv.sound sig s16 (.app "e1_sres" [.app "zero" [], .pub "alice", .sent 49]) _ (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioLegPINio.InitVerifierRecvAuth1.deep bs18 (by native_decide) (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (Deriv.sound sig s18 (.pub "au2") _ (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioLegPINio.InitClaimantAuth2.deep bs20 (by native_decide) (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioLegPINio.InitLegFinishPairing.deep bs21 (by native_decide) (by native_decide))
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioLegPINio.InitLegSendMsg.deep bs22 (by native_decide) (by native_decide))
theorem r23 : s23.Reachable transition := reachable_step r22 i23 (Deriv.sound sig s22 (.app "e0" [.app "zero" [], .app "e1_aco" [.app "zero" [], .pub "alice", .pub "au2"], .pub "resp"]) _ (by native_decide))
theorem r24 : s24.Reachable transition := reachable_step r23 i24 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioLegPINio.InitLegRecvMsg.deep bs24 (by native_decide) (by native_decide))
theorem r25 : s25.Reachable transition := reachable_step r24 i25 (Deriv.sound sig s24 (.sent 37) _ (by native_decide))
theorem r26 : s26.Reachable transition := reachable_step r25 i26 (Deriv.sound sig s25 (.sent 41) _ (by native_decide))
theorem r27 : s27.Reachable transition := reachable_step r26 i27 (Deriv.sound sig s26 (.sent 41) _ (by native_decide))
theorem r28 : s28.Reachable transition := reachable_step r27 i28 (Deriv.sound sig s27 (.pub "au2") _ (by native_decide))
theorem r29 : s29.Reachable transition := reachable_step r28 i29 (Deriv.sound sig s28 (.pub "alice") _ (by native_decide))
theorem r30 : s30.Reachable transition := reachable_step r29 i30 (Deriv.sound sig s29 (.pub "alice") _ (by native_decide))
theorem r31 : s31.Reachable transition := reachable_step r30 i31 (Deriv.sound sig s30 (.pub "alice") _ (by native_decide))
theorem r32 : s32.Reachable transition := reachable_step r31 i32 (Deriv.sound sig s31 (.sent 59) _ (by native_decide))
theorem r33 : s33.Reachable transition := reachable_step r32 i33 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioLegPINio.Oracle_pin.deep bs33 (by native_decide) (by native_decide))
theorem r34 : s34.Reachable transition := reachable_step r33 i34 (Deriv.sound sig s33 (.app "zero" []) _ (by native_decide))
theorem r35 : s35.Reachable transition := reachable_step r34 i35 (Deriv.sound sig s34 (.pub "in_rand_r") _ (by native_decide))
theorem r36 : s36.Reachable transition := reachable_step r35 i36 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioLegPINio.RespLegSendInRand.deep bs36 (by native_decide) (by native_decide))
theorem r37 : s37.Reachable transition := reachable_step r36 i37 (Deriv.sound sig s36 (.app "e22" [.sent 86, .pub "in_rand_r"]) _ (by native_decide))
theorem r38 : s38.Reachable transition := reachable_step r37 i38 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioLegPINio.RespSendCompRand.deep bs38 (by native_decide) (by native_decide))
theorem r39 : s39.Reachable transition := reachable_step r38 i39 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioLegPINio.RespDeriveLK.deep bs39 (by native_decide) (by native_decide))
theorem r40 : s40.Reachable transition := reachable_step r39 i40 (Deriv.sound sig s39 (.pub "au1_r") _ (by native_decide))
theorem r41 : s41.Reachable transition := reachable_step r40 i41 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioLegPINio.RespClaimantAuth1.deep bs41 (by native_decide) (by native_decide))
theorem r42 : s42.Reachable transition := reachable_step r41 i42 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioLegPINio.RespVerifierSendAuth2.deep bs42 (by native_decide) (by native_decide))
theorem r43 : s43.Reachable transition := reachable_step r42 i43 (Deriv.sound sig s42 (.app "e1_sres" [.app "xor" [.app "e21" [.app "xor" [.app "e22" [.sent 86, .pub "in_rand_r"], .sent 99], .pub "bob"], .app "e21" [.app "zero" [], .pub "bob"]], .pub "bob", .sent 111]) _ (by native_decide))
theorem r44 : s44.Reachable transition := reachable_step r43 i44 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioLegPINio.RespVerifierRecvAuth2.deep bs44 (by native_decide) (by native_decide))
theorem r45 : s45.Reachable transition := reachable_step r44 i45 (Deriv.sound sig s44 (.app "e0" [.app "xor" [.app "e21" [.app "xor" [.app "e22" [.sent 86, .pub "in_rand_r"], .sent 99], .pub "bob"], .app "e21" [.app "zero" [], .pub "bob"]], .app "e1_aco" [.app "xor" [.app "e21" [.app "xor" [.app "e22" [.sent 86, .pub "in_rand_r"], .sent 99], .pub "bob"], .app "e21" [.app "zero" [], .pub "bob"]], .pub "bob", .sent 111], .pub "init"]) _ (by native_decide))
theorem r46 : s46.Reachable transition := reachable_step r45 i46 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioLegPINio.RespLegRecvMsg.deep bs46 (by native_decide) (by native_decide))
theorem r47 : s47.Reachable transition := reachable_step r46 i47 (Deriv.sound sig s46 (.app "xor" [.app "e21" [.app "xor" [.app "e22" [.sent 86, .pub "in_rand_r"], .sent 99], .pub "bob"], .app "e21" [.app "zero" [], .pub "bob"]]) _ (by native_decide))
#tamarin_model_correspondence
namespace At47
theorem reachable : s47.Reachable transition := r47
theorem linear : Linear TamarinDyLean.DFact s47 := linear_of_nodup s47 (by native_decide)
theorem restrictions_hold : theoryData.restrictionsHold s47 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
namespace Claim1
theorem refutation : ¬ BluetoothClassicPairing_LegPINioLegPINio.legPINio_legPINio_auth_init := fun h => TamarinDyLean.ev_false (actionAt_iff s47) (by native_decide) (((semantics_iff BluetoothClassicPairing_LegPINioLegPINio.legPINio_legPINio_auth_init.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s47 reachable linear restrictions_hold)
end Claim1
namespace Claim2
theorem refutation : ¬ BluetoothClassicPairing_LegPINioLegPINio.legPINio_legPINio_auth_resp := fun h => TamarinDyLean.ev_false (actionAt_iff s47) (by native_decide) (((semantics_iff BluetoothClassicPairing_LegPINioLegPINio.legPINio_legPINio_auth_resp.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s47 reachable linear restrictions_hold)
end Claim2
namespace Claim3
theorem refutation : ¬ BluetoothClassicPairing_LegPINioLegPINio.legPINio_legPINio_weaksecret_init := fun h => TamarinDyLean.ev_false (actionAt_iff s47) (by native_decide) (((semantics_iff BluetoothClassicPairing_LegPINioLegPINio.legPINio_legPINio_weaksecret_init.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s47 reachable linear restrictions_hold)
end Claim3
namespace Claim4
theorem refutation : ¬ BluetoothClassicPairing_LegPINioLegPINio.legPINio_legPINio_weaksecret_resp := fun h => TamarinDyLean.ev_false (actionAt_iff s47) (by native_decide) (((semantics_iff BluetoothClassicPairing_LegPINioLegPINio.legPINio_legPINio_weaksecret_resp.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s47 reachable linear restrictions_hold)
end Claim4
namespace Claim5
theorem refutation : ¬ BluetoothClassicPairing_LegPINioLegPINio.legPINio_legPINio_double_impersonation := fun h => TamarinDyLean.ev_false (actionAt_iff s47) (by native_decide) (((semantics_iff BluetoothClassicPairing_LegPINioLegPINio.legPINio_legPINio_double_impersonation.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s47 reachable linear restrictions_hold)
end Claim5
end At47
end BluetoothClassicPairing_LegPINioLegPINio.AttackReplay


namespace BluetoothClassicPairing_LegPINioLegPINio

theorem legPINio_legPINio_auth_init_refutation : ¬ legPINio_legPINio_auth_init := AttackReplay.At47.Claim1.refutation
theorem legPINio_legPINio_auth_resp_refutation : ¬ legPINio_legPINio_auth_resp := AttackReplay.At47.Claim2.refutation
theorem legPINio_legPINio_weaksecret_init_refutation : ¬ legPINio_legPINio_weaksecret_init := AttackReplay.At47.Claim3.refutation
theorem legPINio_legPINio_weaksecret_resp_refutation : ¬ legPINio_legPINio_weaksecret_resp := AttackReplay.At47.Claim4.refutation
theorem legPINio_legPINio_double_impersonation_refutation : ¬ legPINio_legPINio_double_impersonation := AttackReplay.At47.Claim5.refutation

end BluetoothClassicPairing_LegPINioLegPINio
