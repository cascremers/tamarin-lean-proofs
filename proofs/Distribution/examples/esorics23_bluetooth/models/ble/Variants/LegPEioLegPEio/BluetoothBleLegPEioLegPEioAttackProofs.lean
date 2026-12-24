import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegPEioLegPEio.Theory
import TamarinDyLean.Replay.Semantics

/-! Single reflection + passkey-oracle + impersonation attack trace for LegPEioLegPEio
refuting auth_init, auth_resp, weaksecret_init, weaksecret_resp, and double_impersonation. -/

#tamarin_dylean BluetoothLowEnergyPairing_LegPEioLegPEio.deep as BluetoothLowEnergyPairing_LegPEioLegPEio.AttackReplay
namespace BluetoothLowEnergyPairing_LegPEioLegPEio.AttackReplay
open DY Tamarin
set_option maxRecDepth 8192
def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"cap", .pub⟩, .pub "cap"), (⟨"id", .pub⟩, .pub "alice")]
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def i2 : transition.Input := ⟨.isend, (.app "pair" [.pub "alice", .app "pair" [.pub "cap", .pub "strong"]] : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i3 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [1, 4])⟩
def s3 : ExecTrace := runStep transition s2 i3
def i4 : transition.Input := ⟨.isend, (.app "pair" [.pub "alice", .app "pair" [.pub "cap", .pub "strong"]] : GTerm).eval sig⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i5 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [1, 8])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i6 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [6])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i7 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [10])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"passkey", .fresh⟩, .fresh 15), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i8 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [12])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"passkey", .fresh⟩, .fresh 20), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i9 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [14])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"passkeyi", .msg⟩, .fresh 15), (⟨"passkeyr", .msg⟩, .fresh 20)]
def i10 : transition.Input := ⟨.rule ⟨20, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [18, 17, 23, 22])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"passkey", .msg⟩, .fresh 15), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i11 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [19, 26])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"passkey", .msg⟩, .fresh 15), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i12 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [24, 27])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"ni", .fresh⟩, .fresh 34), (⟨"TK", .msg⟩, .app "low_entropy" [.fresh 15]), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i13 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [29])⟩
def s13 : ExecTrace := runStep transition s12 i13
def i14 : transition.Input := ⟨.isend, (.app "c1" [.app "low_entropy" [.fresh 15], .fresh 34, .pub "cap", .pub "cap", .pub "alice", .pub "alice", .pub "strong", .pub "strong"] : GTerm).eval sig⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"ni", .fresh⟩, .fresh 34), (⟨"Ci", .msg⟩, .app "c1" [.app "low_entropy" [.fresh 15], .fresh 34, .pub "cap", .pub "cap", .pub "alice", .pub "alice", .pub "strong", .pub "strong"]), (⟨"Cr", .msg⟩, .app "c1" [.app "low_entropy" [.fresh 15], .fresh 34, .pub "cap", .pub "cap", .pub "alice", .pub "alice", .pub "strong", .pub "strong"]), (⟨"TK", .msg⟩, .app "low_entropy" [.fresh 15]), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i15 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [36, 39])⟩
def s15 : ExecTrace := runStep transition s14 i15
def i16 : transition.Input := ⟨.isend, (.app "c1" [.app "low_entropy" [.fresh 15], .fresh 34, .pub "cap", .pub "cap", .pub "alice", .pub "alice", .pub "strong", .pub "strong"] : GTerm).eval sig⟩
def s16 : ExecTrace := runStep transition s15 i16
def i17 : transition.Input := ⟨.isend, (.fresh 34 : GTerm).eval sig⟩
def s17 : ExecTrace := runStep transition s16 i17
def i18 : transition.Input := ⟨.isend, (.pub "cap" : GTerm).eval sig⟩
def s18 : ExecTrace := runStep transition s17 i18
def i19 : transition.Input := ⟨.isend, (.pub "cap" : GTerm).eval sig⟩
def s19 : ExecTrace := runStep transition s18 i19
def i20 : transition.Input := ⟨.isend, (.pub "alice" : GTerm).eval sig⟩
def s20 : ExecTrace := runStep transition s19 i20
def i21 : transition.Input := ⟨.isend, (.pub "alice" : GTerm).eval sig⟩
def s21 : ExecTrace := runStep transition s20 i21
def i22 : transition.Input := ⟨.isend, (.pub "strong" : GTerm).eval sig⟩
def s22 : ExecTrace := runStep transition s21 i22
def i23 : transition.Input := ⟨.isend, (.pub "strong" : GTerm).eval sig⟩
def s23 : ExecTrace := runStep transition s22 i23
def bs24 : TamarinDyLean.Replay.Bindings := [(⟨"N", .msg⟩, .fresh 34), (⟨"capI", .msg⟩, .pub "cap"), (⟨"capR", .msg⟩, .pub "cap"), (⟨"idI", .msg⟩, .pub "alice"), (⟨"idR", .msg⟩, .pub "alice"), (⟨"keysizeI", .msg⟩, .pub "strong"), (⟨"keysizeR", .msg⟩, .pub "strong"), (⟨"passkey", .msg⟩, .fresh 15)]
def i24 : transition.Input := ⟨.rule ⟨19, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs24, [30, 44, 46, 48, 50, 52, 54, 56, 58])⟩
def s24 : ExecTrace := runStep transition s23 i24
def i25 : transition.Input := ⟨.isend, (.fresh 34 : GTerm).eval sig⟩
def s25 : ExecTrace := runStep transition s24 i25
def bs26 : TamarinDyLean.Replay.Bindings := [(⟨"ni", .fresh⟩, .fresh 34), (⟨"Ci", .msg⟩, .app "c1" [.app "low_entropy" [.fresh 15], .fresh 34, .pub "cap", .pub "cap", .pub "alice", .pub "alice", .pub "strong", .pub "strong"]), (⟨"TK", .msg⟩, .app "low_entropy" [.fresh 15]), (⟨"nr", .msg⟩, .fresh 34), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i26 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs26, [41, 62])⟩
def s26 : ExecTrace := runStep transition s25 i26
def bs27 : TamarinDyLean.Replay.Bindings := [(⟨"ni", .fresh⟩, .fresh 34), (⟨"Ci", .msg⟩, .app "c1" [.app "low_entropy" [.fresh 15], .fresh 34, .pub "cap", .pub "cap", .pub "alice", .pub "alice", .pub "strong", .pub "strong"]), (⟨"Cr", .msg⟩, .app "c1" [.app "low_entropy" [.fresh 15], .fresh 34, .pub "cap", .pub "cap", .pub "alice", .pub "alice", .pub "strong", .pub "strong"]), (⟨"TK", .msg⟩, .app "low_entropy" [.fresh 15]), (⟨"nr", .msg⟩, .fresh 34), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i27 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs27, [64])⟩
def s27 : ExecTrace := runStep transition s26 i27
def bs28 : TamarinDyLean.Replay.Bindings := []
def i28 : transition.Input := ⟨.rule ⟨25, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs28, [66])⟩
def s28 : ExecTrace := runStep transition s27 i28
def bs29 : TamarinDyLean.Replay.Bindings := [(⟨"ni", .fresh⟩, .fresh 34), (⟨"Ci", .msg⟩, .app "c1" [.app "low_entropy" [.fresh 15], .fresh 34, .pub "cap", .pub "cap", .pub "alice", .pub "alice", .pub "strong", .pub "strong"]), (⟨"Cr", .msg⟩, .app "c1" [.app "low_entropy" [.fresh 15], .fresh 34, .pub "cap", .pub "cap", .pub "alice", .pub "alice", .pub "strong", .pub "strong"]), (⟨"TK", .msg⟩, .app "low_entropy" [.fresh 15]), (⟨"chosenKeysize", .msg⟩, .pub "strong"), (⟨"nr", .msg⟩, .fresh 34), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i29 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs29, [67, 69])⟩
def s29 : ExecTrace := runStep transition s28 i29
def i30 : transition.Input := ⟨.isend, (.app "reduce_key" [.app "s1" [.app "low_entropy" [.fresh 15], .fresh 34, .fresh 34], .pub "strong"] : GTerm).eval sig⟩
def s30 : ExecTrace := runStep transition s29 i30
def i31 : transition.Input := ⟨.isend, (.app "c1" [.app "low_entropy" [.fresh 15], .pub "fake_ni", .pub "cap", .pub "cap", .pub "alice", .pub "alice", .pub "strong", .pub "strong"] : GTerm).eval sig⟩
def s31 : ExecTrace := runStep transition s30 i31
def bs32 : TamarinDyLean.Replay.Bindings := [(⟨"nr", .fresh⟩, .fresh 78), (⟨"Ci", .msg⟩, .app "c1" [.app "low_entropy" [.fresh 15], .pub "fake_ni", .pub "cap", .pub "cap", .pub "alice", .pub "alice", .pub "strong", .pub "strong"]), (⟨"TK", .msg⟩, .app "low_entropy" [.fresh 15]), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i32 : transition.Input := ⟨.rule ⟨14, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs32, [32, 77])⟩
def s32 : ExecTrace := runStep transition s31 i32
def i33 : transition.Input := ⟨.isend, (.pub "fake_ni" : GTerm).eval sig⟩
def s33 : ExecTrace := runStep transition s32 i33
def bs34 : TamarinDyLean.Replay.Bindings := [(⟨"nr", .fresh⟩, .fresh 78), (⟨"Cr", .msg⟩, .app "c1" [.app "low_entropy" [.fresh 15], .fresh 78, .pub "cap", .pub "cap", .pub "alice", .pub "alice", .pub "strong", .pub "strong"]), (⟨"TK", .msg⟩, .app "low_entropy" [.fresh 15]), (⟨"ni", .msg⟩, .pub "fake_ni"), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i34 : transition.Input := ⟨.rule ⟨15, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs34, [80, 83])⟩
def s34 : ExecTrace := runStep transition s33 i34
def bs35 : TamarinDyLean.Replay.Bindings := [(⟨"ni", .fresh⟩, .fresh 34), (⟨"nr", .fresh⟩, .fresh 78), (⟨"Ci", .msg⟩, .app "c1" [.app "low_entropy" [.fresh 15], .pub "fake_ni", .pub "cap", .pub "cap", .pub "alice", .pub "alice", .pub "strong", .pub "strong"]), (⟨"Cr", .msg⟩, .app "c1" [.app "low_entropy" [.fresh 15], .fresh 78, .pub "cap", .pub "cap", .pub "alice", .pub "alice", .pub "strong", .pub "strong"]), (⟨"TK", .msg⟩, .app "low_entropy" [.fresh 15]), (⟨"ni", .msg⟩, .pub "fake_ni"), (⟨"nr", .msg⟩, .fresh 78), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i35 : transition.Input := ⟨.rule ⟨16, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs35, [85])⟩
def s35 : ExecTrace := runStep transition s34 i35
def bs36 : TamarinDyLean.Replay.Bindings := []
def i36 : transition.Input := ⟨.rule ⟨21, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs36, [88])⟩
def s36 : ExecTrace := runStep transition s35 i36
def bs37 : TamarinDyLean.Replay.Bindings := [(⟨"ni", .fresh⟩, .fresh 34), (⟨"nr", .fresh⟩, .fresh 78), (⟨"Ci", .msg⟩, .app "c1" [.app "low_entropy" [.fresh 15], .pub "fake_ni", .pub "cap", .pub "cap", .pub "alice", .pub "alice", .pub "strong", .pub "strong"]), (⟨"Cr", .msg⟩, .app "c1" [.app "low_entropy" [.fresh 15], .fresh 78, .pub "cap", .pub "cap", .pub "alice", .pub "alice", .pub "strong", .pub "strong"]), (⟨"TK", .msg⟩, .app "low_entropy" [.fresh 15]), (⟨"chosenKeysize", .msg⟩, .pub "strong"), (⟨"ni", .msg⟩, .pub "fake_ni"), (⟨"nr", .msg⟩, .fresh 78), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i37 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs37, [89, 91])⟩
def s37 : ExecTrace := runStep transition s36 i37
def i38 : transition.Input := ⟨.isend, (.app "reduce_key" [.app "s1" [.app "low_entropy" [.fresh 15], .pub "fake_ni", .fresh 78], .pub "strong"] : GTerm).eval sig⟩
def s38 : ExecTrace := runStep transition s37 i38
theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_LegPEioLegPEio.CreateDevice.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.sent 2) _ (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_LegPEioLegPEio.InitPreparePairing.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (Deriv.sound sig s3 (.sent 2) _ (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_LegPEioLegPEio.RespPreparePairing.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_LegPEioLegPEio.InitPrepareLegPE.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_LegPEioLegPEio.RespPrepareLegPE.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_LegPEioLegPEio.InitDoLegPEio.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_LegPEioLegPEio.RespDoLegPEio.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_LegPEioLegPEio.UserInoutInitInoutResp.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_LegPEioLegPEio.InitStartLegPE.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_LegPEioLegPEio.RespStartLegPE.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_LegPEioLegPEio.InitPairingConfirm.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (Deriv.sound sig s13 (.sent 37) _ (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_LegPEioLegPEio.InitPairingRandom.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (Deriv.sound sig s15 (.sent 37) _ (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (Deriv.sound sig s16 (.sent 42) _ (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (Deriv.sound sig s17 (.pub "cap") _ (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (Deriv.sound sig s18 (.pub "cap") _ (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (Deriv.sound sig s19 (.pub "alice") _ (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (Deriv.sound sig s20 (.pub "alice") _ (by native_decide))
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (Deriv.sound sig s21 (.pub "strong") _ (by native_decide))
theorem r23 : s23.Reachable transition := reachable_step r22 i23 (Deriv.sound sig s22 (.pub "strong") _ (by native_decide))
theorem r24 : s24.Reachable transition := reachable_step r23 i24 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_LegPEioLegPEio.Oracle_passkey.deep bs24 (by native_decide) (by native_decide))
theorem r25 : s25.Reachable transition := reachable_step r24 i25 (Deriv.sound sig s24 (.sent 42) _ (by native_decide))
theorem r26 : s26.Reachable transition := reachable_step r25 i26 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_LegPEioLegPEio.InitEndPairing.deep bs26 (by native_decide) (by native_decide))
theorem r27 : s27.Reachable transition := reachable_step r26 i27 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_LegPEioLegPEio.InitLegChooseKeysize.deep bs27 (by native_decide) (by native_decide))
theorem r28 : s28.Reachable transition := reachable_step r27 i28 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_LegPEioLegPEio.InitSelectKeysizeSS.deep bs28 (by native_decide) (by native_decide))
theorem r29 : s29.Reachable transition := reachable_step r28 i29 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_LegPEioLegPEio.InitDeriveSTK.deep bs29 (by native_decide) (by native_decide))
theorem r30 : s30.Reachable transition := reachable_step r29 i30 (Deriv.sound sig s29 (.app "reduce_key" [.app "s1" [.app "low_entropy" [.sent 60], .sent 42, .sent 42], .pub "strong"]) _ (by native_decide))
theorem r31 : s31.Reachable transition := reachable_step r30 i31 (Deriv.sound sig s30 (.app "c1" [.app "low_entropy" [.sent 60], .pub "fake_ni", .pub "cap", .pub "cap", .pub "alice", .pub "alice", .pub "strong", .pub "strong"]) _ (by native_decide))
theorem r32 : s32.Reachable transition := reachable_step r31 i32 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_LegPEioLegPEio.RespPairingConfirm.deep bs32 (by native_decide) (by native_decide))
theorem r33 : s33.Reachable transition := reachable_step r32 i33 (Deriv.sound sig s32 (.pub "fake_ni") _ (by native_decide))
theorem r34 : s34.Reachable transition := reachable_step r33 i34 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_LegPEioLegPEio.RespPairingRandom.deep bs34 (by native_decide) (by native_decide))
theorem r35 : s35.Reachable transition := reachable_step r34 i35 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_LegPEioLegPEio.RespLegChooseKeysize.deep bs35 (by native_decide) (by native_decide))
theorem r36 : s36.Reachable transition := reachable_step r35 i36 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_LegPEioLegPEio.RespSelectKeysizeSS.deep bs36 (by native_decide) (by native_decide))
theorem r37 : s37.Reachable transition := reachable_step r36 i37 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_LegPEioLegPEio.RespDeriveSTK.deep bs37 (by native_decide) (by native_decide))
theorem r38 : s38.Reachable transition := reachable_step r37 i38 (Deriv.sound sig s37 (.app "reduce_key" [.app "s1" [.app "low_entropy" [.sent 60], .pub "fake_ni", .sent 86], .pub "strong"]) _ (by native_decide))
#tamarin_model_correspondence
namespace At38
theorem reachable : s38.Reachable transition := r38
theorem linear : Linear TamarinDyLean.DFact s38 := linear_of_nodup s38 (by native_decide)
theorem restrictions_hold : theoryData.restrictionsHold s38 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
namespace Claim1
theorem refutation : ¬ BluetoothLowEnergyPairing_LegPEioLegPEio.legPEio_legPEio_auth_init := fun h => TamarinDyLean.ev_false (actionAt_iff s38) (by native_decide) (((semantics_iff BluetoothLowEnergyPairing_LegPEioLegPEio.legPEio_legPEio_auth_init.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s38 reachable linear restrictions_hold)
end Claim1
namespace Claim2
theorem refutation : ¬ BluetoothLowEnergyPairing_LegPEioLegPEio.legPEio_legPEio_auth_resp := fun h => TamarinDyLean.ev_false (actionAt_iff s38) (by native_decide) (((semantics_iff BluetoothLowEnergyPairing_LegPEioLegPEio.legPEio_legPEio_auth_resp.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s38 reachable linear restrictions_hold)
end Claim2
namespace Claim3
theorem refutation : ¬ BluetoothLowEnergyPairing_LegPEioLegPEio.legPEio_legPEio_weaksecret_init := fun h => TamarinDyLean.ev_false (actionAt_iff s38) (by native_decide) (((semantics_iff BluetoothLowEnergyPairing_LegPEioLegPEio.legPEio_legPEio_weaksecret_init.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s38 reachable linear restrictions_hold)
end Claim3
namespace Claim4
theorem refutation : ¬ BluetoothLowEnergyPairing_LegPEioLegPEio.legPEio_legPEio_weaksecret_resp := fun h => TamarinDyLean.ev_false (actionAt_iff s38) (by native_decide) (((semantics_iff BluetoothLowEnergyPairing_LegPEioLegPEio.legPEio_legPEio_weaksecret_resp.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s38 reachable linear restrictions_hold)
end Claim4
namespace Claim5
theorem refutation : ¬ BluetoothLowEnergyPairing_LegPEioLegPEio.legPEio_legPEio_double_impersonation := fun h => TamarinDyLean.ev_false (actionAt_iff s38) (by native_decide) (((semantics_iff BluetoothLowEnergyPairing_LegPEioLegPEio.legPEio_legPEio_double_impersonation.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s38 reachable linear restrictions_hold)
end Claim5
end At38
end BluetoothLowEnergyPairing_LegPEioLegPEio.AttackReplay

namespace BluetoothLowEnergyPairing_LegPEioLegPEio

theorem legPEio_legPEio_auth_init_refutation : ¬ legPEio_legPEio_auth_init := AttackReplay.At38.Claim1.refutation
theorem legPEio_legPEio_auth_resp_refutation : ¬ legPEio_legPEio_auth_resp := AttackReplay.At38.Claim2.refutation
theorem legPEio_legPEio_weaksecret_init_refutation : ¬ legPEio_legPEio_weaksecret_init := AttackReplay.At38.Claim3.refutation
theorem legPEio_legPEio_weaksecret_resp_refutation : ¬ legPEio_legPEio_weaksecret_resp := AttackReplay.At38.Claim4.refutation
theorem legPEio_legPEio_double_impersonation_refutation : ¬ legPEio_legPEio_double_impersonation := AttackReplay.At38.Claim5.refutation

end BluetoothLowEnergyPairing_LegPEioLegPEio
