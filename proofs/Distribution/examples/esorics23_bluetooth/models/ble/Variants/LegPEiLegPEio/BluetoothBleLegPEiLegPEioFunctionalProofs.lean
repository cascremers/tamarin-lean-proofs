import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegPEiLegPEio.Theory
import TamarinDyLean.Replay.Semantics

/-! An honest legacy BLE session for LegPEiLegPEio, with both devices choosing the strong key size.
The responder rules use both message and fresh variables for each nonce.
We bind the unbound variables to the same nonces that were sent in this session. -/

#tamarin_dylean BluetoothLowEnergyPairing_LegPEiLegPEio.deep as BluetoothLowEnergyPairing_LegPEiLegPEio.Replay
namespace BluetoothLowEnergyPairing_LegPEiLegPEio.Replay
open DY Tamarin
set_option maxRecDepth 8192
def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"cap", .pub⟩, .pub "KeyboardOnly"), (⟨"id", .pub⟩, .pub "alice")]
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"cap", .pub⟩, .pub "KeyboardDisplay"), (⟨"id", .pub⟩, .pub "bob")]
def i2 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def i3 : transition.Input := ⟨.isend, (.app "pair" [.pub "bob", .app "pair" [.pub "KeyboardDisplay", .pub "strong"]] : GTerm).eval sig⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"capI", .pub⟩, .pub "KeyboardOnly"), (⟨"capR", .pub⟩, .pub "KeyboardDisplay"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "bob"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i4 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [1, 7])⟩
def s4 : ExecTrace := runStep transition s3 i4
def i5 : transition.Input := ⟨.isend, (.app "pair" [.pub "alice", .app "pair" [.pub "KeyboardOnly", .pub "strong"]] : GTerm).eval sig⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"capI", .pub⟩, .pub "KeyboardOnly"), (⟨"capR", .pub⟩, .pub "KeyboardDisplay"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "bob"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i6 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [4, 11])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"capI", .pub⟩, .pub "KeyboardOnly"), (⟨"capR", .pub⟩, .pub "KeyboardDisplay"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "bob"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i7 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [9])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"capI", .pub⟩, .pub "KeyboardOnly"), (⟨"capR", .pub⟩, .pub "KeyboardDisplay"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "bob"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i8 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [13])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"capI", .pub⟩, .pub "KeyboardOnly"), (⟨"capR", .pub⟩, .pub "KeyboardDisplay"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "bob"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i9 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [15])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"passkey", .fresh⟩, .fresh 22), (⟨"capI", .pub⟩, .pub "KeyboardOnly"), (⟨"capR", .pub⟩, .pub "KeyboardDisplay"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "bob"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i10 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [17])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"passkey", .msg⟩, .fresh 22)]
def i11 : transition.Input := ⟨.rule ⟨20, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [20, 19, 25, 24])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"passkey", .msg⟩, .fresh 22), (⟨"capI", .pub⟩, .pub "KeyboardOnly"), (⟨"capR", .pub⟩, .pub "KeyboardDisplay"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "bob"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i12 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [21, 28])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"passkey", .msg⟩, .fresh 22), (⟨"capI", .pub⟩, .pub "KeyboardOnly"), (⟨"capR", .pub⟩, .pub "KeyboardDisplay"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "bob"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i13 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [26, 29])⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"ni", .fresh⟩, .fresh 36), (⟨"TK", .msg⟩, .app "low_entropy" [.fresh 22]), (⟨"capI", .pub⟩, .pub "KeyboardOnly"), (⟨"capR", .pub⟩, .pub "KeyboardDisplay"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "bob"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i14 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [31])⟩
def s14 : ExecTrace := runStep transition s13 i14
def i15 : transition.Input := ⟨.isend, (.app "c1" [.app "low_entropy" [.fresh 22], .fresh 36, .pub "KeyboardOnly", .pub "KeyboardDisplay", .pub "alice", .pub "bob", .pub "strong", .pub "strong"] : GTerm).eval sig⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"nr", .fresh⟩, .fresh 42), (⟨"Ci", .msg⟩, .app "c1" [.app "low_entropy" [.fresh 22], .fresh 36, .pub "KeyboardOnly", .pub "KeyboardDisplay", .pub "alice", .pub "bob", .pub "strong", .pub "strong"]), (⟨"TK", .msg⟩, .app "low_entropy" [.fresh 22]), (⟨"capI", .pub⟩, .pub "KeyboardOnly"), (⟨"capR", .pub⟩, .pub "KeyboardDisplay"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "bob"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i16 : transition.Input := ⟨.rule ⟨14, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [34, 41])⟩
def s16 : ExecTrace := runStep transition s15 i16
def i17 : transition.Input := ⟨.isend, (.app "c1" [.app "low_entropy" [.fresh 22], .fresh 42, .pub "KeyboardOnly", .pub "KeyboardDisplay", .pub "alice", .pub "bob", .pub "strong", .pub "strong"] : GTerm).eval sig⟩
def s17 : ExecTrace := runStep transition s16 i17
def bs18 : TamarinDyLean.Replay.Bindings := [(⟨"ni", .fresh⟩, .fresh 36), (⟨"Ci", .msg⟩, .app "c1" [.app "low_entropy" [.fresh 22], .fresh 36, .pub "KeyboardOnly", .pub "KeyboardDisplay", .pub "alice", .pub "bob", .pub "strong", .pub "strong"]), (⟨"Cr", .msg⟩, .app "c1" [.app "low_entropy" [.fresh 22], .fresh 42, .pub "KeyboardOnly", .pub "KeyboardDisplay", .pub "alice", .pub "bob", .pub "strong", .pub "strong"]), (⟨"TK", .msg⟩, .app "low_entropy" [.fresh 22]), (⟨"capI", .pub⟩, .pub "KeyboardOnly"), (⟨"capR", .pub⟩, .pub "KeyboardDisplay"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "bob"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i18 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [38, 47])⟩
def s18 : ExecTrace := runStep transition s17 i18
def i19 : transition.Input := ⟨.isend, (.fresh 36 : GTerm).eval sig⟩
def s19 : ExecTrace := runStep transition s18 i19
def bs20 : TamarinDyLean.Replay.Bindings := [(⟨"nr", .fresh⟩, .fresh 42), (⟨"Cr", .msg⟩, .app "c1" [.app "low_entropy" [.fresh 22], .fresh 42, .pub "KeyboardOnly", .pub "KeyboardDisplay", .pub "alice", .pub "bob", .pub "strong", .pub "strong"]), (⟨"TK", .msg⟩, .app "low_entropy" [.fresh 22]), (⟨"ni", .msg⟩, .fresh 36), (⟨"capI", .pub⟩, .pub "KeyboardOnly"), (⟨"capR", .pub⟩, .pub "KeyboardDisplay"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "bob"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i20 : transition.Input := ⟨.rule ⟨15, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [44, 52])⟩
def s20 : ExecTrace := runStep transition s19 i20
def i21 : transition.Input := ⟨.isend, (.fresh 42 : GTerm).eval sig⟩
def s21 : ExecTrace := runStep transition s20 i21
def bs22 : TamarinDyLean.Replay.Bindings := [(⟨"ni", .fresh⟩, .fresh 36), (⟨"Ci", .msg⟩, .app "c1" [.app "low_entropy" [.fresh 22], .fresh 36, .pub "KeyboardOnly", .pub "KeyboardDisplay", .pub "alice", .pub "bob", .pub "strong", .pub "strong"]), (⟨"TK", .msg⟩, .app "low_entropy" [.fresh 22]), (⟨"nr", .msg⟩, .fresh 42), (⟨"capI", .pub⟩, .pub "KeyboardOnly"), (⟨"capR", .pub⟩, .pub "KeyboardDisplay"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "bob"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i22 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs22, [49, 57])⟩
def s22 : ExecTrace := runStep transition s21 i22
def bs23 : TamarinDyLean.Replay.Bindings := [(⟨"ni", .fresh⟩, .fresh 36), (⟨"Ci", .msg⟩, .app "c1" [.app "low_entropy" [.fresh 22], .fresh 36, .pub "KeyboardOnly", .pub "KeyboardDisplay", .pub "alice", .pub "bob", .pub "strong", .pub "strong"]), (⟨"Cr", .msg⟩, .app "c1" [.app "low_entropy" [.fresh 22], .fresh 42, .pub "KeyboardOnly", .pub "KeyboardDisplay", .pub "alice", .pub "bob", .pub "strong", .pub "strong"]), (⟨"TK", .msg⟩, .app "low_entropy" [.fresh 22]), (⟨"nr", .msg⟩, .fresh 42), (⟨"capI", .pub⟩, .pub "KeyboardOnly"), (⟨"capR", .pub⟩, .pub "KeyboardDisplay"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "bob"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i23 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs23, [59])⟩
def s23 : ExecTrace := runStep transition s22 i23
def bs24 : TamarinDyLean.Replay.Bindings := [(⟨"ni", .fresh⟩, .fresh 36), (⟨"nr", .fresh⟩, .fresh 42), (⟨"Ci", .msg⟩, .app "c1" [.app "low_entropy" [.fresh 22], .fresh 36, .pub "KeyboardOnly", .pub "KeyboardDisplay", .pub "alice", .pub "bob", .pub "strong", .pub "strong"]), (⟨"Cr", .msg⟩, .app "c1" [.app "low_entropy" [.fresh 22], .fresh 42, .pub "KeyboardOnly", .pub "KeyboardDisplay", .pub "alice", .pub "bob", .pub "strong", .pub "strong"]), (⟨"TK", .msg⟩, .app "low_entropy" [.fresh 22]), (⟨"ni", .msg⟩, .fresh 36), (⟨"nr", .msg⟩, .fresh 42), (⟨"capI", .pub⟩, .pub "KeyboardOnly"), (⟨"capR", .pub⟩, .pub "KeyboardDisplay"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "bob"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i24 : transition.Input := ⟨.rule ⟨16, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs24, [54])⟩
def s24 : ExecTrace := runStep transition s23 i24
def bs25 : TamarinDyLean.Replay.Bindings := []
def i25 : transition.Input := ⟨.rule ⟨25, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs25, [61])⟩
def s25 : ExecTrace := runStep transition s24 i25
def bs26 : TamarinDyLean.Replay.Bindings := []
def i26 : transition.Input := ⟨.rule ⟨21, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs26, [64])⟩
def s26 : ExecTrace := runStep transition s25 i26
def bs27 : TamarinDyLean.Replay.Bindings := [(⟨"ni", .fresh⟩, .fresh 36), (⟨"Ci", .msg⟩, .app "c1" [.app "low_entropy" [.fresh 22], .fresh 36, .pub "KeyboardOnly", .pub "KeyboardDisplay", .pub "alice", .pub "bob", .pub "strong", .pub "strong"]), (⟨"Cr", .msg⟩, .app "c1" [.app "low_entropy" [.fresh 22], .fresh 42, .pub "KeyboardOnly", .pub "KeyboardDisplay", .pub "alice", .pub "bob", .pub "strong", .pub "strong"]), (⟨"TK", .msg⟩, .app "low_entropy" [.fresh 22]), (⟨"chosenKeysize", .msg⟩, .pub "strong"), (⟨"nr", .msg⟩, .fresh 42), (⟨"capI", .pub⟩, .pub "KeyboardOnly"), (⟨"capR", .pub⟩, .pub "KeyboardDisplay"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "bob"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i27 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs27, [62, 67])⟩
def s27 : ExecTrace := runStep transition s26 i27
def bs28 : TamarinDyLean.Replay.Bindings := [(⟨"ni", .fresh⟩, .fresh 36), (⟨"nr", .fresh⟩, .fresh 42), (⟨"Ci", .msg⟩, .app "c1" [.app "low_entropy" [.fresh 22], .fresh 36, .pub "KeyboardOnly", .pub "KeyboardDisplay", .pub "alice", .pub "bob", .pub "strong", .pub "strong"]), (⟨"Cr", .msg⟩, .app "c1" [.app "low_entropy" [.fresh 22], .fresh 42, .pub "KeyboardOnly", .pub "KeyboardDisplay", .pub "alice", .pub "bob", .pub "strong", .pub "strong"]), (⟨"TK", .msg⟩, .app "low_entropy" [.fresh 22]), (⟨"chosenKeysize", .msg⟩, .pub "strong"), (⟨"ni", .msg⟩, .fresh 36), (⟨"nr", .msg⟩, .fresh 42), (⟨"capI", .pub⟩, .pub "KeyboardOnly"), (⟨"capR", .pub⟩, .pub "KeyboardDisplay"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "bob"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i28 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs28, [65, 69])⟩
def s28 : ExecTrace := runStep transition s27 i28
theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_LegPEiLegPEio.CreateDevice.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_LegPEiLegPEio.CreateDevice.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (Deriv.sound sig s2 (.sent 5) _ (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_LegPEiLegPEio.InitPreparePairing.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (Deriv.sound sig s4 (.sent 2) _ (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_LegPEiLegPEio.RespPreparePairing.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_LegPEiLegPEio.InitPrepareLegPE.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_LegPEiLegPEio.RespPrepareLegPE.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_LegPEiLegPEio.InitDoLegPEi.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_LegPEiLegPEio.RespDoLegPEio.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_LegPEiLegPEio.UserInputInitInoutResp.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_LegPEiLegPEio.InitStartLegPE.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_LegPEiLegPEio.RespStartLegPE.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_LegPEiLegPEio.InitPairingConfirm.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (Deriv.sound sig s14 (.sent 39) _ (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_LegPEiLegPEio.RespPairingConfirm.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (Deriv.sound sig s16 (.sent 45) _ (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_LegPEiLegPEio.InitPairingRandom.deep bs18 (by native_decide) (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (Deriv.sound sig s18 (.sent 50) _ (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_LegPEiLegPEio.RespPairingRandom.deep bs20 (by native_decide) (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (Deriv.sound sig s20 (.sent 55) _ (by native_decide))
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_LegPEiLegPEio.InitEndPairing.deep bs22 (by native_decide) (by native_decide))
theorem r23 : s23.Reachable transition := reachable_step r22 i23 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_LegPEiLegPEio.InitLegChooseKeysize.deep bs23 (by native_decide) (by native_decide))
theorem r24 : s24.Reachable transition := reachable_step r23 i24 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_LegPEiLegPEio.RespLegChooseKeysize.deep bs24 (by native_decide) (by native_decide))
theorem r25 : s25.Reachable transition := reachable_step r24 i25 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_LegPEiLegPEio.InitSelectKeysizeSS.deep bs25 (by native_decide) (by native_decide))
theorem r26 : s26.Reachable transition := reachable_step r25 i26 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_LegPEiLegPEio.RespSelectKeysizeSS.deep bs26 (by native_decide) (by native_decide))
theorem r27 : s27.Reachable transition := reachable_step r26 i27 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_LegPEiLegPEio.InitDeriveSTK.deep bs27 (by native_decide) (by native_decide))
theorem r28 : s28.Reachable transition := reachable_step r27 i28 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_LegPEiLegPEio.RespDeriveSTK.deep bs28 (by native_decide) (by native_decide))
#tamarin_model_correspondence
namespace At28
theorem reachable : s28.Reachable transition := r28
theorem linear : Linear TamarinDyLean.DFact s28 := linear_of_nodup s28 (by native_decide)
theorem restrictions_hold : theoryData.restrictionsHold s28 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
namespace Claim1
theorem proof : BluetoothLowEnergyPairing_LegPEiLegPEio.legPEi_legPEio_functional := (semantics_iff BluetoothLowEnergyPairing_LegPEiLegPEio.legPEi_legPEio_functional.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s28, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s28) (by native_decide)⟩
end Claim1
end At28
end BluetoothLowEnergyPairing_LegPEiLegPEio.Replay

namespace BluetoothLowEnergyPairing_LegPEiLegPEio

/-- Both devices complete legacy pairing. -/
theorem legPEi_legPEio_functional_proof : legPEi_legPEio_functional := Replay.At28.Claim1.proof

end BluetoothLowEnergyPairing_LegPEiLegPEio
