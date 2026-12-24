import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecJWSecJW.ReplayModel
import TamarinDyLean.Replay.Semantics

/-! Attack trace for BLE SecJWSecJW: MitM with generator public key refutes auth_init, auth_resp, weaksecret_init, weaksecret_resp, and double_impersonation simultaneously. -/

#tamarin_dylean BluetoothLowEnergyPairing_SecJWSecJW.deep as BluetoothLowEnergyPairing_SecJWSecJW.AttackReplay
namespace BluetoothLowEnergyPairing_SecJWSecJW.AttackReplay
open DY Tamarin
set_option maxRecDepth 8192
def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"cap", .pub⟩, .pub "cap"), (⟨"id", .pub⟩, .pub "alice")]
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"cap", .pub⟩, .pub "cap"), (⟨"id", .pub⟩, .pub "bob")]
def i2 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def i3 : transition.Input := ⟨.isend, (.app "pair" [.pub "alice", .app "pair" [.pub "cap", .pub "strong"]] : GTerm).eval sig⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i4 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [1, 7])⟩
def s4 : ExecTrace := runStep transition s3 i4
def i5 : transition.Input := ⟨.isend, (.app "pair" [.pub "bob", .app "pair" [.pub "cap", .pub "strong"]] : GTerm).eval sig⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "bob"), (⟨"idR", .pub⟩, .pub "bob"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i6 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [4, 11])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i7 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [9])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "bob"), (⟨"idR", .pub⟩, .pub "bob"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i8 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [13])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"is", .fresh⟩, .fresh 20), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i9 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [16])⟩
def s9 : ExecTrace := runStep transition s8 i9
def i10 : transition.Input := ⟨.isend, (.app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .pub "g"], .app "e" [.pub "C", .app "DH_neutral" [], .pub "g"]] : GTerm).eval sig⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"is", .fresh⟩, .fresh 20), (⟨"pkI", .msg⟩, .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 20]], .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 20]]]), (⟨"pkR", .msg⟩, .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .pub "g"], .app "e" [.pub "C", .app "DH_neutral" [], .pub "g"]]), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i11 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [22, 25])⟩
def s11 : ExecTrace := runStep transition s10 i11
def i12 : transition.Input := ⟨.isend, (.app "DH_neutral" [] : GTerm).eval sig⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"is", .fresh⟩, .fresh 20), (⟨"n", .msg⟩, .pub "g"), (⟨"pkIx", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 20]]), (⟨"pkIy", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 20]]), (⟨"pkRy", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .pub "g"]), (⟨"r", .msg⟩, .app "DH_neutral" []), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i13 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [27, 29])⟩
def s13 : ExecTrace := runStep transition s12 i13
def i14 : transition.Input := ⟨.isend, (.app "aes_cmac" [.pub "nr_adv", .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .pub "g"], .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 20]], .pub "0"]]] : GTerm).eval sig⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"ni", .fresh⟩, .fresh 34), (⟨"Cr", .msg⟩, .app "aes_cmac" [.pub "nr_adv", .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .pub "g"], .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 20]], .pub "0"]]]), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 20]]), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 20]]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .pub "g"]), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i15 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [31, 33])⟩
def s15 : ExecTrace := runStep transition s14 i15
def i16 : transition.Input := ⟨.isend, (.pub "nr_adv" : GTerm).eval sig⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"ni", .fresh⟩, .fresh 34), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 20]]), (⟨"nr", .msg⟩, .pub "nr_adv"), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 20]]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .pub "g"]), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i17 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [36, 39])⟩
def s17 : ExecTrace := runStep transition s16 i17
def bs18 : TamarinDyLean.Replay.Bindings := [(⟨"ni", .fresh⟩, .fresh 34), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 20]]), (⟨"nr", .msg⟩, .pub "nr_adv"), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 20]]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .pub "g"]), (⟨"ri", .msg⟩, .pub "0"), (⟨"rr", .msg⟩, .pub "0"), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i18 : transition.Input := ⟨.rule ⟨16, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [42])⟩
def s18 : ExecTrace := runStep transition s17 i18
def i19 : transition.Input := ⟨.isend, (.app "aes_cmac" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 20]], .app "pair" [.pub "nr_adv", .app "pair" [.fresh 34, .app "pair" [.pub "0", .app "pair" [.pub "cap", .app "pair" [.pub "alice", .pub "alice"]]]]]] : GTerm).eval sig⟩
def s19 : ExecTrace := runStep transition s18 i19
def bs20 : TamarinDyLean.Replay.Bindings := [(⟨"ni", .fresh⟩, .fresh 34), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 20]]), (⟨"ei", .msg⟩, .app "aes_cmac" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 20]], .app "pair" [.fresh 34, .app "pair" [.pub "nr_adv", .app "pair" [.pub "0", .app "pair" [.pub "cap", .app "pair" [.pub "alice", .pub "alice"]]]]]]), (⟨"nr", .msg⟩, .pub "nr_adv"), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 20]]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .pub "g"]), (⟨"ri", .msg⟩, .pub "0"), (⟨"rr", .msg⟩, .pub "0"), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i20 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [44, 47])⟩
def s20 : ExecTrace := runStep transition s19 i20
def bs21 : TamarinDyLean.Replay.Bindings := [(⟨"ni", .fresh⟩, .fresh 34), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 20]]), (⟨"nr", .msg⟩, .pub "nr_adv"), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 20]]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .pub "g"]), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i21 : transition.Input := ⟨.rule ⟨19, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs21, [49])⟩
def s21 : ExecTrace := runStep transition s20 i21
def bs22 : TamarinDyLean.Replay.Bindings := []
def i22 : transition.Input := ⟨.rule ⟨27, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs22, [51])⟩
def s22 : ExecTrace := runStep transition s21 i22
def bs23 : TamarinDyLean.Replay.Bindings := [(⟨"ni", .fresh⟩, .fresh 34), (⟨"chosenKeysize", .msg⟩, .pub "strong"), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 20]]), (⟨"nr", .msg⟩, .pub "nr_adv"), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 20]]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .pub "g"]), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i23 : transition.Input := ⟨.rule ⟨20, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs23, [52, 54])⟩
def s23 : ExecTrace := runStep transition s22 i23
def i24 : transition.Input := ⟨.isend, (.app "reduce_key" [.app "f5_ltk" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 20]], .fresh 34, .pub "nr_adv", .pub "btle", .pub "alice", .pub "alice"], .pub "strong"] : GTerm).eval sig⟩
def s24 : ExecTrace := runStep transition s23 i24
def i25 : transition.Input := ⟨.isend, (.app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .pub "g"], .app "e" [.pub "C", .app "DH_neutral" [], .pub "g"]] : GTerm).eval sig⟩
def s25 : ExecTrace := runStep transition s24 i25
def bs26 : TamarinDyLean.Replay.Bindings := [(⟨"rs", .fresh⟩, .fresh 63), (⟨"pkI", .msg⟩, .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .pub "g"], .app "e" [.pub "C", .app "DH_neutral" [], .pub "g"]]), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "bob"), (⟨"idR", .pub⟩, .pub "bob"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i26 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs26, [19, 62])⟩
def s26 : ExecTrace := runStep transition s25 i26
def i27 : transition.Input := ⟨.isend, (.app "DH_neutral" [] : GTerm).eval sig⟩
def s27 : ExecTrace := runStep transition s26 i27
def bs28 : TamarinDyLean.Replay.Bindings := [(⟨"rs", .fresh⟩, .fresh 63), (⟨"n", .msg⟩, .pub "g"), (⟨"pkIy", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .pub "g"]), (⟨"pkRx", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 63]]), (⟨"pkRy", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 63]]), (⟨"r", .msg⟩, .app "DH_neutral" []), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "bob"), (⟨"idR", .pub⟩, .pub "bob"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i28 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs28, [65, 68])⟩
def s28 : ExecTrace := runStep transition s27 i28
def bs29 : TamarinDyLean.Replay.Bindings := [(⟨"nr", .fresh⟩, .fresh 71), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 63]]), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .pub "g"]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 63]]), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "bob"), (⟨"idR", .pub⟩, .pub "bob"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i29 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs29, [70])⟩
def s29 : ExecTrace := runStep transition s28 i29
def i30 : transition.Input := ⟨.isend, (.pub "ni_adv" : GTerm).eval sig⟩
def s30 : ExecTrace := runStep transition s29 i30
def bs31 : TamarinDyLean.Replay.Bindings := [(⟨"nr", .fresh⟩, .fresh 71), (⟨"Cr", .msg⟩, .app "aes_cmac" [.fresh 71, .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 63]], .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .pub "g"], .pub "0"]]]), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 63]]), (⟨"ni", .msg⟩, .pub "ni_adv"), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .pub "g"]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 63]]), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "bob"), (⟨"idR", .pub⟩, .pub "bob"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i31 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs31, [73, 76])⟩
def s31 : ExecTrace := runStep transition s30 i31
def i32 : transition.Input := ⟨.isend, (.app "aes_cmac" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 63]], .app "pair" [.pub "ni_adv", .app "pair" [.fresh 71, .app "pair" [.pub "0", .app "pair" [.pub "cap", .app "pair" [.pub "bob", .pub "bob"]]]]]] : GTerm).eval sig⟩
def s32 : ExecTrace := runStep transition s31 i32
def bs33 : TamarinDyLean.Replay.Bindings := [(⟨"nr", .fresh⟩, .fresh 71), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 63]]), (⟨"ni", .msg⟩, .pub "ni_adv"), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .pub "g"]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 63]]), (⟨"ri", .msg⟩, .pub "0"), (⟨"rr", .msg⟩, .pub "0"), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "bob"), (⟨"idR", .pub⟩, .pub "bob"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i33 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs33, [79, 82])⟩
def s33 : ExecTrace := runStep transition s32 i33
def bs34 : TamarinDyLean.Replay.Bindings := [(⟨"nr", .fresh⟩, .fresh 71), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 63]]), (⟨"ni", .msg⟩, .pub "ni_adv"), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .pub "g"]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 63]]), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "bob"), (⟨"idR", .pub⟩, .pub "bob"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i34 : transition.Input := ⟨.rule ⟨21, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs34, [84])⟩
def s34 : ExecTrace := runStep transition s33 i34
def bs35 : TamarinDyLean.Replay.Bindings := []
def i35 : transition.Input := ⟨.rule ⟨23, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs35, [87])⟩
def s35 : ExecTrace := runStep transition s34 i35
def i36 : transition.Input := ⟨.isend, (.app "senc" [.pub "init", .app "reduce_key" [.app "f5_ltk" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 63]], .pub "ni_adv", .fresh 71, .pub "btle", .pub "bob", .pub "bob"], .pub "strong"]] : GTerm).eval sig⟩
def s36 : ExecTrace := runStep transition s35 i36
def bs37 : TamarinDyLean.Replay.Bindings := [(⟨"nr", .fresh⟩, .fresh 71), (⟨"chosenKeysize", .msg⟩, .pub "strong"), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 63]]), (⟨"ni", .msg⟩, .pub "ni_adv"), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .pub "g"]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 63]]), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "bob"), (⟨"idR", .pub⟩, .pub "bob"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i37 : transition.Input := ⟨.rule ⟨22, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs37, [88, 90, 92])⟩
def s37 : ExecTrace := runStep transition s36 i37
def i38 : transition.Input := ⟨.isend, (.app "reduce_key" [.app "f5_ltk" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 63]], .pub "ni_adv", .fresh 71, .pub "btle", .pub "bob", .pub "bob"], .pub "strong"] : GTerm).eval sig⟩
def s38 : ExecTrace := runStep transition s37 i38
theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecJWSecJW.CreateDevice.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecJWSecJW.CreateDevice.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (Deriv.sound sig s2 (.sent 2) _ (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecJWSecJW.InitPreparePairing.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (Deriv.sound sig s4 (.sent 5) _ (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecJWSecJW.RespPreparePairing.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecJWSecJW.InitPrepareSecJW.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecJWSecJW.RespPrepareSecJW.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecJWSecJW.InitSendPublicKey.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (Deriv.sound sig s9 (.app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .pub "g"], .app "e" [.pub "C", .app "DH_neutral" [], .pub "g"]]) _ (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecJWSecJW.InitRecvPublicKey.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (Deriv.sound sig s11 (.app "DH_neutral" []) _ (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecJWSecJW.InitDeriveNormalDHKey.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (Deriv.sound sig s13 (.app "f4" [.app "e" [.pub "C", .app "DH_neutral" [], .pub "g"], .app "fst" [.sent 23], .pub "nr_adv", .pub "0"]) _ (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecJWSecJW.InitSecJWSendRandom.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (Deriv.sound sig s15 (.pub "nr_adv") _ (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecJWSecJW.InitSecJWRecvRandom.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecJWSecJW.InitDHKeyCheck.deep bs18 (by native_decide) (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (Deriv.sound sig s18 (.app "f6" [.app "fst" [.sent 23], .pub "nr_adv", .sent 37, .pub "0", .pub "cap", .pub "alice", .pub "alice"]) _ (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecJWSecJW.InitDoneDHKeyCheck.deep bs20 (by native_decide) (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecJWSecJW.InitSecChooseKeysize.deep bs21 (by native_decide) (by native_decide))
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecJWSecJW.InitSelectKeysizeSS.deep bs22 (by native_decide) (by native_decide))
theorem r23 : s23.Reachable transition := reachable_step r22 i23 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecJWSecJW.InitSecSendmsg.deep bs23 (by native_decide) (by native_decide))
theorem r24 : s24.Reachable transition := reachable_step r23 i24 (Deriv.sound sig s23 (.app "reduce_key" [.app "f5_ltk" [.app "fst" [.sent 23], .sent 37, .pub "nr_adv", .pub "btle", .pub "alice", .pub "alice"], .pub "strong"]) _ (by native_decide))
theorem r25 : s25.Reachable transition := reachable_step r24 i25 (Deriv.sound sig s24 (.app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .pub "g"], .app "e" [.pub "C", .app "DH_neutral" [], .pub "g"]]) _ (by native_decide))
theorem r26 : s26.Reachable transition := reachable_step r25 i26 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecJWSecJW.RespSendPublicKey.deep bs26 (by native_decide) (by native_decide))
theorem r27 : s27.Reachable transition := reachable_step r26 i27 (Deriv.sound sig s26 (.app "DH_neutral" []) _ (by native_decide))
theorem r28 : s28.Reachable transition := reachable_step r27 i28 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecJWSecJW.RespDeriveNormalDHKey.deep bs28 (by native_decide) (by native_decide))
theorem r29 : s29.Reachable transition := reachable_step r28 i29 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecJWSecJW.RespSecJWSendConfirm.deep bs29 (by native_decide) (by native_decide))
theorem r30 : s30.Reachable transition := reachable_step r29 i30 (Deriv.sound sig s29 (.pub "ni_adv") _ (by native_decide))
theorem r31 : s31.Reachable transition := reachable_step r30 i31 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecJWSecJW.RespSecJWSendRandom.deep bs31 (by native_decide) (by native_decide))
theorem r32 : s32.Reachable transition := reachable_step r31 i32 (Deriv.sound sig s31 (.app "f6" [.app "fst" [.sent 66], .pub "ni_adv", .sent 80, .pub "0", .pub "cap", .pub "bob", .pub "bob"]) _ (by native_decide))
theorem r33 : s33.Reachable transition := reachable_step r32 i33 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecJWSecJW.RespDHKeyCheck.deep bs33 (by native_decide) (by native_decide))
theorem r34 : s34.Reachable transition := reachable_step r33 i34 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecJWSecJW.RespSecChooseKeysize.deep bs34 (by native_decide) (by native_decide))
theorem r35 : s35.Reachable transition := reachable_step r34 i35 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecJWSecJW.RespSelectKeysizeSS.deep bs35 (by native_decide) (by native_decide))
theorem r36 : s36.Reachable transition := reachable_step r35 i36 (Deriv.sound sig s35 (.app "senc" [.pub "init", .app "reduce_key" [.app "f5_ltk" [.app "fst" [.sent 66], .pub "ni_adv", .sent 80, .pub "btle", .pub "bob", .pub "bob"], .pub "strong"]]) _ (by native_decide))
theorem r37 : s37.Reachable transition := reachable_step r36 i37 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecJWSecJW.RespSecSendmsg.deep bs37 (by native_decide) (by native_decide))
theorem r38 : s38.Reachable transition := reachable_step r37 i38 (Deriv.sound sig s37 (.app "reduce_key" [.app "f5_ltk" [.app "fst" [.sent 66], .pub "ni_adv", .sent 80, .pub "btle", .pub "bob", .pub "bob"], .pub "strong"]) _ (by native_decide))
#tamarin_model_correspondence
namespace At38
theorem reachable : s38.Reachable transition := r38
theorem linear : Linear TamarinDyLean.DFact s38 := linear_of_nodup s38 (by native_decide)
theorem restrictions_hold : theoryData.restrictionsHold s38 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
namespace Claim1
theorem refutation : ¬ BluetoothLowEnergyPairing_SecJWSecJW.secJW_secJW_auth_init := fun h => TamarinDyLean.ev_false (actionAt_iff s38) (by native_decide) (((semantics_iff BluetoothLowEnergyPairing_SecJWSecJW.secJW_secJW_auth_init.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s38 reachable linear restrictions_hold)
end Claim1
namespace Claim2
theorem refutation : ¬ BluetoothLowEnergyPairing_SecJWSecJW.secJW_secJW_auth_resp := fun h => TamarinDyLean.ev_false (actionAt_iff s38) (by native_decide) (((semantics_iff BluetoothLowEnergyPairing_SecJWSecJW.secJW_secJW_auth_resp.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s38 reachable linear restrictions_hold)
end Claim2
namespace Claim3
theorem refutation : ¬ BluetoothLowEnergyPairing_SecJWSecJW.secJW_secJW_weaksecret_init := fun h => TamarinDyLean.ev_false (actionAt_iff s38) (by native_decide) (((semantics_iff BluetoothLowEnergyPairing_SecJWSecJW.secJW_secJW_weaksecret_init.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s38 reachable linear restrictions_hold)
end Claim3
namespace Claim4
theorem refutation : ¬ BluetoothLowEnergyPairing_SecJWSecJW.secJW_secJW_weaksecret_resp := fun h => TamarinDyLean.ev_false (actionAt_iff s38) (by native_decide) (((semantics_iff BluetoothLowEnergyPairing_SecJWSecJW.secJW_secJW_weaksecret_resp.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s38 reachable linear restrictions_hold)
end Claim4
namespace Claim5
theorem refutation : ¬ BluetoothLowEnergyPairing_SecJWSecJW.secJW_secJW_double_impersonation := fun h => TamarinDyLean.ev_false (actionAt_iff s38) (by native_decide) (((semantics_iff BluetoothLowEnergyPairing_SecJWSecJW.secJW_secJW_double_impersonation.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s38 reachable linear restrictions_hold)
end Claim5
end At38
end BluetoothLowEnergyPairing_SecJWSecJW.AttackReplay


namespace BluetoothLowEnergyPairing_SecJWSecJW

theorem secJW_secJW_auth_init_refutation : ¬ secJW_secJW_auth_init := AttackReplay.At38.Claim1.refutation
theorem secJW_secJW_auth_resp_refutation : ¬ secJW_secJW_auth_resp := AttackReplay.At38.Claim2.refutation
theorem secJW_secJW_weaksecret_init_refutation : ¬ secJW_secJW_weaksecret_init := AttackReplay.At38.Claim3.refutation
theorem secJW_secJW_weaksecret_resp_refutation : ¬ secJW_secJW_weaksecret_resp := AttackReplay.At38.Claim4.refutation
theorem secJW_secJW_double_impersonation_refutation : ¬ secJW_secJW_double_impersonation := AttackReplay.At38.Claim5.refutation

end BluetoothLowEnergyPairing_SecJWSecJW
