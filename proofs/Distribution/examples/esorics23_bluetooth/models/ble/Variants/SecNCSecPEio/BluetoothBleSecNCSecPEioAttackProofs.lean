import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecNCSecPEio.Theory
import TamarinDyLean.Replay.Semantics

/-! Single mixed-mode MITM + impersonation attack trace for `ble+SecNCSecPEio` refuting
`secNC_secPEio_auth_init`, `secNC_secPEio_auth_resp`, `secNC_secPEio_weaksecret_init`,
`secNC_secPEio_weaksecret_resp`, and `secNC_secPEio_double_impersonation`. -/

#tamarin_dylean BluetoothLowEnergyPairing_SecNCSecPEio.deep as BluetoothLowEnergyPairing_SecNCSecPEio.AttackReplay
namespace BluetoothLowEnergyPairing_SecNCSecPEio.AttackReplay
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
def i7 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [9])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"is", .fresh⟩, .fresh 17), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i8 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [16])⟩
def s8 : ExecTrace := runStep transition s7 i8
def i9 : transition.Input := ⟨.isend, (.app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .pub "g"], .app "e" [.pub "C", .app "DH_neutral" [], .pub "g"]] : GTerm).eval sig⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"is", .fresh⟩, .fresh 17), (⟨"pkI", .msg⟩, .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 17]], .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 17]]]), (⟨"pkR", .msg⟩, .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .pub "g"], .app "e" [.pub "C", .app "DH_neutral" [], .pub "g"]]), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i10 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [19, 22])⟩
def s10 : ExecTrace := runStep transition s9 i10
def i11 : transition.Input := ⟨.isend, (.app "DH_neutral" [] : GTerm).eval sig⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"is", .fresh⟩, .fresh 17), (⟨"n", .msg⟩, .pub "g"), (⟨"pkIx", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 17]]), (⟨"pkIy", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 17]]), (⟨"pkRy", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .pub "g"]), (⟨"r", .msg⟩, .app "DH_neutral" []), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i12 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [24, 26])⟩
def s12 : ExecTrace := runStep transition s11 i12
def i13 : transition.Input := ⟨.isend, (.app "aes_cmac" [.pub "nr1", .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .pub "g"], .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 17]], .pub "0"]]] : GTerm).eval sig⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"ni", .fresh⟩, .fresh 31), (⟨"Cr", .msg⟩, .app "aes_cmac" [.pub "nr1", .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .pub "g"], .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 17]], .pub "0"]]]), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 17]]), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 17]]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .pub "g"]), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i14 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [28, 30])⟩
def s14 : ExecTrace := runStep transition s13 i14
def i15 : transition.Input := ⟨.isend, (.pub "nr1" : GTerm).eval sig⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"ni", .fresh⟩, .fresh 31), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 17]]), (⟨"nr", .msg⟩, .pub "nr1"), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 17]]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .pub "g"]), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i16 : transition.Input := ⟨.rule ⟨19, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [33, 36])⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "bob"), (⟨"idR", .pub⟩, .pub "bob"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i17 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [13])⟩
def s17 : ExecTrace := runStep transition s16 i17
def bs18 : TamarinDyLean.Replay.Bindings := [(⟨"passkey", .fresh⟩, .fresh 44), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "bob"), (⟨"idR", .pub⟩, .pub "bob"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i18 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [43])⟩
def s18 : ExecTrace := runStep transition s17 i18
def i19 : transition.Input := ⟨.isend, (.app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .pub "g"], .app "e" [.pub "C", .app "DH_neutral" [], .pub "g"]] : GTerm).eval sig⟩
def s19 : ExecTrace := runStep transition s18 i19
def bs20 : TamarinDyLean.Replay.Bindings := [(⟨"rs", .fresh⟩, .fresh 51), (⟨"pkI", .msg⟩, .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .pub "g"], .app "e" [.pub "C", .app "DH_neutral" [], .pub "g"]]), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "bob"), (⟨"idR", .pub⟩, .pub "bob"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i20 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [48, 50])⟩
def s20 : ExecTrace := runStep transition s19 i20
def i21 : transition.Input := ⟨.isend, (.app "DH_neutral" [] : GTerm).eval sig⟩
def s21 : ExecTrace := runStep transition s20 i21
def bs22 : TamarinDyLean.Replay.Bindings := [(⟨"rs", .fresh⟩, .fresh 51), (⟨"n", .msg⟩, .pub "g"), (⟨"pkIy", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .pub "g"]), (⟨"pkRx", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 51]]), (⟨"pkRy", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 51]]), (⟨"r", .msg⟩, .app "DH_neutral" []), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "bob"), (⟨"idR", .pub⟩, .pub "bob"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i22 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs22, [53, 56])⟩
def s22 : ExecTrace := runStep transition s21 i22
def bs23 : TamarinDyLean.Replay.Bindings := [(⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 51]]), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .pub "g"]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 51]]), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "bob"), (⟨"idR", .pub⟩, .pub "bob"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i23 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs23, [58, 42])⟩
def s23 : ExecTrace := runStep transition s22 i23
def bs24 : TamarinDyLean.Replay.Bindings := [(⟨"passkeyi", .msg⟩, .app "aes_cmac" [.fresh 31, .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 17]], .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .pub "g"], .pub "nr1"]]]), (⟨"passkeyr", .msg⟩, .fresh 44)]
def i24 : transition.Input := ⟨.rule ⟨28, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs24, [40, 39, 60, 46])⟩
def s24 : ExecTrace := runStep transition s23 i24
def bs25 : TamarinDyLean.Replay.Bindings := [(⟨"ni", .fresh⟩, .fresh 31), (⟨"code", .msg⟩, .app "aes_cmac" [.fresh 31, .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 17]], .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .pub "g"], .pub "nr1"]]]), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 17]]), (⟨"nr", .msg⟩, .pub "nr1"), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 17]]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .pub "g"]), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i25 : transition.Input := ⟨.rule ⟨20, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs25, [38, 63])⟩
def s25 : ExecTrace := runStep transition s24 i25
def bs26 : TamarinDyLean.Replay.Bindings := [(⟨"ni", .fresh⟩, .fresh 31), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 17]]), (⟨"nr", .msg⟩, .pub "nr1"), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 17]]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .pub "g"]), (⟨"ri", .msg⟩, .pub "0"), (⟨"rr", .msg⟩, .pub "0"), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i26 : transition.Input := ⟨.rule ⟨21, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs26, [66])⟩
def s26 : ExecTrace := runStep transition s25 i26
def i27 : transition.Input := ⟨.isend, (.app "aes_cmac" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 17]], .app "pair" [.pub "nr1", .app "pair" [.fresh 31, .app "pair" [.pub "0", .app "pair" [.pub "cap", .app "pair" [.pub "alice", .pub "alice"]]]]]] : GTerm).eval sig⟩
def s27 : ExecTrace := runStep transition s26 i27
def bs28 : TamarinDyLean.Replay.Bindings := [(⟨"ni", .fresh⟩, .fresh 31), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 17]]), (⟨"ei", .msg⟩, .app "aes_cmac" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 17]], .app "pair" [.fresh 31, .app "pair" [.pub "nr1", .app "pair" [.pub "0", .app "pair" [.pub "cap", .app "pair" [.pub "alice", .pub "alice"]]]]]]), (⟨"nr", .msg⟩, .pub "nr1"), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 17]]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .pub "g"]), (⟨"ri", .msg⟩, .pub "0"), (⟨"rr", .msg⟩, .pub "0"), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i28 : transition.Input := ⟨.rule ⟨22, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs28, [68, 71])⟩
def s28 : ExecTrace := runStep transition s27 i28
def bs29 : TamarinDyLean.Replay.Bindings := [(⟨"ni", .fresh⟩, .fresh 31), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 17]]), (⟨"nr", .msg⟩, .pub "nr1"), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 17]]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .pub "g"]), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i29 : transition.Input := ⟨.rule ⟨24, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs29, [73])⟩
def s29 : ExecTrace := runStep transition s28 i29
def bs30 : TamarinDyLean.Replay.Bindings := []
def i30 : transition.Input := ⟨.rule ⟨33, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs30, [75])⟩
def s30 : ExecTrace := runStep transition s29 i30
def bs31 : TamarinDyLean.Replay.Bindings := [(⟨"ni", .fresh⟩, .fresh 31), (⟨"chosenKeysize", .msg⟩, .pub "strong"), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 17]]), (⟨"nr", .msg⟩, .pub "nr1"), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 17]]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .pub "g"]), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i31 : transition.Input := ⟨.rule ⟨25, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs31, [76, 78])⟩
def s31 : ExecTrace := runStep transition s30 i31
def i32 : transition.Input := ⟨.isend, (.app "aes_cmac" [.pub "ni1", .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .pub "g"], .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 51]], .app "split1" [.app "aes_cmac" [.fresh 31, .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 17]], .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .pub "g"], .pub "nr1"]]]]]]] : GTerm).eval sig⟩
def s32 : ExecTrace := runStep transition s31 i32
def bs33 : TamarinDyLean.Replay.Bindings := [(⟨"nr", .fresh⟩, .fresh 85), (⟨"Ci", .msg⟩, .app "aes_cmac" [.pub "ni1", .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .pub "g"], .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 51]], .app "split1" [.app "aes_cmac" [.fresh 31, .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 17]], .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .pub "g"], .pub "nr1"]]]]]]]), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 51]]), (⟨"passkey", .msg⟩, .app "aes_cmac" [.fresh 31, .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 17]], .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .pub "g"], .pub "nr1"]]]), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .pub "g"]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 51]]), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "bob"), (⟨"idR", .pub⟩, .pub "bob"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i33 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs33, [61, 64, 84])⟩
def s33 : ExecTrace := runStep transition s32 i33
def i34 : transition.Input := ⟨.isend, (.pub "ni1" : GTerm).eval sig⟩
def s34 : ExecTrace := runStep transition s33 i34
def bs35 : TamarinDyLean.Replay.Bindings := [(⟨"nr", .fresh⟩, .fresh 85), (⟨"Cr", .msg⟩, .app "aes_cmac" [.fresh 85, .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 51]], .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .pub "g"], .app "split1" [.app "aes_cmac" [.fresh 31, .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 17]], .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .pub "g"], .pub "nr1"]]]]]]]), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 51]]), (⟨"ni", .msg⟩, .pub "ni1"), (⟨"passkey", .msg⟩, .app "aes_cmac" [.fresh 31, .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 17]], .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .pub "g"], .pub "nr1"]]]), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .pub "g"]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 51]]), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "bob"), (⟨"idR", .pub⟩, .pub "bob"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i35 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs35, [87, 91])⟩
def s35 : ExecTrace := runStep transition s34 i35
def i36 : transition.Input := ⟨.isend, (.app "aes_cmac" [.pub "ni2", .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .pub "g"], .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 51]], .app "split2" [.app "aes_cmac" [.fresh 31, .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 17]], .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .pub "g"], .pub "nr1"]]]]]]] : GTerm).eval sig⟩
def s36 : ExecTrace := runStep transition s35 i36
def bs37 : TamarinDyLean.Replay.Bindings := [(⟨"nr", .fresh⟩, .fresh 97), (⟨"Ci", .msg⟩, .app "aes_cmac" [.pub "ni2", .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .pub "g"], .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 51]], .app "split2" [.app "aes_cmac" [.fresh 31, .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 17]], .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .pub "g"], .pub "nr1"]]]]]]]), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 51]]), (⟨"passkey", .msg⟩, .app "aes_cmac" [.fresh 31, .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 17]], .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .pub "g"], .pub "nr1"]]]), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .pub "g"]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 51]]), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "bob"), (⟨"idR", .pub⟩, .pub "bob"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i37 : transition.Input := ⟨.rule ⟨14, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs37, [93, 96])⟩
def s37 : ExecTrace := runStep transition s36 i37
def i38 : transition.Input := ⟨.isend, (.pub "ni2" : GTerm).eval sig⟩
def s38 : ExecTrace := runStep transition s37 i38
def bs39 : TamarinDyLean.Replay.Bindings := [(⟨"nr", .fresh⟩, .fresh 97), (⟨"Cr", .msg⟩, .app "aes_cmac" [.fresh 97, .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 51]], .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .pub "g"], .app "split2" [.app "aes_cmac" [.fresh 31, .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 17]], .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .pub "g"], .pub "nr1"]]]]]]]), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 51]]), (⟨"ni", .msg⟩, .pub "ni2"), (⟨"passkey", .msg⟩, .app "aes_cmac" [.fresh 31, .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 17]], .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .pub "g"], .pub "nr1"]]]), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .pub "g"]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 51]]), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "bob"), (⟨"idR", .pub⟩, .pub "bob"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i39 : transition.Input := ⟨.rule ⟨15, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs39, [99, 103])⟩
def s39 : ExecTrace := runStep transition s38 i39
def i40 : transition.Input := ⟨.isend, (.app "aes_cmac" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 51]], .app "pair" [.pub "ni2", .app "pair" [.fresh 97, .app "pair" [.app "aes_cmac" [.fresh 31, .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 17]], .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .pub "g"], .pub "nr1"]]], .app "pair" [.pub "cap", .app "pair" [.pub "bob", .pub "bob"]]]]]] : GTerm).eval sig⟩
def s40 : ExecTrace := runStep transition s39 i40
def bs41 : TamarinDyLean.Replay.Bindings := [(⟨"nr", .fresh⟩, .fresh 97), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 51]]), (⟨"ni", .msg⟩, .pub "ni2"), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .pub "g"]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 51]]), (⟨"ri", .msg⟩, .app "aes_cmac" [.fresh 31, .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 17]], .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .pub "g"], .pub "nr1"]]]), (⟨"rr", .msg⟩, .app "aes_cmac" [.fresh 31, .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 17]], .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .pub "g"], .pub "nr1"]]]), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "bob"), (⟨"idR", .pub⟩, .pub "bob"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i41 : transition.Input := ⟨.rule ⟨23, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs41, [105, 108])⟩
def s41 : ExecTrace := runStep transition s40 i41
def bs42 : TamarinDyLean.Replay.Bindings := [(⟨"nr", .fresh⟩, .fresh 97), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 51]]), (⟨"ni", .msg⟩, .pub "ni2"), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .pub "g"]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 51]]), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "bob"), (⟨"idR", .pub⟩, .pub "bob"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i42 : transition.Input := ⟨.rule ⟨26, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs42, [110])⟩
def s42 : ExecTrace := runStep transition s41 i42
def bs43 : TamarinDyLean.Replay.Bindings := []
def i43 : transition.Input := ⟨.rule ⟨29, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs43, [113])⟩
def s43 : ExecTrace := runStep transition s42 i43
def i44 : transition.Input := ⟨.isend, (.app "senc" [.pub "init", .app "reduce_key" [.app "f5_ltk" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 51]], .pub "ni2", .fresh 97, .pub "btle", .pub "bob", .pub "bob"], .pub "strong"]] : GTerm).eval sig⟩
def s44 : ExecTrace := runStep transition s43 i44
def bs45 : TamarinDyLean.Replay.Bindings := [(⟨"nr", .fresh⟩, .fresh 97), (⟨"chosenKeysize", .msg⟩, .pub "strong"), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 51]]), (⟨"ni", .msg⟩, .pub "ni2"), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .pub "g"]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 51]]), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "bob"), (⟨"idR", .pub⟩, .pub "bob"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i45 : transition.Input := ⟨.rule ⟨27, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs45, [114, 116, 118])⟩
def s45 : ExecTrace := runStep transition s44 i45
def i46 : transition.Input := ⟨.isend, (.app "reduce_key" [.app "f5_ltk" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 17]], .fresh 31, .pub "nr1", .pub "btle", .pub "alice", .pub "alice"], .pub "strong"] : GTerm).eval sig⟩
def s46 : ExecTrace := runStep transition s45 i46
def i47 : transition.Input := ⟨.isend, (.app "reduce_key" [.app "f5_ltk" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 51]], .pub "ni2", .fresh 97, .pub "btle", .pub "bob", .pub "bob"], .pub "strong"] : GTerm).eval sig⟩
def s47 : ExecTrace := runStep transition s46 i47
theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecNCSecPEio.CreateDevice.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecNCSecPEio.CreateDevice.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (Deriv.sound sig s2 (.sent 2) _ (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecNCSecPEio.InitPreparePairing.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (Deriv.sound sig s4 (.sent 5) _ (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecNCSecPEio.RespPreparePairing.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecNCSecPEio.InitPrepareSecNC.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecNCSecPEio.InitSendPublicKey.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (Deriv.sound sig s8 (.app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .pub "g"], .app "e" [.pub "C", .app "DH_neutral" [], .pub "g"]]) _ (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecNCSecPEio.InitRecvPublicKey.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (Deriv.sound sig s10 (.app "DH_neutral" []) _ (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecNCSecPEio.InitDeriveNormalDHKey.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (Deriv.sound sig s12 (.app "f4" [.app "e" [.pub "C", .app "DH_neutral" [], .pub "g"], .app "fst" [.sent 20], .pub "nr1", .pub "0"]) _ (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecNCSecPEio.InitSecNCSendRandom.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (Deriv.sound sig s14 (.pub "nr1") _ (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecNCSecPEio.InitSecNCRecvRandom.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecNCSecPEio.RespPrepareSecPE.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecNCSecPEio.RespChooseSecPEio.deep bs18 (by native_decide) (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (Deriv.sound sig s18 (.app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .pub "g"], .app "e" [.pub "C", .app "DH_neutral" [], .pub "g"]]) _ (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecNCSecPEio.RespSendPublicKey.deep bs20 (by native_decide) (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (Deriv.sound sig s20 (.app "DH_neutral" []) _ (by native_decide))
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecNCSecPEio.RespDeriveNormalDHKey.deep bs22 (by native_decide) (by native_decide))
theorem r23 : s23.Reachable transition := reachable_step r22 i23 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecNCSecPEio.RespTriggerSecPE.deep bs23 (by native_decide) (by native_decide))
theorem r24 : s24.Reachable transition := reachable_step r23 i24 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecNCSecPEio.UserConfirmInitInoutResp.deep bs24 (by native_decide) (by native_decide))
theorem r25 : s25.Reachable transition := reachable_step r24 i25 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecNCSecPEio.InitSecNCDone.deep bs25 (by native_decide) (by native_decide))
theorem r26 : s26.Reachable transition := reachable_step r25 i26 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecNCSecPEio.InitDHKeyCheck.deep bs26 (by native_decide) (by native_decide))
theorem r27 : s27.Reachable transition := reachable_step r26 i27 (Deriv.sound sig s26 (.app "f6" [.app "fst" [.sent 20], .pub "nr1", .sent 34, .pub "0", .pub "cap", .pub "alice", .pub "alice"]) _ (by native_decide))
theorem r28 : s28.Reachable transition := reachable_step r27 i28 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecNCSecPEio.InitDoneDHKeyCheck.deep bs28 (by native_decide) (by native_decide))
theorem r29 : s29.Reachable transition := reachable_step r28 i29 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecNCSecPEio.InitSecChooseKeysize.deep bs29 (by native_decide) (by native_decide))
theorem r30 : s30.Reachable transition := reachable_step r29 i30 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecNCSecPEio.InitSelectKeysizeSS.deep bs30 (by native_decide) (by native_decide))
theorem r31 : s31.Reachable transition := reachable_step r30 i31 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecNCSecPEio.InitSecSendmsg.deep bs31 (by native_decide) (by native_decide))
theorem r32 : s32.Reachable transition := reachable_step r31 i32 (Deriv.sound sig s31 (.app "f4" [.app "e" [.pub "C", .app "DH_neutral" [], .pub "g"], .app "fst" [.sent 54], .pub "ni1", .app "split1" [.app "g2" [.app "fst" [.sent 20], .app "e" [.pub "C", .app "DH_neutral" [], .pub "g"], .sent 34, .pub "nr1"]]]) _ (by native_decide))
theorem r33 : s33.Reachable transition := reachable_step r32 i33 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecNCSecPEio.RespSecPESendConfirm1.deep bs33 (by native_decide) (by native_decide))
theorem r34 : s34.Reachable transition := reachable_step r33 i34 (Deriv.sound sig s33 (.pub "ni1") _ (by native_decide))
theorem r35 : s35.Reachable transition := reachable_step r34 i35 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecNCSecPEio.RespSecPESendRandom1.deep bs35 (by native_decide) (by native_decide))
theorem r36 : s36.Reachable transition := reachable_step r35 i36 (Deriv.sound sig s35 (.app "f4" [.app "e" [.pub "C", .app "DH_neutral" [], .pub "g"], .app "fst" [.sent 54], .pub "ni2", .app "split2" [.app "g2" [.app "fst" [.sent 20], .app "e" [.pub "C", .app "DH_neutral" [], .pub "g"], .sent 34, .pub "nr1"]]]) _ (by native_decide))
theorem r37 : s37.Reachable transition := reachable_step r36 i37 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecNCSecPEio.RespSecPESendConfirm2.deep bs37 (by native_decide) (by native_decide))
theorem r38 : s38.Reachable transition := reachable_step r37 i38 (Deriv.sound sig s37 (.pub "ni2") _ (by native_decide))
theorem r39 : s39.Reachable transition := reachable_step r38 i39 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecNCSecPEio.RespSecPESendRandom2.deep bs39 (by native_decide) (by native_decide))
theorem r40 : s40.Reachable transition := reachable_step r39 i40 (Deriv.sound sig s39 (.app "f6" [.app "fst" [.sent 54], .pub "ni2", .sent 106, .app "g2" [.app "fst" [.sent 20], .app "e" [.pub "C", .app "DH_neutral" [], .pub "g"], .sent 34, .pub "nr1"], .pub "cap", .pub "bob", .pub "bob"]) _ (by native_decide))
theorem r41 : s41.Reachable transition := reachable_step r40 i41 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecNCSecPEio.RespDHKeyCheck.deep bs41 (by native_decide) (by native_decide))
theorem r42 : s42.Reachable transition := reachable_step r41 i42 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecNCSecPEio.RespSecChooseKeysize.deep bs42 (by native_decide) (by native_decide))
theorem r43 : s43.Reachable transition := reachable_step r42 i43 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecNCSecPEio.RespSelectKeysizeSS.deep bs43 (by native_decide) (by native_decide))
theorem r44 : s44.Reachable transition := reachable_step r43 i44 (Deriv.sound sig s43 (.app "senc" [.pub "init", .app "reduce_key" [.app "f5_ltk" [.app "fst" [.sent 54], .pub "ni2", .sent 106, .pub "btle", .pub "bob", .pub "bob"], .pub "strong"]]) _ (by native_decide))
theorem r45 : s45.Reachable transition := reachable_step r44 i45 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecNCSecPEio.RespSecSendmsg.deep bs45 (by native_decide) (by native_decide))
theorem r46 : s46.Reachable transition := reachable_step r45 i46 (Deriv.sound sig s45 (.app "reduce_key" [.app "f5_ltk" [.app "fst" [.sent 20], .sent 34, .pub "nr1", .pub "btle", .pub "alice", .pub "alice"], .pub "strong"]) _ (by native_decide))
theorem r47 : s47.Reachable transition := reachable_step r46 i47 (Deriv.sound sig s46 (.app "reduce_key" [.app "f5_ltk" [.app "fst" [.sent 54], .pub "ni2", .sent 106, .pub "btle", .pub "bob", .pub "bob"], .pub "strong"]) _ (by native_decide))
#tamarin_model_correspondence
namespace At47
theorem reachable : s47.Reachable transition := r47
theorem linear : Linear TamarinDyLean.DFact s47 := linear_of_nodup s47 (by native_decide)
theorem restrictions_hold : theoryData.restrictionsHold s47 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
namespace Claim1
theorem refutation : ¬ BluetoothLowEnergyPairing_SecNCSecPEio.secNC_secPEio_auth_init := fun h => TamarinDyLean.ev_false (actionAt_iff s47) (by native_decide) (((semantics_iff BluetoothLowEnergyPairing_SecNCSecPEio.secNC_secPEio_auth_init.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s47 reachable linear restrictions_hold)
end Claim1
namespace Claim2
theorem refutation : ¬ BluetoothLowEnergyPairing_SecNCSecPEio.secNC_secPEio_auth_resp := fun h => TamarinDyLean.ev_false (actionAt_iff s47) (by native_decide) (((semantics_iff BluetoothLowEnergyPairing_SecNCSecPEio.secNC_secPEio_auth_resp.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s47 reachable linear restrictions_hold)
end Claim2
namespace Claim3
theorem refutation : ¬ BluetoothLowEnergyPairing_SecNCSecPEio.secNC_secPEio_weaksecret_init := fun h => TamarinDyLean.ev_false (actionAt_iff s47) (by native_decide) (((semantics_iff BluetoothLowEnergyPairing_SecNCSecPEio.secNC_secPEio_weaksecret_init.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s47 reachable linear restrictions_hold)
end Claim3
namespace Claim4
theorem refutation : ¬ BluetoothLowEnergyPairing_SecNCSecPEio.secNC_secPEio_weaksecret_resp := fun h => TamarinDyLean.ev_false (actionAt_iff s47) (by native_decide) (((semantics_iff BluetoothLowEnergyPairing_SecNCSecPEio.secNC_secPEio_weaksecret_resp.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s47 reachable linear restrictions_hold)
end Claim4
namespace Claim5
theorem refutation : ¬ BluetoothLowEnergyPairing_SecNCSecPEio.secNC_secPEio_double_impersonation := fun h => TamarinDyLean.ev_false (actionAt_iff s47) (by native_decide) (((semantics_iff BluetoothLowEnergyPairing_SecNCSecPEio.secNC_secPEio_double_impersonation.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s47 reachable linear restrictions_hold)
end Claim5
end At47
end BluetoothLowEnergyPairing_SecNCSecPEio.AttackReplay

namespace BluetoothLowEnergyPairing_SecNCSecPEio

theorem secNC_secPEio_auth_init_refutation : ¬ secNC_secPEio_auth_init := AttackReplay.At47.Claim1.refutation
theorem secNC_secPEio_auth_resp_refutation : ¬ secNC_secPEio_auth_resp := AttackReplay.At47.Claim2.refutation
theorem secNC_secPEio_weaksecret_init_refutation : ¬ secNC_secPEio_weaksecret_init := AttackReplay.At47.Claim3.refutation
theorem secNC_secPEio_weaksecret_resp_refutation : ¬ secNC_secPEio_weaksecret_resp := AttackReplay.At47.Claim4.refutation
theorem secNC_secPEio_double_impersonation_refutation : ¬ secNC_secPEio_double_impersonation := AttackReplay.At47.Claim5.refutation

end BluetoothLowEnergyPairing_SecNCSecPEio
