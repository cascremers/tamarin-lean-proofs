import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecPEioSecPEio.Theory
import TamarinDyLean.Replay.Semantics

/-! An honest BREDR session with the published SecPEio/SecPEio pairing flags. -/

#tamarin_dylean BluetoothClassicPairing_SecPEioSecPEio.deep as BluetoothClassicPairing_SecPEioSecPEio.Replay
namespace BluetoothClassicPairing_SecPEioSecPEio.Replay
open DY Tamarin
set_option maxRecDepth 8192
def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"cap", .pub⟩, .pub "KeyboardDisplay"), (⟨"id", .pub⟩, .pub "alice")]
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"cap", .pub⟩, .pub "KeyboardDisplay"), (⟨"id", .pub⟩, .pub "bob")]
def i2 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def i3 : transition.Input := ⟨.isend, (.app "pair" [.pub "bob", .pub "KeyboardDisplay"] : GTerm).eval sig⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"capI", .pub⟩, .pub "KeyboardDisplay"), (⟨"capR", .pub⟩, .pub "KeyboardDisplay"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "bob")]
def i4 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [1, 7])⟩
def s4 : ExecTrace := runStep transition s3 i4
def i5 : transition.Input := ⟨.isend, (.app "pair" [.pub "alice", .pub "KeyboardDisplay"] : GTerm).eval sig⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"capI", .pub⟩, .pub "KeyboardDisplay"), (⟨"capR", .pub⟩, .pub "KeyboardDisplay"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "bob")]
def i6 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [4, 11])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"capI", .pub⟩, .pub "KeyboardDisplay"), (⟨"capR", .pub⟩, .pub "KeyboardDisplay"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "bob")]
def i7 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [9])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"passkey", .fresh⟩, .fresh 17), (⟨"capI", .pub⟩, .pub "KeyboardDisplay"), (⟨"capR", .pub⟩, .pub "KeyboardDisplay"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "bob")]
def i8 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [16])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"capI", .pub⟩, .pub "KeyboardDisplay"), (⟨"capR", .pub⟩, .pub "KeyboardDisplay"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "bob")]
def i9 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [13])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"passkey", .fresh⟩, .fresh 25), (⟨"capI", .pub⟩, .pub "KeyboardDisplay"), (⟨"capR", .pub⟩, .pub "KeyboardDisplay"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "bob")]
def i10 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [24])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"is", .fresh⟩, .fresh 30), (⟨"DH_neutral", .msg⟩, .app "DH_neutral" []), (⟨"capI", .pub⟩, .pub "KeyboardDisplay"), (⟨"capR", .pub⟩, .pub "KeyboardDisplay"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "bob")]
def i11 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [21])⟩
def s11 : ExecTrace := runStep transition s10 i11
def i12 : transition.Input := ⟨.isend, (.app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 30]], .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 30]]] : GTerm).eval sig⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"rs", .fresh⟩, .fresh 36), (⟨"DH_neutral", .msg⟩, .app "DH_neutral" []), (⟨"pkI", .msg⟩, .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 30]], .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 30]]]), (⟨"capI", .pub⟩, .pub "KeyboardDisplay"), (⟨"capR", .pub⟩, .pub "KeyboardDisplay"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "bob")]
def i13 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [29, 35])⟩
def s13 : ExecTrace := runStep transition s12 i13
def i14 : transition.Input := ⟨.isend, (.app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]], .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]]] : GTerm).eval sig⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"is", .fresh⟩, .fresh 30), (⟨"pkI", .msg⟩, .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 30]], .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 30]]]), (⟨"pkR", .msg⟩, .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]], .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]]]), (⟨"capI", .pub⟩, .pub "KeyboardDisplay"), (⟨"capR", .pub⟩, .pub "KeyboardDisplay"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "bob")]
def i15 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [32, 41])⟩
def s15 : ExecTrace := runStep transition s14 i15
def i16 : transition.Input := ⟨.isend, (.app "DH_neutral" [] : GTerm).eval sig⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"is", .fresh⟩, .fresh 30), (⟨"DH_neutral", .msg⟩, .app "DH_neutral" []), (⟨"n", .msg⟩, .app "exp" [.pub "g", .fresh 36]), (⟨"pkIx", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 30]]), (⟨"pkIy", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 30]]), (⟨"pkRy", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]]), (⟨"r", .msg⟩, .app "DH_neutral" []), (⟨"capI", .pub⟩, .pub "KeyboardDisplay"), (⟨"capR", .pub⟩, .pub "KeyboardDisplay"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "bob")]
def i17 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [43, 45])⟩
def s17 : ExecTrace := runStep transition s16 i17
def i18 : transition.Input := ⟨.isend, (.app "DH_neutral" [] : GTerm).eval sig⟩
def s18 : ExecTrace := runStep transition s17 i18
def bs19 : TamarinDyLean.Replay.Bindings := [(⟨"rs", .fresh⟩, .fresh 36), (⟨"DH_neutral", .msg⟩, .app "DH_neutral" []), (⟨"n", .msg⟩, .app "exp" [.pub "g", .fresh 30]), (⟨"pkIy", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 30]]), (⟨"pkRx", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]]), (⟨"pkRy", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]]), (⟨"r", .msg⟩, .app "DH_neutral" []), (⟨"capI", .pub⟩, .pub "KeyboardDisplay"), (⟨"capR", .pub⟩, .pub "KeyboardDisplay"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "bob")]
def i19 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs19, [38, 49])⟩
def s19 : ExecTrace := runStep transition s18 i19
def bs20 : TamarinDyLean.Replay.Bindings := [(⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .app "mult" [.fresh 30, .fresh 36]]]), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 30]]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]]), (⟨"capI", .pub⟩, .pub "KeyboardDisplay"), (⟨"capR", .pub⟩, .pub "KeyboardDisplay"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "bob")]
def i20 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [47, 15])⟩
def s20 : ExecTrace := runStep transition s19 i20
def bs21 : TamarinDyLean.Replay.Bindings := [(⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .app "mult" [.fresh 30, .fresh 36]]]), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 30]]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]]), (⟨"capI", .pub⟩, .pub "KeyboardDisplay"), (⟨"capR", .pub⟩, .pub "KeyboardDisplay"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "bob")]
def i21 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs21, [51, 23])⟩
def s21 : ExecTrace := runStep transition s20 i21
def bs22 : TamarinDyLean.Replay.Bindings := [(⟨"passkeyi", .msg⟩, .fresh 17), (⟨"passkeyr", .msg⟩, .fresh 25)]
def i22 : transition.Input := ⟨.rule ⟨31, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs22, [53, 19, 56, 27])⟩
def s22 : ExecTrace := runStep transition s21 i22
def bs23 : TamarinDyLean.Replay.Bindings := [(⟨"ni", .fresh⟩, .fresh 61), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .app "mult" [.fresh 30, .fresh 36]]]), (⟨"passkey", .msg⟩, .fresh 17), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 30]]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]]), (⟨"capI", .pub⟩, .pub "KeyboardDisplay"), (⟨"capR", .pub⟩, .pub "KeyboardDisplay"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "bob")]
def i23 : transition.Input := ⟨.rule ⟨14, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs23, [54, 59])⟩
def s23 : ExecTrace := runStep transition s22 i23
def i24 : transition.Input := ⟨.isend, (.app "hmac_sha256" [.fresh 61, .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 30]], .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]], .app "split1" [.fresh 17]]]] : GTerm).eval sig⟩
def s24 : ExecTrace := runStep transition s23 i24
def bs25 : TamarinDyLean.Replay.Bindings := [(⟨"nr", .fresh⟩, .fresh 68), (⟨"Ci", .msg⟩, .app "hmac_sha256" [.fresh 61, .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 30]], .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]], .app "split1" [.fresh 17]]]]), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .app "mult" [.fresh 30, .fresh 36]]]), (⟨"passkey", .msg⟩, .fresh 17), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 30]]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]]), (⟨"capI", .pub⟩, .pub "KeyboardDisplay"), (⟨"capR", .pub⟩, .pub "KeyboardDisplay"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "bob")]
def i25 : transition.Input := ⟨.rule ⟨20, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs25, [57, 60, 67])⟩
def s25 : ExecTrace := runStep transition s24 i25
def i26 : transition.Input := ⟨.isend, (.app "hmac_sha256" [.fresh 68, .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]], .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 30]], .app "split1" [.fresh 17]]]] : GTerm).eval sig⟩
def s26 : ExecTrace := runStep transition s25 i26
def bs27 : TamarinDyLean.Replay.Bindings := [(⟨"ni", .fresh⟩, .fresh 61), (⟨"Ci", .msg⟩, .app "hmac_sha256" [.fresh 61, .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 30]], .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]], .app "split1" [.fresh 17]]]]), (⟨"Cr", .msg⟩, .app "hmac_sha256" [.fresh 68, .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]], .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 30]], .app "split1" [.fresh 17]]]]), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .app "mult" [.fresh 30, .fresh 36]]]), (⟨"passkey", .msg⟩, .fresh 17), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 30]]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]]), (⟨"capI", .pub⟩, .pub "KeyboardDisplay"), (⟨"capR", .pub⟩, .pub "KeyboardDisplay"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "bob")]
def i27 : transition.Input := ⟨.rule ⟨15, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs27, [63, 74])⟩
def s27 : ExecTrace := runStep transition s26 i27
def i28 : transition.Input := ⟨.isend, (.fresh 61 : GTerm).eval sig⟩
def s28 : ExecTrace := runStep transition s27 i28
def bs29 : TamarinDyLean.Replay.Bindings := [(⟨"nr", .fresh⟩, .fresh 68), (⟨"Cr", .msg⟩, .app "hmac_sha256" [.fresh 68, .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]], .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 30]], .app "split1" [.fresh 17]]]]), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .app "mult" [.fresh 30, .fresh 36]]]), (⟨"ni", .msg⟩, .fresh 61), (⟨"passkey", .msg⟩, .fresh 17), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 30]]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]]), (⟨"capI", .pub⟩, .pub "KeyboardDisplay"), (⟨"capR", .pub⟩, .pub "KeyboardDisplay"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "bob")]
def i29 : transition.Input := ⟨.rule ⟨21, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs29, [70, 79])⟩
def s29 : ExecTrace := runStep transition s28 i29
def i30 : transition.Input := ⟨.isend, (.fresh 68 : GTerm).eval sig⟩
def s30 : ExecTrace := runStep transition s29 i30
def bs31 : TamarinDyLean.Replay.Bindings := [(⟨"ni", .fresh⟩, .fresh 61), (⟨"Ci", .msg⟩, .app "hmac_sha256" [.fresh 61, .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 30]], .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]], .app "split1" [.fresh 17]]]]), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .app "mult" [.fresh 30, .fresh 36]]]), (⟨"nr", .msg⟩, .fresh 68), (⟨"passkey", .msg⟩, .fresh 17), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 30]]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]]), (⟨"capI", .pub⟩, .pub "KeyboardDisplay"), (⟨"capR", .pub⟩, .pub "KeyboardDisplay"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "bob")]
def i31 : transition.Input := ⟨.rule ⟨16, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs31, [76, 84])⟩
def s31 : ExecTrace := runStep transition s30 i31
def bs32 : TamarinDyLean.Replay.Bindings := [(⟨"ni", .fresh⟩, .fresh 87), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .app "mult" [.fresh 30, .fresh 36]]]), (⟨"passkey", .msg⟩, .fresh 17), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 30]]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]]), (⟨"capI", .pub⟩, .pub "KeyboardDisplay"), (⟨"capR", .pub⟩, .pub "KeyboardDisplay"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "bob")]
def i32 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs32, [86])⟩
def s32 : ExecTrace := runStep transition s31 i32
def i33 : transition.Input := ⟨.isend, (.app "hmac_sha256" [.fresh 87, .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 30]], .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]], .app "split2" [.fresh 17]]]] : GTerm).eval sig⟩
def s33 : ExecTrace := runStep transition s32 i33
def bs34 : TamarinDyLean.Replay.Bindings := [(⟨"nr", .fresh⟩, .fresh 94), (⟨"Ci", .msg⟩, .app "hmac_sha256" [.fresh 87, .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 30]], .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]], .app "split2" [.fresh 17]]]]), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .app "mult" [.fresh 30, .fresh 36]]]), (⟨"passkey", .msg⟩, .fresh 17), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 30]]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]]), (⟨"capI", .pub⟩, .pub "KeyboardDisplay"), (⟨"capR", .pub⟩, .pub "KeyboardDisplay"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "bob")]
def i34 : transition.Input := ⟨.rule ⟨22, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs34, [81, 93])⟩
def s34 : ExecTrace := runStep transition s33 i34
def i35 : transition.Input := ⟨.isend, (.app "hmac_sha256" [.fresh 94, .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]], .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 30]], .app "split2" [.fresh 17]]]] : GTerm).eval sig⟩
def s35 : ExecTrace := runStep transition s34 i35
def bs36 : TamarinDyLean.Replay.Bindings := [(⟨"ni", .fresh⟩, .fresh 87), (⟨"Ci", .msg⟩, .app "hmac_sha256" [.fresh 87, .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 30]], .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]], .app "split2" [.fresh 17]]]]), (⟨"Cr", .msg⟩, .app "hmac_sha256" [.fresh 94, .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]], .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 30]], .app "split2" [.fresh 17]]]]), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .app "mult" [.fresh 30, .fresh 36]]]), (⟨"passkey", .msg⟩, .fresh 17), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 30]]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]]), (⟨"capI", .pub⟩, .pub "KeyboardDisplay"), (⟨"capR", .pub⟩, .pub "KeyboardDisplay"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "bob")]
def i36 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs36, [89, 100])⟩
def s36 : ExecTrace := runStep transition s35 i36
def i37 : transition.Input := ⟨.isend, (.fresh 87 : GTerm).eval sig⟩
def s37 : ExecTrace := runStep transition s36 i37
def bs38 : TamarinDyLean.Replay.Bindings := [(⟨"nr", .fresh⟩, .fresh 94), (⟨"Cr", .msg⟩, .app "hmac_sha256" [.fresh 94, .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]], .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 30]], .app "split2" [.fresh 17]]]]), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .app "mult" [.fresh 30, .fresh 36]]]), (⟨"ni", .msg⟩, .fresh 87), (⟨"passkey", .msg⟩, .fresh 17), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 30]]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]]), (⟨"capI", .pub⟩, .pub "KeyboardDisplay"), (⟨"capR", .pub⟩, .pub "KeyboardDisplay"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "bob")]
def i38 : transition.Input := ⟨.rule ⟨23, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs38, [96, 105])⟩
def s38 : ExecTrace := runStep transition s37 i38
def i39 : transition.Input := ⟨.isend, (.fresh 94 : GTerm).eval sig⟩
def s39 : ExecTrace := runStep transition s38 i39
def bs40 : TamarinDyLean.Replay.Bindings := [(⟨"ni", .fresh⟩, .fresh 87), (⟨"Ci", .msg⟩, .app "hmac_sha256" [.fresh 87, .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 30]], .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]], .app "split2" [.fresh 17]]]]), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .app "mult" [.fresh 30, .fresh 36]]]), (⟨"nr", .msg⟩, .fresh 94), (⟨"passkey", .msg⟩, .fresh 17), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 30]]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]]), (⟨"capI", .pub⟩, .pub "KeyboardDisplay"), (⟨"capR", .pub⟩, .pub "KeyboardDisplay"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "bob")]
def i40 : transition.Input := ⟨.rule ⟨19, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs40, [102, 110])⟩
def s40 : ExecTrace := runStep transition s39 i40
def bs41 : TamarinDyLean.Replay.Bindings := [(⟨"ni", .fresh⟩, .fresh 87), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .app "mult" [.fresh 30, .fresh 36]]]), (⟨"nr", .msg⟩, .fresh 94), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 30]]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]]), (⟨"ri", .msg⟩, .fresh 17), (⟨"rr", .msg⟩, .fresh 17), (⟨"capI", .pub⟩, .pub "KeyboardDisplay"), (⟨"capR", .pub⟩, .pub "KeyboardDisplay"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "bob")]
def i41 : transition.Input := ⟨.rule ⟨26, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs41, [112])⟩
def s41 : ExecTrace := runStep transition s40 i41
def i42 : transition.Input := ⟨.isend, (.app "hmac_sha256" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .app "mult" [.fresh 30, .fresh 36]]], .app "pair" [.fresh 87, .app "pair" [.fresh 94, .app "pair" [.fresh 17, .app "pair" [.pub "KeyboardDisplay", .app "pair" [.pub "alice", .pub "bob"]]]]]] : GTerm).eval sig⟩
def s42 : ExecTrace := runStep transition s41 i42
def bs43 : TamarinDyLean.Replay.Bindings := [(⟨"nr", .fresh⟩, .fresh 94), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .app "mult" [.fresh 30, .fresh 36]]]), (⟨"ni", .msg⟩, .fresh 87), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 30]]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]]), (⟨"ri", .msg⟩, .fresh 17), (⟨"rr", .msg⟩, .fresh 17), (⟨"capI", .pub⟩, .pub "KeyboardDisplay"), (⟨"capR", .pub⟩, .pub "KeyboardDisplay"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "bob")]
def i43 : transition.Input := ⟨.rule ⟨28, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs43, [107, 117])⟩
def s43 : ExecTrace := runStep transition s42 i43
def i44 : transition.Input := ⟨.isend, (.app "hmac_sha256" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .app "mult" [.fresh 30, .fresh 36]]], .app "pair" [.fresh 94, .app "pair" [.fresh 87, .app "pair" [.fresh 17, .app "pair" [.pub "KeyboardDisplay", .app "pair" [.pub "bob", .pub "alice"]]]]]] : GTerm).eval sig⟩
def s44 : ExecTrace := runStep transition s43 i44
def bs45 : TamarinDyLean.Replay.Bindings := [(⟨"ni", .fresh⟩, .fresh 87), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .app "mult" [.fresh 30, .fresh 36]]]), (⟨"ei", .msg⟩, .app "hmac_sha256" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .app "mult" [.fresh 30, .fresh 36]]], .app "pair" [.fresh 87, .app "pair" [.fresh 94, .app "pair" [.fresh 17, .app "pair" [.pub "KeyboardDisplay", .app "pair" [.pub "alice", .pub "bob"]]]]]]), (⟨"nr", .msg⟩, .fresh 94), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 30]]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]]), (⟨"ri", .msg⟩, .fresh 17), (⟨"rr", .msg⟩, .fresh 17), (⟨"capI", .pub⟩, .pub "KeyboardDisplay"), (⟨"capR", .pub⟩, .pub "KeyboardDisplay"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "bob")]
def i45 : transition.Input := ⟨.rule ⟨27, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs45, [114, 122])⟩
def s45 : ExecTrace := runStep transition s44 i45
def bs46 : TamarinDyLean.Replay.Bindings := [(⟨"ni", .fresh⟩, .fresh 87), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .app "mult" [.fresh 30, .fresh 36]]]), (⟨"nr", .msg⟩, .fresh 94), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 30]]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]]), (⟨"capI", .pub⟩, .pub "KeyboardDisplay"), (⟨"capR", .pub⟩, .pub "KeyboardDisplay"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "bob")]
def i46 : transition.Input := ⟨.rule ⟨29, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs46, [124])⟩
def s46 : ExecTrace := runStep transition s45 i46
def i47 : transition.Input := ⟨.isend, (.app "senc" [.pub "init", .app "hmac_sha256" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .app "mult" [.fresh 30, .fresh 36]]], .app "pair" [.fresh 87, .app "pair" [.fresh 94, .app "pair" [.pub "bredr", .app "pair" [.pub "alice", .pub "bob"]]]]]] : GTerm).eval sig⟩
def s47 : ExecTrace := runStep transition s46 i47
def bs48 : TamarinDyLean.Replay.Bindings := [(⟨"nr", .fresh⟩, .fresh 94), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .app "mult" [.fresh 30, .fresh 36]]]), (⟨"ni", .msg⟩, .fresh 87), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 30]]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]]), (⟨"capI", .pub⟩, .pub "KeyboardDisplay"), (⟨"capR", .pub⟩, .pub "KeyboardDisplay"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "bob")]
def i48 : transition.Input := ⟨.rule ⟨30, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs48, [119, 129])⟩
def s48 : ExecTrace := runStep transition s47 i48
theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_SecPEioSecPEio.CreateDevice.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_SecPEioSecPEio.CreateDevice.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (Deriv.sound sig s2 (.sent 5) _ (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_SecPEioSecPEio.InitPreparePairing.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (Deriv.sound sig s4 (.sent 2) _ (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_SecPEioSecPEio.RespPreparePairing.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_SecPEioSecPEio.InitPrepareSecPE.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_SecPEioSecPEio.InitChooseSecPEio.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_SecPEioSecPEio.RespPrepareSecPE.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_SecPEioSecPEio.RespChooseSecPEio.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_SecPEioSecPEio.InitSendPublicKey.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (Deriv.sound sig s11 (.sent 33) _ (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_SecPEioSecPEio.RespSendPublicKey.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (Deriv.sound sig s13 (.sent 39) _ (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_SecPEioSecPEio.InitRecvPublicKey.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (Deriv.sound sig s15 (.app "DH_neutral" []) _ (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_SecPEioSecPEio.InitDeriveNormalDHKey.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (Deriv.sound sig s17 (.app "DH_neutral" []) _ (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_SecPEioSecPEio.RespDeriveNormalDHKey.deep bs19 (by native_decide) (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_SecPEioSecPEio.InitTriggerSecPE.deep bs20 (by native_decide) (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_SecPEioSecPEio.RespTriggerSecPE.deep bs21 (by native_decide) (by native_decide))
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_SecPEioSecPEio.UserInoutInitInoutResp.deep bs22 (by native_decide) (by native_decide))
theorem r23 : s23.Reachable transition := reachable_step r22 i23 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_SecPEioSecPEio.InitSecPESendConfirm1.deep bs23 (by native_decide) (by native_decide))
theorem r24 : s24.Reachable transition := reachable_step r23 i24 (Deriv.sound sig s23 (.sent 65) _ (by native_decide))
theorem r25 : s25.Reachable transition := reachable_step r24 i25 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_SecPEioSecPEio.RespSecPESendConfirm1.deep bs25 (by native_decide) (by native_decide))
theorem r26 : s26.Reachable transition := reachable_step r25 i26 (Deriv.sound sig s25 (.sent 72) _ (by native_decide))
theorem r27 : s27.Reachable transition := reachable_step r26 i27 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_SecPEioSecPEio.InitSecPESendRandom1.deep bs27 (by native_decide) (by native_decide))
theorem r28 : s28.Reachable transition := reachable_step r27 i28 (Deriv.sound sig s27 (.sent 77) _ (by native_decide))
theorem r29 : s29.Reachable transition := reachable_step r28 i29 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_SecPEioSecPEio.RespSecPESendRandom1.deep bs29 (by native_decide) (by native_decide))
theorem r30 : s30.Reachable transition := reachable_step r29 i30 (Deriv.sound sig s29 (.sent 82) _ (by native_decide))
theorem r31 : s31.Reachable transition := reachable_step r30 i31 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_SecPEioSecPEio.InitSecPERecvRandom1.deep bs31 (by native_decide) (by native_decide))
theorem r32 : s32.Reachable transition := reachable_step r31 i32 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_SecPEioSecPEio.InitSecPESendConfirm2.deep bs32 (by native_decide) (by native_decide))
theorem r33 : s33.Reachable transition := reachable_step r32 i33 (Deriv.sound sig s32 (.sent 91) _ (by native_decide))
theorem r34 : s34.Reachable transition := reachable_step r33 i34 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_SecPEioSecPEio.RespSecPESendConfirm2.deep bs34 (by native_decide) (by native_decide))
theorem r35 : s35.Reachable transition := reachable_step r34 i35 (Deriv.sound sig s34 (.sent 98) _ (by native_decide))
theorem r36 : s36.Reachable transition := reachable_step r35 i36 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_SecPEioSecPEio.InitSecPESendRandom2.deep bs36 (by native_decide) (by native_decide))
theorem r37 : s37.Reachable transition := reachable_step r36 i37 (Deriv.sound sig s36 (.sent 103) _ (by native_decide))
theorem r38 : s38.Reachable transition := reachable_step r37 i38 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_SecPEioSecPEio.RespSecPESendRandom2.deep bs38 (by native_decide) (by native_decide))
theorem r39 : s39.Reachable transition := reachable_step r38 i39 (Deriv.sound sig s38 (.sent 108) _ (by native_decide))
theorem r40 : s40.Reachable transition := reachable_step r39 i40 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_SecPEioSecPEio.InitSecPERecvRandom2.deep bs40 (by native_decide) (by native_decide))
theorem r41 : s41.Reachable transition := reachable_step r40 i41 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_SecPEioSecPEio.InitDHKeyCheck.deep bs41 (by native_decide) (by native_decide))
theorem r42 : s42.Reachable transition := reachable_step r41 i42 (Deriv.sound sig s41 (.sent 115) _ (by native_decide))
theorem r43 : s43.Reachable transition := reachable_step r42 i43 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_SecPEioSecPEio.RespDHKeyCheck.deep bs43 (by native_decide) (by native_decide))
theorem r44 : s44.Reachable transition := reachable_step r43 i44 (Deriv.sound sig s43 (.sent 120) _ (by native_decide))
theorem r45 : s45.Reachable transition := reachable_step r44 i45 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_SecPEioSecPEio.InitDoneDHKeyCheck.deep bs45 (by native_decide) (by native_decide))
theorem r46 : s46.Reachable transition := reachable_step r45 i46 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_SecPEioSecPEio.InitSecSendmsg.deep bs46 (by native_decide) (by native_decide))
theorem r47 : s47.Reachable transition := reachable_step r46 i47 (Deriv.sound sig s46 (.sent 127) _ (by native_decide))
theorem r48 : s48.Reachable transition := reachable_step r47 i48 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_SecPEioSecPEio.RespSecSendmsg.deep bs48 (by native_decide) (by native_decide))
#tamarin_model_correspondence
namespace At48
theorem reachable : s48.Reachable transition := r48
theorem linear : Linear TamarinDyLean.DFact s48 := linear_of_nodup s48 (by native_decide)
theorem restrictions_hold : theoryData.restrictionsHold s48 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
namespace Claim1
theorem proof : BluetoothClassicPairing_SecPEioSecPEio.secPEio_secPEio_functional := (semantics_iff BluetoothClassicPairing_SecPEioSecPEio.secPEio_secPEio_functional.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s48, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s48) (by native_decide)⟩
end Claim1
end At48
end BluetoothClassicPairing_SecPEioSecPEio.Replay

namespace BluetoothClassicPairing_SecPEioSecPEio

/-- Both devices complete pairing and exchange the application message. -/
theorem secPEio_secPEio_functional_proof : secPEio_secPEio_functional := Replay.At48.Claim1.proof

end BluetoothClassicPairing_SecPEioSecPEio
