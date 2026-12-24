import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecPEioLegPEi.Theory
import TamarinDyLean.Replay.Semantics

/-! Executable attack witness refuting `secPEio_legPEi_auth_init`, `secPEio_legPEi_auth_resp`,
and `secPEio_legPEi_weaksecret_resp` in the `SecPEioLegPEi` BLE configuration:
the adversary reflects the initiator's Secure Passkey Entry run to complete
the initiator without the responder, recovers both passkey halves via `Oracle_f4`
and `recover`, impersonates an initiator to complete Legacy Passkey Entry
with the responder, and derives the responder's session key. -/

#tamarin_dylean BluetoothLowEnergyPairing_SecPEioLegPEi.deep as BluetoothLowEnergyPairing_SecPEioLegPEi.Replay
namespace BluetoothLowEnergyPairing_SecPEioLegPEi.Replay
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
def i4 : transition.Input := ⟨.isend, (.app "pair" [.pub "bob", .app "pair" [.pub "cap", .pub "strong"]] : GTerm).eval sig⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "bob"), (⟨"idR", .pub⟩, .pub "alice"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i5 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [1, 8])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i6 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [6])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "bob"), (⟨"idR", .pub⟩, .pub "alice"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i7 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [10])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"passkey", .fresh⟩, .fresh 16), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i8 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [13])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "bob"), (⟨"idR", .pub⟩, .pub "alice"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i9 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [15])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"is", .fresh⟩, .fresh 25), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i10 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [20])⟩
def s10 : ExecTrace := runStep transition s9 i10
def i11 : transition.Input := ⟨.isend, (.app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 25]], .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 25]]] : GTerm).eval sig⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"is", .fresh⟩, .fresh 25), (⟨"pkI", .msg⟩, .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 25]], .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 25]]]), (⟨"pkR", .msg⟩, .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 25]], .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 25]]]), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i12 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [27, 30])⟩
def s12 : ExecTrace := runStep transition s11 i12
def i13 : transition.Input := ⟨.isend, (.app "DH_neutral" [] : GTerm).eval sig⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"is", .fresh⟩, .fresh 25), (⟨"n", .msg⟩, .app "exp" [.pub "g", .fresh 25]), (⟨"pkIx", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 25]]), (⟨"pkIy", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 25]]), (⟨"pkRy", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 25]]), (⟨"r", .msg⟩, .app "DH_neutral" []), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i14 : transition.Input := ⟨.rule ⟨14, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [32, 34])⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .app "mult" [.fresh 25, .fresh 25]]]), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 25]]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 25]]), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i15 : transition.Input := ⟨.rule ⟨15, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [36, 12])⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"passkey", .msg⟩, .fresh 16)]
def i16 : transition.Input := ⟨.rule ⟨28, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [38, 18, 23, 22])⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"ni", .fresh⟩, .fresh 43), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .app "mult" [.fresh 25, .fresh 25]]]), (⟨"passkey", .msg⟩, .fresh 16), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 25]]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 25]]), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i17 : transition.Input := ⟨.rule ⟨16, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [39, 41])⟩
def s17 : ExecTrace := runStep transition s16 i17
def i18 : transition.Input := ⟨.isend, (.app "aes_cmac" [.fresh 43, .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 25]], .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 25]], .app "split1" [.fresh 16]]]] : GTerm).eval sig⟩
def s18 : ExecTrace := runStep transition s17 i18
def bs19 : TamarinDyLean.Replay.Bindings := [(⟨"ni", .fresh⟩, .fresh 43), (⟨"Ci", .msg⟩, .app "aes_cmac" [.fresh 43, .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 25]], .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 25]], .app "split1" [.fresh 16]]]]), (⟨"Cr", .msg⟩, .app "aes_cmac" [.fresh 43, .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 25]], .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 25]], .app "split1" [.fresh 16]]]]), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .app "mult" [.fresh 25, .fresh 25]]]), (⟨"passkey", .msg⟩, .fresh 16), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 25]]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 25]]), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i19 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs19, [45, 49])⟩
def s19 : ExecTrace := runStep transition s18 i19
def i20 : transition.Input := ⟨.isend, (.fresh 43 : GTerm).eval sig⟩
def s20 : ExecTrace := runStep transition s19 i20
def bs21 : TamarinDyLean.Replay.Bindings := [(⟨"ni", .fresh⟩, .fresh 43), (⟨"Ci", .msg⟩, .app "aes_cmac" [.fresh 43, .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 25]], .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 25]], .app "split1" [.fresh 16]]]]), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .app "mult" [.fresh 25, .fresh 25]]]), (⟨"nr", .msg⟩, .fresh 43), (⟨"passkey", .msg⟩, .fresh 16), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 25]]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 25]]), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i21 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs21, [51, 54])⟩
def s21 : ExecTrace := runStep transition s20 i21
def i22 : transition.Input := ⟨.isend, (.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 25]] : GTerm).eval sig⟩
def s22 : ExecTrace := runStep transition s21 i22
def i23 : transition.Input := ⟨.isend, (.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 25]] : GTerm).eval sig⟩
def s23 : ExecTrace := runStep transition s22 i23
def i24 : transition.Input := ⟨.isend, (.fresh 43 : GTerm).eval sig⟩
def s24 : ExecTrace := runStep transition s23 i24
def i25 : transition.Input := ⟨.isend, (.app "aes_cmac" [.fresh 43, .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 25]], .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 25]], .app "split1" [.fresh 16]]]] : GTerm).eval sig⟩
def s25 : ExecTrace := runStep transition s24 i25
def bs26 : TamarinDyLean.Replay.Bindings := [(⟨"n", .msg⟩, .fresh 43), (⟨"pk1", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 25]]), (⟨"pk2", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 25]]), (⟨"s", .msg⟩, .app "split1" [.fresh 16])]
def i26 : transition.Input := ⟨.rule ⟨22, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs26, [46, 58, 60, 62, 64])⟩
def s26 : ExecTrace := runStep transition s25 i26
def bs27 : TamarinDyLean.Replay.Bindings := [(⟨"ni", .fresh⟩, .fresh 67), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .app "mult" [.fresh 25, .fresh 25]]]), (⟨"passkey", .msg⟩, .fresh 16), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 25]]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 25]]), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i27 : transition.Input := ⟨.rule ⟨19, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs27, [56])⟩
def s27 : ExecTrace := runStep transition s26 i27
def i28 : transition.Input := ⟨.isend, (.app "aes_cmac" [.fresh 67, .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 25]], .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 25]], .app "split2" [.fresh 16]]]] : GTerm).eval sig⟩
def s28 : ExecTrace := runStep transition s27 i28
def bs29 : TamarinDyLean.Replay.Bindings := [(⟨"ni", .fresh⟩, .fresh 67), (⟨"Ci", .msg⟩, .app "aes_cmac" [.fresh 67, .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 25]], .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 25]], .app "split2" [.fresh 16]]]]), (⟨"Cr", .msg⟩, .app "aes_cmac" [.fresh 67, .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 25]], .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 25]], .app "split2" [.fresh 16]]]]), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .app "mult" [.fresh 25, .fresh 25]]]), (⟨"passkey", .msg⟩, .fresh 16), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 25]]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 25]]), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i29 : transition.Input := ⟨.rule ⟨20, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs29, [69, 73])⟩
def s29 : ExecTrace := runStep transition s28 i29
def i30 : transition.Input := ⟨.isend, (.fresh 67 : GTerm).eval sig⟩
def s30 : ExecTrace := runStep transition s29 i30
def bs31 : TamarinDyLean.Replay.Bindings := [(⟨"ni", .fresh⟩, .fresh 67), (⟨"Ci", .msg⟩, .app "aes_cmac" [.fresh 67, .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 25]], .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 25]], .app "split2" [.fresh 16]]]]), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .app "mult" [.fresh 25, .fresh 25]]]), (⟨"nr", .msg⟩, .fresh 67), (⟨"passkey", .msg⟩, .fresh 16), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 25]]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 25]]), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i31 : transition.Input := ⟨.rule ⟨21, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs31, [75, 78])⟩
def s31 : ExecTrace := runStep transition s30 i31
def i32 : transition.Input := ⟨.isend, (.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 25]] : GTerm).eval sig⟩
def s32 : ExecTrace := runStep transition s31 i32
def i33 : transition.Input := ⟨.isend, (.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 25]] : GTerm).eval sig⟩
def s33 : ExecTrace := runStep transition s32 i33
def i34 : transition.Input := ⟨.isend, (.fresh 67 : GTerm).eval sig⟩
def s34 : ExecTrace := runStep transition s33 i34
def i35 : transition.Input := ⟨.isend, (.app "aes_cmac" [.fresh 67, .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 25]], .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 25]], .app "split2" [.fresh 16]]]] : GTerm).eval sig⟩
def s35 : ExecTrace := runStep transition s34 i35
def bs36 : TamarinDyLean.Replay.Bindings := [(⟨"n", .msg⟩, .fresh 67), (⟨"pk1", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 25]]), (⟨"pk2", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 25]]), (⟨"s", .msg⟩, .app "split2" [.fresh 16])]
def i36 : transition.Input := ⟨.rule ⟨22, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs36, [70, 82, 84, 86, 88])⟩
def s36 : ExecTrace := runStep transition s35 i36
def bs37 : TamarinDyLean.Replay.Bindings := [(⟨"ni", .fresh⟩, .fresh 67), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .app "mult" [.fresh 25, .fresh 25]]]), (⟨"nr", .msg⟩, .fresh 67), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 25]]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 25]]), (⟨"ri", .msg⟩, .fresh 16), (⟨"rr", .msg⟩, .fresh 16), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i37 : transition.Input := ⟨.rule ⟨24, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs37, [80])⟩
def s37 : ExecTrace := runStep transition s36 i37
def i38 : transition.Input := ⟨.isend, (.app "aes_cmac" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .app "mult" [.fresh 25, .fresh 25]]], .app "pair" [.fresh 67, .app "pair" [.fresh 67, .app "pair" [.fresh 16, .app "pair" [.pub "cap", .app "pair" [.pub "alice", .pub "alice"]]]]]] : GTerm).eval sig⟩
def s38 : ExecTrace := runStep transition s37 i38
def bs39 : TamarinDyLean.Replay.Bindings := [(⟨"ni", .fresh⟩, .fresh 67), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .app "mult" [.fresh 25, .fresh 25]]]), (⟨"ei", .msg⟩, .app "aes_cmac" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .app "mult" [.fresh 25, .fresh 25]]], .app "pair" [.fresh 67, .app "pair" [.fresh 67, .app "pair" [.fresh 16, .app "pair" [.pub "cap", .app "pair" [.pub "alice", .pub "alice"]]]]]]), (⟨"nr", .msg⟩, .fresh 67), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 25]]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 25]]), (⟨"ri", .msg⟩, .fresh 16), (⟨"rr", .msg⟩, .fresh 16), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i39 : transition.Input := ⟨.rule ⟨25, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs39, [92, 95])⟩
def s39 : ExecTrace := runStep transition s38 i39
def bs40 : TamarinDyLean.Replay.Bindings := [(⟨"ni", .fresh⟩, .fresh 67), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .app "mult" [.fresh 25, .fresh 25]]]), (⟨"nr", .msg⟩, .fresh 67), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 25]]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 25]]), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i40 : transition.Input := ⟨.rule ⟨26, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs40, [97])⟩
def s40 : ExecTrace := runStep transition s39 i40
def bs41 : TamarinDyLean.Replay.Bindings := []
def i41 : transition.Input := ⟨.rule ⟨33, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs41, [99])⟩
def s41 : ExecTrace := runStep transition s40 i41
def bs42 : TamarinDyLean.Replay.Bindings := [(⟨"ni", .fresh⟩, .fresh 67), (⟨"chosenKeysize", .msg⟩, .pub "strong"), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .app "mult" [.fresh 25, .fresh 25]]]), (⟨"nr", .msg⟩, .fresh 67), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 25]]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 25]]), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i42 : transition.Input := ⟨.rule ⟨27, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs42, [100, 102])⟩
def s42 : ExecTrace := runStep transition s41 i42
def bs43 : TamarinDyLean.Replay.Bindings := [(⟨"passkey", .msg⟩, .fresh 16), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "bob"), (⟨"idR", .pub⟩, .pub "alice"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i43 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs43, [24, 42])⟩
def s43 : ExecTrace := runStep transition s42 i43
def i44 : transition.Input := ⟨.isend, (.app "c1" [.app "low_entropy" [.fresh 16], .pub "ni", .pub "cap", .pub "cap", .pub "bob", .pub "alice", .pub "strong", .pub "strong"] : GTerm).eval sig⟩
def s44 : ExecTrace := runStep transition s43 i44
def bs45 : TamarinDyLean.Replay.Bindings := [(⟨"nr", .fresh⟩, .fresh 112), (⟨"Ci", .msg⟩, .app "c1" [.app "low_entropy" [.fresh 16], .pub "ni", .pub "cap", .pub "cap", .pub "bob", .pub "alice", .pub "strong", .pub "strong"]), (⟨"TK", .msg⟩, .app "low_entropy" [.fresh 16]), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "bob"), (⟨"idR", .pub⟩, .pub "alice"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i45 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs45, [108, 111])⟩
def s45 : ExecTrace := runStep transition s44 i45
def i46 : transition.Input := ⟨.isend, (.pub "ni" : GTerm).eval sig⟩
def s46 : ExecTrace := runStep transition s45 i46
def bs47 : TamarinDyLean.Replay.Bindings := [(⟨"nr", .fresh⟩, .fresh 112), (⟨"Cr", .msg⟩, .app "c1" [.app "low_entropy" [.fresh 16], .fresh 112, .pub "cap", .pub "cap", .pub "bob", .pub "alice", .pub "strong", .pub "strong"]), (⟨"TK", .msg⟩, .app "low_entropy" [.fresh 16]), (⟨"ni", .msg⟩, .pub "ni"), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "bob"), (⟨"idR", .pub⟩, .pub "alice"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i47 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs47, [114, 117])⟩
def s47 : ExecTrace := runStep transition s46 i47
def bs48 : TamarinDyLean.Replay.Bindings := [(⟨"ni", .fresh⟩, .fresh 112), (⟨"nr", .fresh⟩, .fresh 112), (⟨"Ci", .msg⟩, .app "c1" [.app "low_entropy" [.fresh 16], .pub "ni", .pub "cap", .pub "cap", .pub "bob", .pub "alice", .pub "strong", .pub "strong"]), (⟨"Cr", .msg⟩, .app "c1" [.app "low_entropy" [.fresh 16], .fresh 112, .pub "cap", .pub "cap", .pub "bob", .pub "alice", .pub "strong", .pub "strong"]), (⟨"TK", .msg⟩, .app "low_entropy" [.fresh 16]), (⟨"ni", .msg⟩, .pub "ni"), (⟨"nr", .msg⟩, .fresh 112), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "bob"), (⟨"idR", .pub⟩, .pub "alice"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i48 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs48, [119])⟩
def s48 : ExecTrace := runStep transition s47 i48
def bs49 : TamarinDyLean.Replay.Bindings := []
def i49 : transition.Input := ⟨.rule ⟨29, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs49, [122])⟩
def s49 : ExecTrace := runStep transition s48 i49
def bs50 : TamarinDyLean.Replay.Bindings := [(⟨"ni", .fresh⟩, .fresh 112), (⟨"nr", .fresh⟩, .fresh 112), (⟨"Ci", .msg⟩, .app "c1" [.app "low_entropy" [.fresh 16], .pub "ni", .pub "cap", .pub "cap", .pub "bob", .pub "alice", .pub "strong", .pub "strong"]), (⟨"Cr", .msg⟩, .app "c1" [.app "low_entropy" [.fresh 16], .fresh 112, .pub "cap", .pub "cap", .pub "bob", .pub "alice", .pub "strong", .pub "strong"]), (⟨"TK", .msg⟩, .app "low_entropy" [.fresh 16]), (⟨"chosenKeysize", .msg⟩, .pub "strong"), (⟨"ni", .msg⟩, .pub "ni"), (⟨"nr", .msg⟩, .fresh 112), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "bob"), (⟨"idR", .pub⟩, .pub "alice"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i50 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs50, [123, 125])⟩
def s50 : ExecTrace := runStep transition s49 i50
def i51 : transition.Input := ⟨.isend, (.app "reduce_key" [.app "s1" [.app "low_entropy" [.fresh 16], .pub "ni", .fresh 112], .pub "strong"] : GTerm).eval sig⟩
def s51 : ExecTrace := runStep transition s50 i51
theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecPEioLegPEi.CreateDevice.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.sent 2) _ (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecPEioLegPEi.InitPreparePairing.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (Deriv.sound sig s3 (.app "pair" [.pub "bob", .app "pair" [.pub "cap", .pub "strong"]]) _ (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecPEioLegPEi.RespPreparePairing.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecPEioLegPEi.InitPrepareSecPE.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecPEioLegPEi.RespPrepareLegPE.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecPEioLegPEi.InitChooseSecPEio.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecPEioLegPEi.RespDoLegPEi.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecPEioLegPEi.InitSendPublicKey.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (Deriv.sound sig s10 (.sent 28) _ (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecPEioLegPEi.InitRecvPublicKey.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (Deriv.sound sig s12 (.app "DH_neutral" []) _ (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecPEioLegPEi.InitDeriveNormalDHKey.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecPEioLegPEi.InitTriggerSecPE.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecPEioLegPEi.UserInoutInitInputResp.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecPEioLegPEi.InitSecPESendConfirm1.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (Deriv.sound sig s17 (.sent 47) _ (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecPEioLegPEi.InitSecPESendRandom1.deep bs19 (by native_decide) (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (Deriv.sound sig s19 (.sent 52) _ (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecPEioLegPEi.InitSecPERecvRandom1.deep bs21 (by native_decide) (by native_decide))
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (Deriv.sound sig s21 (.app "fst" [.sent 28]) _ (by native_decide))
theorem r23 : s23.Reachable transition := reachable_step r22 i23 (Deriv.sound sig s22 (.app "fst" [.sent 28]) _ (by native_decide))
theorem r24 : s24.Reachable transition := reachable_step r23 i24 (Deriv.sound sig s23 (.sent 52) _ (by native_decide))
theorem r25 : s25.Reachable transition := reachable_step r24 i25 (Deriv.sound sig s24 (.sent 47) _ (by native_decide))
theorem r26 : s26.Reachable transition := reachable_step r25 i26 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecPEioLegPEi.Oracle_f4.deep bs26 (by native_decide) (by native_decide))
theorem r27 : s27.Reachable transition := reachable_step r26 i27 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecPEioLegPEi.InitSecPESendConfirm2.deep bs27 (by native_decide) (by native_decide))
theorem r28 : s28.Reachable transition := reachable_step r27 i28 (Deriv.sound sig s27 (.sent 71) _ (by native_decide))
theorem r29 : s29.Reachable transition := reachable_step r28 i29 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecPEioLegPEi.InitSecPESendRandom2.deep bs29 (by native_decide) (by native_decide))
theorem r30 : s30.Reachable transition := reachable_step r29 i30 (Deriv.sound sig s29 (.sent 76) _ (by native_decide))
theorem r31 : s31.Reachable transition := reachable_step r30 i31 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecPEioLegPEi.InitSecPERecvRandom2.deep bs31 (by native_decide) (by native_decide))
theorem r32 : s32.Reachable transition := reachable_step r31 i32 (Deriv.sound sig s31 (.app "fst" [.sent 28]) _ (by native_decide))
theorem r33 : s33.Reachable transition := reachable_step r32 i33 (Deriv.sound sig s32 (.app "fst" [.sent 28]) _ (by native_decide))
theorem r34 : s34.Reachable transition := reachable_step r33 i34 (Deriv.sound sig s33 (.sent 76) _ (by native_decide))
theorem r35 : s35.Reachable transition := reachable_step r34 i35 (Deriv.sound sig s34 (.sent 71) _ (by native_decide))
theorem r36 : s36.Reachable transition := reachable_step r35 i36 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecPEioLegPEi.Oracle_f4.deep bs36 (by native_decide) (by native_decide))
theorem r37 : s37.Reachable transition := reachable_step r36 i37 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecPEioLegPEi.InitDHKeyCheck.deep bs37 (by native_decide) (by native_decide))
theorem r38 : s38.Reachable transition := reachable_step r37 i38 (Deriv.sound sig s37 (.sent 93) _ (by native_decide))
theorem r39 : s39.Reachable transition := reachable_step r38 i39 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecPEioLegPEi.InitDoneDHKeyCheck.deep bs39 (by native_decide) (by native_decide))
theorem r40 : s40.Reachable transition := reachable_step r39 i40 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecPEioLegPEi.InitSecChooseKeysize.deep bs40 (by native_decide) (by native_decide))
theorem r41 : s41.Reachable transition := reachable_step r40 i41 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecPEioLegPEi.InitSelectKeysizeSS.deep bs41 (by native_decide) (by native_decide))
theorem r42 : s42.Reachable transition := reachable_step r41 i42 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecPEioLegPEi.InitSecSendmsg.deep bs42 (by native_decide) (by native_decide))
theorem r43 : s43.Reachable transition := reachable_step r42 i43 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecPEioLegPEi.RespStartLegPE.deep bs43 (by native_decide) (by native_decide))
theorem r44 : s44.Reachable transition := reachable_step r43 i44 (Deriv.sound sig s43 (.app "c1" [.app "low_entropy" [.app "recover" [.sent 66, .sent 90]], .pub "ni", .pub "cap", .pub "cap", .pub "bob", .pub "alice", .pub "strong", .pub "strong"]) _ (by native_decide))
theorem r45 : s45.Reachable transition := reachable_step r44 i45 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecPEioLegPEi.RespPairingConfirm.deep bs45 (by native_decide) (by native_decide))
theorem r46 : s46.Reachable transition := reachable_step r45 i46 (Deriv.sound sig s45 (.pub "ni") _ (by native_decide))
theorem r47 : s47.Reachable transition := reachable_step r46 i47 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecPEioLegPEi.RespPairingRandom.deep bs47 (by native_decide) (by native_decide))
theorem r48 : s48.Reachable transition := reachable_step r47 i48 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecPEioLegPEi.RespLegChooseKeysize.deep bs48 (by native_decide) (by native_decide))
theorem r49 : s49.Reachable transition := reachable_step r48 i49 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecPEioLegPEi.RespSelectKeysizeSS.deep bs49 (by native_decide) (by native_decide))
theorem r50 : s50.Reachable transition := reachable_step r49 i50 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecPEioLegPEi.RespDeriveSTK.deep bs50 (by native_decide) (by native_decide))
theorem r51 : s51.Reachable transition := reachable_step r50 i51 (Deriv.sound sig s50 (.app "reduce_key" [.app "s1" [.app "low_entropy" [.app "recover" [.sent 66, .sent 90]], .pub "ni", .sent 120], .pub "strong"]) _ (by native_decide))
#tamarin_model_correspondence
namespace At51
theorem reachable : s51.Reachable transition := r51
theorem linear : Linear TamarinDyLean.DFact s51 := linear_of_nodup s51 (by native_decide)
theorem restrictions_hold : theoryData.restrictionsHold s51 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
namespace Claim1
theorem refutation : ¬ BluetoothLowEnergyPairing_SecPEioLegPEi.secPEio_legPEi_auth_init := fun h => TamarinDyLean.ev_false (actionAt_iff s51) (by native_decide) (((semantics_iff BluetoothLowEnergyPairing_SecPEioLegPEi.secPEio_legPEi_auth_init.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s51 reachable linear restrictions_hold)
end Claim1
namespace Claim2
theorem refutation : ¬ BluetoothLowEnergyPairing_SecPEioLegPEi.secPEio_legPEi_auth_resp := fun h => TamarinDyLean.ev_false (actionAt_iff s51) (by native_decide) (((semantics_iff BluetoothLowEnergyPairing_SecPEioLegPEi.secPEio_legPEi_auth_resp.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s51 reachable linear restrictions_hold)
end Claim2
namespace Claim3
theorem refutation : ¬ BluetoothLowEnergyPairing_SecPEioLegPEi.secPEio_legPEi_weaksecret_resp := fun h => TamarinDyLean.ev_false (actionAt_iff s51) (by native_decide) (((semantics_iff BluetoothLowEnergyPairing_SecPEioLegPEi.secPEio_legPEi_weaksecret_resp.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s51 reachable linear restrictions_hold)
end Claim3
end At51
end BluetoothLowEnergyPairing_SecPEioLegPEi.Replay

namespace BluetoothLowEnergyPairing_SecPEioLegPEi

theorem secPEio_legPEi_auth_init_refutation : ¬ secPEio_legPEi_auth_init := Replay.At51.Claim1.refutation

theorem secPEio_legPEi_auth_resp_refutation : ¬ secPEio_legPEi_auth_resp := Replay.At51.Claim2.refutation

theorem secPEio_legPEi_weaksecret_resp_refutation : ¬ secPEio_legPEi_weaksecret_resp := Replay.At51.Claim3.refutation

end BluetoothLowEnergyPairing_SecPEioLegPEi
