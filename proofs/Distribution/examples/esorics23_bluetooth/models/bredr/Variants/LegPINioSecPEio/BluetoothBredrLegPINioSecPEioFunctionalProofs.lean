import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.LegPINioSecPEio.Theory
import TamarinDyLean.Replay.Semantics

/-! Functional trace witness for the published LegPINioSecPEio BREDR pairing flags. -/

#tamarin_dylean BluetoothClassicPairing_LegPINioSecPEio.deep as BluetoothClassicPairing_LegPINioSecPEio.Replay
namespace BluetoothClassicPairing_LegPINioSecPEio.Replay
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
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"passkey", .fresh⟩, .fresh 10), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice")]
def i5 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [9])⟩
def s5 : ExecTrace := runStep transition s4 i5
def i6 : transition.Input := ⟨.isend, (.app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .pub "g"], .app "e" [.pub "C", .app "DH_neutral" [], .pub "g"]] : GTerm).eval sig⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"rs", .fresh⟩, .fresh 17), (⟨"pkI", .msg⟩, .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .pub "g"], .app "e" [.pub "C", .app "DH_neutral" [], .pub "g"]]), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice")]
def i7 : transition.Input := ⟨.rule ⟨19, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [14, 16])⟩
def s7 : ExecTrace := runStep transition s6 i7
def i8 : transition.Input := ⟨.isend, (.app "DH_neutral" [] : GTerm).eval sig⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"rs", .fresh⟩, .fresh 17), (⟨"n", .msg⟩, .pub "g"), (⟨"pkIy", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .pub "g"]), (⟨"pkRx", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 17]]), (⟨"pkRy", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 17]]), (⟨"r", .msg⟩, .app "DH_neutral" []), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice")]
def i9 : transition.Input := ⟨.rule ⟨20, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [19, 22])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 17]]), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .pub "g"]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 17]]), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice")]
def i10 : transition.Input := ⟨.rule ⟨21, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [24, 8])⟩
def s10 : ExecTrace := runStep transition s9 i10
def i11 : transition.Input := ⟨.isend, (.app "pair" [.pub "alice", .pub "cap"] : GTerm).eval sig⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice")]
def i12 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [1, 29])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice")]
def i13 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [31])⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"pin", .fresh⟩, .fresh 35), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice")]
def i14 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [34])⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"passkeyi", .msg⟩, .fresh 35), (⟨"passkeyr", .msg⟩, .fresh 10)]
def i15 : transition.Input := ⟨.rule ⟨30, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [38, 37, 26, 12])⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"in_rand", .fresh⟩, .fresh 43), (⟨"pin", .msg⟩, .fresh 35), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice")]
def i16 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [39, 41])⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"rand_i", .fresh⟩, .fresh 48), (⟨"Kinit", .msg⟩, .app "e22" [.fresh 35, .fresh 43]), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice")]
def i17 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [45])⟩
def s17 : ExecTrace := runStep transition s16 i17
def i18 : transition.Input := ⟨.isend, (.app "xor" [.app "e22" [.fresh 35, .fresh 43], .fresh 48] : GTerm).eval sig⟩
def s18 : ExecTrace := runStep transition s17 i18
def bs19 : TamarinDyLean.Replay.Bindings := [(⟨"rand_i", .fresh⟩, .fresh 48), (⟨"Kinit", .msg⟩, .app "e22" [.fresh 35, .fresh 43]), (⟨"recv_rand_r", .msg⟩, .app "xor" [.app "e22" [.fresh 35, .fresh 43], .fresh 48]), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice")]
def i19 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs19, [50, 53])⟩
def s19 : ExecTrace := runStep transition s18 i19
def bs20 : TamarinDyLean.Replay.Bindings := [(⟨"au_rand_1", .fresh⟩, .fresh 56), (⟨"LK", .msg⟩, .app "zero" []), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice")]
def i20 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [55])⟩
def s20 : ExecTrace := runStep transition s19 i20
def i21 : transition.Input := ⟨.isend, (.app "e1_sres" [.app "zero" [], .pub "alice", .fresh 56] : GTerm).eval sig⟩
def s21 : ExecTrace := runStep transition s20 i21
def bs22 : TamarinDyLean.Replay.Bindings := [(⟨"au_rand_1", .fresh⟩, .fresh 56), (⟨"LK", .msg⟩, .app "zero" []), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice")]
def i22 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs22, [58, 61])⟩
def s22 : ExecTrace := runStep transition s21 i22
def i23 : transition.Input := ⟨.isend, (.pub "au2" : GTerm).eval sig⟩
def s23 : ExecTrace := runStep transition s22 i23
def bs24 : TamarinDyLean.Replay.Bindings := [(⟨"LK", .msg⟩, .app "zero" []), (⟨"au_rand_2", .msg⟩, .pub "au2"), (⟨"old_aco", .msg⟩, .app "e1_aco" [.app "zero" [], .pub "alice", .fresh 56]), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice")]
def i24 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs24, [63, 65])⟩
def s24 : ExecTrace := runStep transition s23 i24
def bs25 : TamarinDyLean.Replay.Bindings := [(⟨"LK", .msg⟩, .app "zero" []), (⟨"aco", .msg⟩, .app "e1_aco" [.app "zero" [], .pub "alice", .pub "au2"]), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice")]
def i25 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs25, [67])⟩
def s25 : ExecTrace := runStep transition s24 i25
def i26 : transition.Input := ⟨.isend, (.fresh 43 : GTerm).eval sig⟩
def s26 : ExecTrace := runStep transition s25 i26
def i27 : transition.Input := ⟨.isend, (.app "xor" [.app "e22" [.fresh 35, .fresh 43], .fresh 48] : GTerm).eval sig⟩
def s27 : ExecTrace := runStep transition s26 i27
def i28 : transition.Input := ⟨.isend, (.app "xor" [.app "e22" [.fresh 35, .fresh 43], .fresh 48] : GTerm).eval sig⟩
def s28 : ExecTrace := runStep transition s27 i28
def i29 : transition.Input := ⟨.isend, (.pub "au2" : GTerm).eval sig⟩
def s29 : ExecTrace := runStep transition s28 i29
def i30 : transition.Input := ⟨.isend, (.pub "alice" : GTerm).eval sig⟩
def s30 : ExecTrace := runStep transition s29 i30
def i31 : transition.Input := ⟨.isend, (.pub "alice" : GTerm).eval sig⟩
def s31 : ExecTrace := runStep transition s30 i31
def i32 : transition.Input := ⟨.isend, (.pub "alice" : GTerm).eval sig⟩
def s32 : ExecTrace := runStep transition s31 i32
def i33 : transition.Input := ⟨.isend, (.app "e1_sres" [.app "zero" [], .pub "alice", .pub "au2"] : GTerm).eval sig⟩
def s33 : ExecTrace := runStep transition s32 i33
def bs34 : TamarinDyLean.Replay.Bindings := [(⟨"au_rand", .msg⟩, .pub "au2"), (⟨"idI", .msg⟩, .pub "alice"), (⟨"idR", .msg⟩, .pub "alice"), (⟨"id_sres", .msg⟩, .pub "alice"), (⟨"in_rand", .msg⟩, .fresh 43), (⟨"masked_rand_i", .msg⟩, .app "xor" [.app "e22" [.fresh 35, .fresh 43], .fresh 48]), (⟨"masked_rand_r", .msg⟩, .app "xor" [.app "e22" [.fresh 35, .fresh 43], .fresh 48]), (⟨"pin", .msg⟩, .fresh 35)]
def i34 : transition.Input := ⟨.rule ⟨27, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs34, [46, 68, 73, 75, 77, 79, 81, 83, 85, 87])⟩
def s34 : ExecTrace := runStep transition s33 i34
def i35 : transition.Input := ⟨.isend, (.app "hmac_sha256" [.pub "ni1", .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .pub "g"], .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 17]], .app "split1" [.fresh 35]]]] : GTerm).eval sig⟩
def s35 : ExecTrace := runStep transition s34 i35
def bs36 : TamarinDyLean.Replay.Bindings := [(⟨"nr", .fresh⟩, .fresh 92), (⟨"Ci", .msg⟩, .app "hmac_sha256" [.pub "ni1", .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .pub "g"], .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 17]], .app "split1" [.fresh 35]]]]), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 17]]), (⟨"passkey", .msg⟩, .fresh 35), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .pub "g"]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 17]]), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice")]
def i36 : transition.Input := ⟨.rule ⟨22, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs36, [27, 42, 91])⟩
def s36 : ExecTrace := runStep transition s35 i36
def i37 : transition.Input := ⟨.isend, (.pub "ni1" : GTerm).eval sig⟩
def s37 : ExecTrace := runStep transition s36 i37
def bs38 : TamarinDyLean.Replay.Bindings := [(⟨"nr", .fresh⟩, .fresh 92), (⟨"Cr", .msg⟩, .app "hmac_sha256" [.fresh 92, .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 17]], .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .pub "g"], .app "split1" [.fresh 35]]]]), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 17]]), (⟨"ni", .msg⟩, .pub "ni1"), (⟨"passkey", .msg⟩, .fresh 35), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .pub "g"]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 17]]), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice")]
def i38 : transition.Input := ⟨.rule ⟨23, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs38, [94, 98])⟩
def s38 : ExecTrace := runStep transition s37 i38
def i39 : transition.Input := ⟨.isend, (.app "hmac_sha256" [.pub "ni2", .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .pub "g"], .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 17]], .app "split2" [.fresh 35]]]] : GTerm).eval sig⟩
def s39 : ExecTrace := runStep transition s38 i39
def bs40 : TamarinDyLean.Replay.Bindings := [(⟨"nr", .fresh⟩, .fresh 104), (⟨"Ci", .msg⟩, .app "hmac_sha256" [.pub "ni2", .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .pub "g"], .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 17]], .app "split2" [.fresh 35]]]]), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 17]]), (⟨"passkey", .msg⟩, .fresh 35), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .pub "g"]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 17]]), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice")]
def i40 : transition.Input := ⟨.rule ⟨24, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs40, [100, 103])⟩
def s40 : ExecTrace := runStep transition s39 i40
def i41 : transition.Input := ⟨.isend, (.pub "ni2" : GTerm).eval sig⟩
def s41 : ExecTrace := runStep transition s40 i41
def bs42 : TamarinDyLean.Replay.Bindings := [(⟨"nr", .fresh⟩, .fresh 104), (⟨"Cr", .msg⟩, .app "hmac_sha256" [.fresh 104, .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 17]], .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .pub "g"], .app "split2" [.fresh 35]]]]), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 17]]), (⟨"ni", .msg⟩, .pub "ni2"), (⟨"passkey", .msg⟩, .fresh 35), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .pub "g"]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 17]]), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice")]
def i42 : transition.Input := ⟨.rule ⟨25, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs42, [106, 110])⟩
def s42 : ExecTrace := runStep transition s41 i42
def i43 : transition.Input := ⟨.isend, (.app "hmac_sha256" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 17]], .app "pair" [.pub "ni2", .app "pair" [.fresh 104, .app "pair" [.fresh 35, .app "pair" [.pub "cap", .app "pair" [.pub "alice", .pub "alice"]]]]]] : GTerm).eval sig⟩
def s43 : ExecTrace := runStep transition s42 i43
def bs44 : TamarinDyLean.Replay.Bindings := [(⟨"nr", .fresh⟩, .fresh 104), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 17]]), (⟨"ni", .msg⟩, .pub "ni2"), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .pub "g"]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 17]]), (⟨"ri", .msg⟩, .fresh 35), (⟨"rr", .msg⟩, .fresh 35), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice")]
def i44 : transition.Input := ⟨.rule ⟨28, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs44, [112, 115])⟩
def s44 : ExecTrace := runStep transition s43 i44
def i45 : transition.Input := ⟨.isend, (.app "senc" [.pub "init", .app "hmac_sha256" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 17]], .app "pair" [.pub "ni2", .app "pair" [.fresh 104, .app "pair" [.pub "bredr", .app "pair" [.pub "alice", .pub "alice"]]]]]] : GTerm).eval sig⟩
def s45 : ExecTrace := runStep transition s44 i45
def bs46 : TamarinDyLean.Replay.Bindings := [(⟨"nr", .fresh⟩, .fresh 104), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 17]]), (⟨"ni", .msg⟩, .pub "ni2"), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .pub "g"]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 17]]), (⟨"capI", .pub⟩, .pub "cap"), (⟨"capR", .pub⟩, .pub "cap"), (⟨"idI", .pub⟩, .pub "alice"), (⟨"idR", .pub⟩, .pub "alice")]
def i46 : transition.Input := ⟨.rule ⟨29, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs46, [117, 120])⟩
def s46 : ExecTrace := runStep transition s45 i46
theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioSecPEio.CreateDevice.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.app "pair" [.pub "alice", .pub "cap"]) _ (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioSecPEio.RespPreparePairing.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioSecPEio.RespPrepareSecPE.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioSecPEio.RespChooseSecPEio.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (Deriv.sound sig s5 (.app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .pub "g"], .app "e" [.pub "C", .app "DH_neutral" [], .pub "g"]]) _ (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioSecPEio.RespSendPublicKey.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (Deriv.sound sig s7 (.app "DH_neutral" []) _ (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioSecPEio.RespDeriveNormalDHKey.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioSecPEio.RespTriggerSecPE.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (Deriv.sound sig s10 (.app "pair" [.pub "alice", .pub "cap"]) _ (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioSecPEio.InitPreparePairing.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioSecPEio.InitPrepareLegPIN.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioSecPEio.InitDoLegPINio.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioSecPEio.UserInoutInitInoutResp.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioSecPEio.InitLegSendInRand.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioSecPEio.InitSendCompRand.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (Deriv.sound sig s17 (.sent 51) _ (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioSecPEio.InitDeriveLK.deep bs19 (by native_decide) (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioSecPEio.InitBeginAuthVerifier1.deep bs20 (by native_decide) (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (Deriv.sound sig s20 (.app "e1_sres" [.app "zero" [], .pub "alice", .sent 59]) _ (by native_decide))
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioSecPEio.InitVerifierRecvAuth1.deep bs22 (by native_decide) (by native_decide))
theorem r23 : s23.Reachable transition := reachable_step r22 i23 (Deriv.sound sig s22 (.pub "au2") _ (by native_decide))
theorem r24 : s24.Reachable transition := reachable_step r23 i24 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioSecPEio.InitClaimantAuth2.deep bs24 (by native_decide) (by native_decide))
theorem r25 : s25.Reachable transition := reachable_step r24 i25 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioSecPEio.InitLegFinishPairing.deep bs25 (by native_decide) (by native_decide))
theorem r26 : s26.Reachable transition := reachable_step r25 i26 (Deriv.sound sig s25 (.sent 47) _ (by native_decide))
theorem r27 : s27.Reachable transition := reachable_step r26 i27 (Deriv.sound sig s26 (.sent 51) _ (by native_decide))
theorem r28 : s28.Reachable transition := reachable_step r27 i28 (Deriv.sound sig s27 (.sent 51) _ (by native_decide))
theorem r29 : s29.Reachable transition := reachable_step r28 i29 (Deriv.sound sig s28 (.pub "au2") _ (by native_decide))
theorem r30 : s30.Reachable transition := reachable_step r29 i30 (Deriv.sound sig s29 (.pub "alice") _ (by native_decide))
theorem r31 : s31.Reachable transition := reachable_step r30 i31 (Deriv.sound sig s30 (.pub "alice") _ (by native_decide))
theorem r32 : s32.Reachable transition := reachable_step r31 i32 (Deriv.sound sig s31 (.pub "alice") _ (by native_decide))
theorem r33 : s33.Reachable transition := reachable_step r32 i33 (Deriv.sound sig s32 (.sent 69) _ (by native_decide))
theorem r34 : s34.Reachable transition := reachable_step r33 i34 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioSecPEio.Oracle_pin.deep bs34 (by native_decide) (by native_decide))
theorem r35 : s35.Reachable transition := reachable_step r34 i35 (Deriv.sound sig s34 (.app "f1" [.app "e" [.pub "C", .app "DH_neutral" [], .pub "g"], .app "fst" [.sent 20], .pub "ni1", .app "split1" [.sent 89]]) _ (by native_decide))
theorem r36 : s36.Reachable transition := reachable_step r35 i36 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioSecPEio.RespSecPESendConfirm1.deep bs36 (by native_decide) (by native_decide))
theorem r37 : s37.Reachable transition := reachable_step r36 i37 (Deriv.sound sig s36 (.pub "ni1") _ (by native_decide))
theorem r38 : s38.Reachable transition := reachable_step r37 i38 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioSecPEio.RespSecPESendRandom1.deep bs38 (by native_decide) (by native_decide))
theorem r39 : s39.Reachable transition := reachable_step r38 i39 (Deriv.sound sig s38 (.app "f1" [.app "e" [.pub "C", .app "DH_neutral" [], .pub "g"], .app "fst" [.sent 20], .pub "ni2", .app "split2" [.sent 89]]) _ (by native_decide))
theorem r40 : s40.Reachable transition := reachable_step r39 i40 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioSecPEio.RespSecPESendConfirm2.deep bs40 (by native_decide) (by native_decide))
theorem r41 : s41.Reachable transition := reachable_step r40 i41 (Deriv.sound sig s40 (.pub "ni2") _ (by native_decide))
theorem r42 : s42.Reachable transition := reachable_step r41 i42 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioSecPEio.RespSecPESendRandom2.deep bs42 (by native_decide) (by native_decide))
theorem r43 : s43.Reachable transition := reachable_step r42 i43 (Deriv.sound sig s42 (.app "f3" [.app "fst" [.sent 20], .pub "ni2", .sent 113, .sent 89, .pub "cap", .pub "alice", .pub "alice"]) _ (by native_decide))
theorem r44 : s44.Reachable transition := reachable_step r43 i44 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioSecPEio.RespDHKeyCheck.deep bs44 (by native_decide) (by native_decide))
theorem r45 : s45.Reachable transition := reachable_step r44 i45 (Deriv.sound sig s44 (.app "senc" [.pub "init", .app "f2" [.app "fst" [.sent 20], .pub "ni2", .sent 113, .pub "bredr", .pub "alice", .pub "alice"]]) _ (by native_decide))
theorem r46 : s46.Reachable transition := reachable_step r45 i46 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_LegPINioSecPEio.RespSecSendmsg.deep bs46 (by native_decide) (by native_decide))
#tamarin_model_correspondence
namespace At46
theorem reachable : s46.Reachable transition := r46
theorem linear : Linear TamarinDyLean.DFact s46 := linear_of_nodup s46 (by native_decide)
theorem restrictions_hold : theoryData.restrictionsHold s46 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
namespace Claim1
theorem proof : BluetoothClassicPairing_LegPINioSecPEio.legPINio_secPEio_functional := (semantics_iff BluetoothClassicPairing_LegPINioSecPEio.legPINio_secPEio_functional.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s46, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s46) (by native_decide)⟩
end Claim1
end At46
end BluetoothClassicPairing_LegPINioSecPEio.Replay

namespace BluetoothClassicPairing_LegPINioSecPEio

/-- Both roles complete pairing in the published LegPINioSecPEio configuration. -/
theorem legPINio_secPEio_functional_proof : legPINio_secPEio_functional := Replay.At46.Claim1.proof

end BluetoothClassicPairing_LegPINioSecPEio
