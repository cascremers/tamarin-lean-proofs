-- The replay of Tamarin's trace for lemma `secOOBio_secOOBio_functional` of `examples/esorics23-bluetooth/models/ble+SecOOBioSecOOBio.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecOOBioSecOOBio.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecOOBioSecOOBio.ReplayModel

set_option tamarin.corpusLemmas true
set_option tamarin.flags "InitSec,InitSecOOB,InitSecOOBio,RespSec,RespSecOOB,RespSecOOBio,SecOOBioSecOOBio"
set_option tamarin.namespaceSuffix "_SecOOBioSecOOBio"

namespace BluetoothLowEnergyPairing_SecOOBioSecOOBio.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def i1 : transition.Input := ⟨.isend, (.app "pair" [.pub "$idI", .app "pair" [.pub "$capI", .pub "strong"]] : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
def i2 : transition.Input := ⟨.isend, (.app "DH_neutral" [] : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
def i3 : transition.Input := ⟨.isend, (.app "DH_neutral" [] : GTerm).eval sig⟩
def s3 : ExecTrace := runStep transition s2 i3
def i4 : transition.Input := ⟨.isend, (.app "pair" [.pub "$idR", .app "pair" [.pub "$capR", .pub "strong"]] : GTerm).eval sig⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"cap", .pub⟩, .pub "$capI"), (⟨"id", .pub⟩, .pub "$idI")]
def i5 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"capI", .pub⟩, .pub "$capI"), (⟨"capR", .pub⟩, .pub "$capR"), (⟨"idI", .pub⟩, .pub "$idI"), (⟨"idR", .pub⟩, .pub "$idR"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i6 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [9, 7])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"capI", .pub⟩, .pub "$capI"), (⟨"capR", .pub⟩, .pub "$capR"), (⟨"idI", .pub⟩, .pub "$idI"), (⟨"idR", .pub⟩, .pub "$idR"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i7 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [12])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"capI", .pub⟩, .pub "$capI"), (⟨"capR", .pub⟩, .pub "$capR"), (⟨"idI", .pub⟩, .pub "$idI"), (⟨"idR", .pub⟩, .pub "$idR"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i8 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [15])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"is", .fresh⟩, .fresh 19), (⟨"DH_neutral", .msg⟩, .app "DH_neutral" []), (⟨"capI", .pub⟩, .pub "$capI"), (⟨"capR", .pub⟩, .pub "$capR"), (⟨"idI", .pub⟩, .pub "$idI"), (⟨"idR", .pub⟩, .pub "$idR"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i9 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [18])⟩
def s9 : ExecTrace := runStep transition s8 i9
def i10 : transition.Input := ⟨.isend, (.app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 19]], .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 19]]] : GTerm).eval sig⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"cap", .pub⟩, .pub "$capR"), (⟨"id", .pub⟩, .pub "$idR")]
def i11 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"capI", .pub⟩, .pub "$capI"), (⟨"capR", .pub⟩, .pub "$capR"), (⟨"idI", .pub⟩, .pub "$idI"), (⟨"idR", .pub⟩, .pub "$idR"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i12 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [26, 1])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"capI", .pub⟩, .pub "$capI"), (⟨"capR", .pub⟩, .pub "$capR"), (⟨"idI", .pub⟩, .pub "$idI"), (⟨"idR", .pub⟩, .pub "$idR"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i13 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [29])⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"capI", .pub⟩, .pub "$capI"), (⟨"capR", .pub⟩, .pub "$capR"), (⟨"idI", .pub⟩, .pub "$idI"), (⟨"idR", .pub⟩, .pub "$idR"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i14 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [32])⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"rs", .fresh⟩, .fresh 36), (⟨"DH_neutral", .msg⟩, .app "DH_neutral" []), (⟨"pkI", .msg⟩, .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 19]], .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 19]]]), (⟨"capI", .pub⟩, .pub "$capI"), (⟨"capR", .pub⟩, .pub "$capR"), (⟨"idI", .pub⟩, .pub "$idI"), (⟨"idR", .pub⟩, .pub "$idR"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i15 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [35, 24])⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"rs", .fresh⟩, .fresh 36), (⟨"DH_neutral", .msg⟩, .app "DH_neutral" []), (⟨"n", .msg⟩, .app "exp" [.pub "g", .fresh 19]), (⟨"pkIy", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 19]]), (⟨"pkRx", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]]), (⟨"pkRy", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]]), (⟨"r", .msg⟩, .app "DH_neutral" []), (⟨"capI", .pub⟩, .pub "$capI"), (⟨"capR", .pub⟩, .pub "$capR"), (⟨"idI", .pub⟩, .pub "$idI"), (⟨"idR", .pub⟩, .pub "$idR"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i16 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [38, 5])⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .app "mult" [.fresh 19, .fresh 36]]]), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 19]]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]]), (⟨"capI", .pub⟩, .pub "$capI"), (⟨"capR", .pub⟩, .pub "$capR"), (⟨"idI", .pub⟩, .pub "$idI"), (⟨"idR", .pub⟩, .pub "$idR"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i17 : transition.Input := ⟨.rule ⟨15, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [41, 34])⟩
def s17 : ExecTrace := runStep transition s16 i17
def bs18 : TamarinDyLean.Replay.Bindings := [(⟨"rr", .fresh⟩, .fresh 45), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .app "mult" [.fresh 19, .fresh 36]]]), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 19]]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]]), (⟨"capI", .pub⟩, .pub "$capI"), (⟨"capR", .pub⟩, .pub "$capR"), (⟨"idI", .pub⟩, .pub "$idI"), (⟨"idR", .pub⟩, .pub "$idR"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i18 : transition.Input := ⟨.rule ⟨24, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [44, 43])⟩
def s18 : ExecTrace := runStep transition s17 i18
def i19 : transition.Input := ⟨.isend, (.app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]], .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]]] : GTerm).eval sig⟩
def s19 : ExecTrace := runStep transition s18 i19
def bs20 : TamarinDyLean.Replay.Bindings := [(⟨"is", .fresh⟩, .fresh 19), (⟨"pkI", .msg⟩, .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 19]], .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 19]]]), (⟨"pkR", .msg⟩, .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]], .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]]]), (⟨"capI", .pub⟩, .pub "$capI"), (⟨"capR", .pub⟩, .pub "$capR"), (⟨"idI", .pub⟩, .pub "$idI"), (⟨"idR", .pub⟩, .pub "$idR"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i20 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [21, 50])⟩
def s20 : ExecTrace := runStep transition s19 i20
def bs21 : TamarinDyLean.Replay.Bindings := [(⟨"is", .fresh⟩, .fresh 19), (⟨"DH_neutral", .msg⟩, .app "DH_neutral" []), (⟨"n", .msg⟩, .app "exp" [.pub "g", .fresh 36]), (⟨"pkIx", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 19]]), (⟨"pkIy", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 19]]), (⟨"pkRy", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]]), (⟨"r", .msg⟩, .app "DH_neutral" []), (⟨"capI", .pub⟩, .pub "$capI"), (⟨"capR", .pub⟩, .pub "$capR"), (⟨"idI", .pub⟩, .pub "$idI"), (⟨"idR", .pub⟩, .pub "$idR"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i21 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs21, [52, 3])⟩
def s21 : ExecTrace := runStep transition s20 i21
def bs22 : TamarinDyLean.Replay.Bindings := [(⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .app "mult" [.fresh 19, .fresh 36]]]), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 19]]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]]), (⟨"capI", .pub⟩, .pub "$capI"), (⟨"capR", .pub⟩, .pub "$capR"), (⟨"idI", .pub⟩, .pub "$idI"), (⟨"idR", .pub⟩, .pub "$idR"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i22 : transition.Input := ⟨.rule ⟨14, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs22, [54, 17])⟩
def s22 : ExecTrace := runStep transition s21 i22
def bs23 : TamarinDyLean.Replay.Bindings := [(⟨"ri", .fresh⟩, .fresh 58), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .app "mult" [.fresh 19, .fresh 36]]]), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 19]]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]]), (⟨"capI", .pub⟩, .pub "$capI"), (⟨"capR", .pub⟩, .pub "$capR"), (⟨"idI", .pub⟩, .pub "$idI"), (⟨"idR", .pub⟩, .pub "$idR"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i23 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs23, [57, 56])⟩
def s23 : ExecTrace := runStep transition s22 i23
def bs24 : TamarinDyLean.Replay.Bindings := [(⟨"ri", .fresh⟩, .fresh 58), (⟨"rr", .fresh⟩, .fresh 45), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .app "mult" [.fresh 19, .fresh 36]]]), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 19]]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]]), (⟨"capI", .pub⟩, .pub "$capI"), (⟨"capR", .pub⟩, .pub "$capR"), (⟨"idI", .pub⟩, .pub "$idI"), (⟨"idR", .pub⟩, .pub "$idR"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i24 : transition.Input := ⟨.rule ⟨19, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs24, [60, 48])⟩
def s24 : ExecTrace := runStep transition s23 i24
def bs25 : TamarinDyLean.Replay.Bindings := [(⟨"ni", .fresh⟩, .fresh 64), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .app "mult" [.fresh 19, .fresh 36]]]), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 19]]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]]), (⟨"ri", .msg⟩, .fresh 58), (⟨"rr", .msg⟩, .fresh 45), (⟨"capI", .pub⟩, .pub "$capI"), (⟨"capR", .pub⟩, .pub "$capR"), (⟨"idI", .pub⟩, .pub "$idI"), (⟨"idR", .pub⟩, .pub "$idR"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i25 : transition.Input := ⟨.rule ⟨20, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs25, [63])⟩
def s25 : ExecTrace := runStep transition s24 i25
def i26 : transition.Input := ⟨.isend, (.fresh 64 : GTerm).eval sig⟩
def s26 : ExecTrace := runStep transition s25 i26
def bs27 : TamarinDyLean.Replay.Bindings := [(⟨"ri", .fresh⟩, .fresh 58), (⟨"rr", .fresh⟩, .fresh 45), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .app "mult" [.fresh 19, .fresh 36]]]), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 19]]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]]), (⟨"capI", .pub⟩, .pub "$capI"), (⟨"capR", .pub⟩, .pub "$capR"), (⟨"idI", .pub⟩, .pub "$idI"), (⟨"idR", .pub⟩, .pub "$idR"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i27 : transition.Input := ⟨.rule ⟨25, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs27, [47, 61])⟩
def s27 : ExecTrace := runStep transition s26 i27
def bs28 : TamarinDyLean.Replay.Bindings := [(⟨"nr", .fresh⟩, .fresh 72), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .app "mult" [.fresh 19, .fresh 36]]]), (⟨"ni", .msg⟩, .fresh 64), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 19]]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]]), (⟨"ri", .msg⟩, .fresh 58), (⟨"rr", .msg⟩, .fresh 45), (⟨"capI", .pub⟩, .pub "$capI"), (⟨"capR", .pub⟩, .pub "$capR"), (⟨"idI", .pub⟩, .pub "$idI"), (⟨"idR", .pub⟩, .pub "$idR"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i28 : transition.Input := ⟨.rule ⟨26, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs28, [71, 69])⟩
def s28 : ExecTrace := runStep transition s27 i28
def i29 : transition.Input := ⟨.isend, (.fresh 72 : GTerm).eval sig⟩
def s29 : ExecTrace := runStep transition s28 i29
def bs30 : TamarinDyLean.Replay.Bindings := [(⟨"ni", .fresh⟩, .fresh 64), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .app "mult" [.fresh 19, .fresh 36]]]), (⟨"nr", .msg⟩, .fresh 72), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 19]]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]]), (⟨"ri", .msg⟩, .fresh 58), (⟨"rr", .msg⟩, .fresh 45), (⟨"capI", .pub⟩, .pub "$capI"), (⟨"capR", .pub⟩, .pub "$capR"), (⟨"idI", .pub⟩, .pub "$idI"), (⟨"idR", .pub⟩, .pub "$idR"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i30 : transition.Input := ⟨.rule ⟨21, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs30, [66, 78])⟩
def s30 : ExecTrace := runStep transition s29 i30
def bs31 : TamarinDyLean.Replay.Bindings := [(⟨"ni", .fresh⟩, .fresh 64), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .app "mult" [.fresh 19, .fresh 36]]]), (⟨"nr", .msg⟩, .fresh 72), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 19]]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]]), (⟨"ri", .msg⟩, .fresh 58), (⟨"rr", .msg⟩, .fresh 45), (⟨"capI", .pub⟩, .pub "$capI"), (⟨"capR", .pub⟩, .pub "$capR"), (⟨"idI", .pub⟩, .pub "$idI"), (⟨"idR", .pub⟩, .pub "$idR"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i31 : transition.Input := ⟨.rule ⟨27, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs31, [80])⟩
def s31 : ExecTrace := runStep transition s30 i31
def i32 : transition.Input := ⟨.isend, (.app "aes_cmac" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .app "mult" [.fresh 19, .fresh 36]]], .app "pair" [.fresh 64, .app "pair" [.fresh 72, .app "pair" [.fresh 45, .app "pair" [.pub "$capI", .app "pair" [.pub "$idI", .pub "$idR"]]]]]] : GTerm).eval sig⟩
def s32 : ExecTrace := runStep transition s31 i32
def bs33 : TamarinDyLean.Replay.Bindings := [(⟨"nr", .fresh⟩, .fresh 72), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .app "mult" [.fresh 19, .fresh 36]]]), (⟨"ni", .msg⟩, .fresh 64), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 19]]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]]), (⟨"ri", .msg⟩, .fresh 58), (⟨"rr", .msg⟩, .fresh 45), (⟨"capI", .pub⟩, .pub "$capI"), (⟨"capR", .pub⟩, .pub "$capR"), (⟨"idI", .pub⟩, .pub "$idI"), (⟨"idR", .pub⟩, .pub "$idR"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i33 : transition.Input := ⟨.rule ⟨29, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs33, [75, 85])⟩
def s33 : ExecTrace := runStep transition s32 i33
def i34 : transition.Input := ⟨.isend, (.app "aes_cmac" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .app "mult" [.fresh 19, .fresh 36]]], .app "pair" [.fresh 72, .app "pair" [.fresh 64, .app "pair" [.fresh 58, .app "pair" [.pub "$capR", .app "pair" [.pub "$idR", .pub "$idI"]]]]]] : GTerm).eval sig⟩
def s34 : ExecTrace := runStep transition s33 i34
def bs35 : TamarinDyLean.Replay.Bindings := [(⟨"nr", .fresh⟩, .fresh 72), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .app "mult" [.fresh 19, .fresh 36]]]), (⟨"ni", .msg⟩, .fresh 64), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 19]]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]]), (⟨"capI", .pub⟩, .pub "$capI"), (⟨"capR", .pub⟩, .pub "$capR"), (⟨"idI", .pub⟩, .pub "$idI"), (⟨"idR", .pub⟩, .pub "$idR"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i35 : transition.Input := ⟨.rule ⟨32, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs35, [87])⟩
def s35 : ExecTrace := runStep transition s34 i35
def bs36 : TamarinDyLean.Replay.Bindings := []
def i36 : transition.Input := ⟨.rule ⟨34, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs36, [92])⟩
def s36 : ExecTrace := runStep transition s35 i36
def bs37 : TamarinDyLean.Replay.Bindings := [(⟨"ni", .fresh⟩, .fresh 64), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .app "mult" [.fresh 19, .fresh 36]]]), (⟨"ei", .msg⟩, .app "aes_cmac" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .app "mult" [.fresh 19, .fresh 36]]], .app "pair" [.fresh 64, .app "pair" [.fresh 72, .app "pair" [.fresh 45, .app "pair" [.pub "$capI", .app "pair" [.pub "$idI", .pub "$idR"]]]]]]), (⟨"nr", .msg⟩, .fresh 72), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 19]]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]]), (⟨"ri", .msg⟩, .fresh 58), (⟨"rr", .msg⟩, .fresh 45), (⟨"capI", .pub⟩, .pub "$capI"), (⟨"capR", .pub⟩, .pub "$capR"), (⟨"idI", .pub⟩, .pub "$idI"), (⟨"idR", .pub⟩, .pub "$idR"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i37 : transition.Input := ⟨.rule ⟨28, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs37, [82, 90])⟩
def s37 : ExecTrace := runStep transition s36 i37
def bs38 : TamarinDyLean.Replay.Bindings := [(⟨"ni", .fresh⟩, .fresh 64), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .app "mult" [.fresh 19, .fresh 36]]]), (⟨"nr", .msg⟩, .fresh 72), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 19]]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]]), (⟨"capI", .pub⟩, .pub "$capI"), (⟨"capR", .pub⟩, .pub "$capR"), (⟨"idI", .pub⟩, .pub "$idI"), (⟨"idR", .pub⟩, .pub "$idR"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i38 : transition.Input := ⟨.rule ⟨30, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs38, [97])⟩
def s38 : ExecTrace := runStep transition s37 i38
def bs39 : TamarinDyLean.Replay.Bindings := []
def i39 : transition.Input := ⟨.rule ⟨38, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs39, [99])⟩
def s39 : ExecTrace := runStep transition s38 i39
def bs40 : TamarinDyLean.Replay.Bindings := [(⟨"ni", .fresh⟩, .fresh 64), (⟨"chosenKeysize", .msg⟩, .pub "strong"), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .app "mult" [.fresh 19, .fresh 36]]]), (⟨"nr", .msg⟩, .fresh 72), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 19]]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]]), (⟨"capI", .pub⟩, .pub "$capI"), (⟨"capR", .pub⟩, .pub "$capR"), (⟨"idI", .pub⟩, .pub "$idI"), (⟨"idR", .pub⟩, .pub "$idR"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i40 : transition.Input := ⟨.rule ⟨31, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs40, [100, 102])⟩
def s40 : ExecTrace := runStep transition s39 i40
def i41 : transition.Input := ⟨.isend, (.app "senc" [.pub "init", .app "reduce_key" [.app "f5_ltk" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .app "mult" [.fresh 19, .fresh 36]]], .fresh 64, .fresh 72, .pub "btle", .pub "$idI", .pub "$idR"], .pub "strong"]] : GTerm).eval sig⟩
def s41 : ExecTrace := runStep transition s40 i41
def bs42 : TamarinDyLean.Replay.Bindings := [(⟨"nr", .fresh⟩, .fresh 72), (⟨"chosenKeysize", .msg⟩, .pub "strong"), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .app "mult" [.fresh 19, .fresh 36]]]), (⟨"ni", .msg⟩, .fresh 64), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 19]]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]]), (⟨"capI", .pub⟩, .pub "$capI"), (⟨"capR", .pub⟩, .pub "$capR"), (⟨"idI", .pub⟩, .pub "$idI"), (⟨"idR", .pub⟩, .pub "$idR"), (⟨"keysizeI", .pub⟩, .pub "strong"), (⟨"keysizeR", .pub⟩, .pub "strong")]
def i42 : transition.Input := ⟨.rule ⟨33, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs42, [93, 95, 108])⟩
def s42 : ExecTrace := runStep transition s41 i42

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.app "pair" [.pub "$idI", .app "pair" [.pub "$capI", .pub "strong"]]) _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.app "DH_neutral" []) _ (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (Deriv.sound sig s2 (.app "DH_neutral" []) _ (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (Deriv.sound sig s3 (.app "pair" [.pub "$idR", .app "pair" [.pub "$capR", .pub "strong"]]) _ (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecOOBioSecOOBio.CreateDevice.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecOOBioSecOOBio.InitPreparePairing.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecOOBioSecOOBio.InitPrepareSecOOB.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecOOBioSecOOBio.InitChooseSecOOBio.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecOOBioSecOOBio.InitSendPublicKey.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (Deriv.sound sig s9 (.app "pair" [.app "fst" [.sent 22], .app "fst" [.sent 22]]) _ (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecOOBioSecOOBio.CreateDevice.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecOOBioSecOOBio.RespPreparePairing.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecOOBioSecOOBio.RespPrepareSecOOB.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecOOBioSecOOBio.RespChooseSecOOBio.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecOOBioSecOOBio.RespSendPublicKey.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecOOBioSecOOBio.RespDeriveNormalDHKey.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecOOBioSecOOBio.RespDoSecOOBio.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecOOBioSecOOBio.RespSecOOBinout_out.deep bs18 (by native_decide) (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (Deriv.sound sig s18 (.app "pair" [.app "fst" [.sent 39], .app "fst" [.sent 39]]) _ (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecOOBioSecOOBio.InitRecvPublicKey.deep bs20 (by native_decide) (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecOOBioSecOOBio.InitDeriveNormalDHKey.deep bs21 (by native_decide) (by native_decide))
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecOOBioSecOOBio.InitDoSecOOBio.deep bs22 (by native_decide) (by native_decide))
theorem r23 : s23.Reachable transition := reachable_step r22 i23 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecOOBioSecOOBio.InitSecOOBinout_out.deep bs23 (by native_decide) (by native_decide))
theorem r24 : s24.Reachable transition := reachable_step r23 i24 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecOOBioSecOOBio.InitSecOOBinout_in.deep bs24 (by native_decide) (by native_decide))
theorem r25 : s25.Reachable transition := reachable_step r24 i25 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecOOBioSecOOBio.InitSecOOBSendRandom.deep bs25 (by native_decide) (by native_decide))
theorem r26 : s26.Reachable transition := reachable_step r25 i26 (Deriv.sound sig s25 (.sent 67) _ (by native_decide))
theorem r27 : s27.Reachable transition := reachable_step r26 i27 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecOOBioSecOOBio.RespSecOOBinout_in.deep bs27 (by native_decide) (by native_decide))
theorem r28 : s28.Reachable transition := reachable_step r27 i28 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecOOBioSecOOBio.RespSecOOBSendRandom.deep bs28 (by native_decide) (by native_decide))
theorem r29 : s29.Reachable transition := reachable_step r28 i29 (Deriv.sound sig s28 (.sent 76) _ (by native_decide))
theorem r30 : s30.Reachable transition := reachable_step r29 i30 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecOOBioSecOOBio.InitSecOOBRecvRandom.deep bs30 (by native_decide) (by native_decide))
theorem r31 : s31.Reachable transition := reachable_step r30 i31 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecOOBioSecOOBio.InitDHKeyCheck.deep bs31 (by native_decide) (by native_decide))
theorem r32 : s32.Reachable transition := reachable_step r31 i32 (Deriv.sound sig s31 (.sent 83) _ (by native_decide))
theorem r33 : s33.Reachable transition := reachable_step r32 i33 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecOOBioSecOOBio.RespDHKeyCheck.deep bs33 (by native_decide) (by native_decide))
theorem r34 : s34.Reachable transition := reachable_step r33 i34 (Deriv.sound sig s33 (.sent 88) _ (by native_decide))
theorem r35 : s35.Reachable transition := reachable_step r34 i35 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecOOBioSecOOBio.RespSecChooseKeysize.deep bs35 (by native_decide) (by native_decide))
theorem r36 : s36.Reachable transition := reachable_step r35 i36 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecOOBioSecOOBio.RespSelectKeysizeSS.deep bs36 (by native_decide) (by native_decide))
theorem r37 : s37.Reachable transition := reachable_step r36 i37 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecOOBioSecOOBio.InitDoneDHKeyCheck.deep bs37 (by native_decide) (by native_decide))
theorem r38 : s38.Reachable transition := reachable_step r37 i38 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecOOBioSecOOBio.InitSecChooseKeysize.deep bs38 (by native_decide) (by native_decide))
theorem r39 : s39.Reachable transition := reachable_step r38 i39 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecOOBioSecOOBio.InitSelectKeysizeSS.deep bs39 (by native_decide) (by native_decide))
theorem r40 : s40.Reachable transition := reachable_step r39 i40 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecOOBioSecOOBio.InitSecSendmsg.deep bs40 (by native_decide) (by native_decide))
theorem r41 : s41.Reachable transition := reachable_step r40 i41 (Deriv.sound sig s40 (.sent 106) _ (by native_decide))
theorem r42 : s42.Reachable transition := reachable_step r41 i42 (TamarinDyLean.Replay.wf sig BluetoothLowEnergyPairing_SecOOBioSecOOBio.RespSecSendmsg.deep bs42 (by native_decide) (by native_decide))

theorem reachable : s42.Reachable transition := r42

theorem linear : Linear TamarinDyLean.DFact s42 := linear_of_nodup s42 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s42).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s42 BluetoothLowEnergyPairing_SecOOBioSecOOBio.secOOBio_secOOBio_functional.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s42))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s42 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : BluetoothLowEnergyPairing_SecOOBioSecOOBio.secOOBio_secOOBio_functional := (semantics_iff BluetoothLowEnergyPairing_SecOOBioSecOOBio.secOOBio_secOOBio_functional.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s42, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s42) (by native_decide)⟩
end BluetoothLowEnergyPairing_SecOOBioSecOOBio.Replay
