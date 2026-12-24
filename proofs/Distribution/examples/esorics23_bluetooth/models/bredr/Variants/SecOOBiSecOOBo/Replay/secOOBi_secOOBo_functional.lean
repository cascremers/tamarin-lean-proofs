-- The replay of Tamarin's trace for lemma `secOOBi_secOOBo_functional` of `examples/esorics23-bluetooth/models/bredr+SecOOBiSecOOBo.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecOOBiSecOOBo.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecOOBiSecOOBo.ReplayModel

set_option tamarin.corpusLemmas true
set_option tamarin.flags "InitSec,InitSecOOB,InitSecOOBi,RespSec,RespSecOOB,RespSecOOBo,SecOOBiSecOOBo"
set_option tamarin.namespaceSuffix "_SecOOBiSecOOBo"

namespace BluetoothClassicPairing_SecOOBiSecOOBo.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def i1 : transition.Input := ⟨.isend, (.app "pair" [.pub "$idI", .pub "$capI"] : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
def i2 : transition.Input := ⟨.isend, (.app "DH_neutral" [] : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
def i3 : transition.Input := ⟨.isend, (.app "DH_neutral" [] : GTerm).eval sig⟩
def s3 : ExecTrace := runStep transition s2 i3
def i4 : transition.Input := ⟨.isend, (.app "pair" [.pub "$idR", .pub "$capR"] : GTerm).eval sig⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"cap", .pub⟩, .pub "$capI"), (⟨"id", .pub⟩, .pub "$idI")]
def i5 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"capI", .pub⟩, .pub "$capI"), (⟨"capR", .pub⟩, .pub "$capR"), (⟨"idI", .pub⟩, .pub "$idI"), (⟨"idR", .pub⟩, .pub "$idR")]
def i6 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [9, 7])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"capI", .pub⟩, .pub "$capI"), (⟨"capR", .pub⟩, .pub "$capR"), (⟨"idI", .pub⟩, .pub "$idI"), (⟨"idR", .pub⟩, .pub "$idR")]
def i7 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [12])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"capI", .pub⟩, .pub "$capI"), (⟨"capR", .pub⟩, .pub "$capR"), (⟨"idI", .pub⟩, .pub "$idI"), (⟨"idR", .pub⟩, .pub "$idR")]
def i8 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [15])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"is", .fresh⟩, .fresh 19), (⟨"DH_neutral", .msg⟩, .app "DH_neutral" []), (⟨"capI", .pub⟩, .pub "$capI"), (⟨"capR", .pub⟩, .pub "$capR"), (⟨"idI", .pub⟩, .pub "$idI"), (⟨"idR", .pub⟩, .pub "$idR")]
def i9 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [18])⟩
def s9 : ExecTrace := runStep transition s8 i9
def i10 : transition.Input := ⟨.isend, (.app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 19]], .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 19]]] : GTerm).eval sig⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"cap", .pub⟩, .pub "$capR"), (⟨"id", .pub⟩, .pub "$idR")]
def i11 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"capI", .pub⟩, .pub "$capI"), (⟨"capR", .pub⟩, .pub "$capR"), (⟨"idI", .pub⟩, .pub "$idI"), (⟨"idR", .pub⟩, .pub "$idR")]
def i12 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [26, 1])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"capI", .pub⟩, .pub "$capI"), (⟨"capR", .pub⟩, .pub "$capR"), (⟨"idI", .pub⟩, .pub "$idI"), (⟨"idR", .pub⟩, .pub "$idR")]
def i13 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [29])⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"capI", .pub⟩, .pub "$capI"), (⟨"capR", .pub⟩, .pub "$capR"), (⟨"idI", .pub⟩, .pub "$idI"), (⟨"idR", .pub⟩, .pub "$idR")]
def i14 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [32])⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"rs", .fresh⟩, .fresh 36), (⟨"DH_neutral", .msg⟩, .app "DH_neutral" []), (⟨"pkI", .msg⟩, .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 19]], .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 19]]]), (⟨"capI", .pub⟩, .pub "$capI"), (⟨"capR", .pub⟩, .pub "$capR"), (⟨"idI", .pub⟩, .pub "$idI"), (⟨"idR", .pub⟩, .pub "$idR")]
def i15 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [35, 24])⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"rs", .fresh⟩, .fresh 36), (⟨"DH_neutral", .msg⟩, .app "DH_neutral" []), (⟨"n", .msg⟩, .app "exp" [.pub "g", .fresh 19]), (⟨"pkIy", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 19]]), (⟨"pkRx", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]]), (⟨"pkRy", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]]), (⟨"r", .msg⟩, .app "DH_neutral" []), (⟨"capI", .pub⟩, .pub "$capI"), (⟨"capR", .pub⟩, .pub "$capR"), (⟨"idI", .pub⟩, .pub "$idI"), (⟨"idR", .pub⟩, .pub "$idR")]
def i16 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [38, 5])⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .app "mult" [.fresh 19, .fresh 36]]]), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 19]]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]]), (⟨"capI", .pub⟩, .pub "$capI"), (⟨"capR", .pub⟩, .pub "$capR"), (⟨"idI", .pub⟩, .pub "$idI"), (⟨"idR", .pub⟩, .pub "$idR")]
def i17 : transition.Input := ⟨.rule ⟨15, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [41, 34])⟩
def s17 : ExecTrace := runStep transition s16 i17
def bs18 : TamarinDyLean.Replay.Bindings := [(⟨"rr", .fresh⟩, .fresh 45), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .app "mult" [.fresh 19, .fresh 36]]]), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 19]]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]]), (⟨"capI", .pub⟩, .pub "$capI"), (⟨"capR", .pub⟩, .pub "$capR"), (⟨"idI", .pub⟩, .pub "$idI"), (⟨"idR", .pub⟩, .pub "$idR")]
def i18 : transition.Input := ⟨.rule ⟨22, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [44, 43])⟩
def s18 : ExecTrace := runStep transition s17 i18
def i19 : transition.Input := ⟨.isend, (.app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]], .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]]] : GTerm).eval sig⟩
def s19 : ExecTrace := runStep transition s18 i19
def bs20 : TamarinDyLean.Replay.Bindings := [(⟨"is", .fresh⟩, .fresh 19), (⟨"pkI", .msg⟩, .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 19]], .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 19]]]), (⟨"pkR", .msg⟩, .app "pair" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]], .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]]]), (⟨"capI", .pub⟩, .pub "$capI"), (⟨"capR", .pub⟩, .pub "$capR"), (⟨"idI", .pub⟩, .pub "$idI"), (⟨"idR", .pub⟩, .pub "$idR")]
def i20 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [21, 50])⟩
def s20 : ExecTrace := runStep transition s19 i20
def bs21 : TamarinDyLean.Replay.Bindings := [(⟨"is", .fresh⟩, .fresh 19), (⟨"DH_neutral", .msg⟩, .app "DH_neutral" []), (⟨"n", .msg⟩, .app "exp" [.pub "g", .fresh 36]), (⟨"pkIx", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 19]]), (⟨"pkIy", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 19]]), (⟨"pkRy", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]]), (⟨"r", .msg⟩, .app "DH_neutral" []), (⟨"capI", .pub⟩, .pub "$capI"), (⟨"capR", .pub⟩, .pub "$capR"), (⟨"idI", .pub⟩, .pub "$idI"), (⟨"idR", .pub⟩, .pub "$idR")]
def i21 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs21, [52, 3])⟩
def s21 : ExecTrace := runStep transition s20 i21
def bs22 : TamarinDyLean.Replay.Bindings := [(⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .app "mult" [.fresh 19, .fresh 36]]]), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 19]]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]]), (⟨"capI", .pub⟩, .pub "$capI"), (⟨"capR", .pub⟩, .pub "$capR"), (⟨"idI", .pub⟩, .pub "$idI"), (⟨"idR", .pub⟩, .pub "$idR")]
def i22 : transition.Input := ⟨.rule ⟨14, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs22, [54, 17])⟩
def s22 : ExecTrace := runStep transition s21 i22
def bs23 : TamarinDyLean.Replay.Bindings := [(⟨"rr", .fresh⟩, .fresh 45), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .app "mult" [.fresh 19, .fresh 36]]]), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 19]]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]]), (⟨"capI", .pub⟩, .pub "$capI"), (⟨"capR", .pub⟩, .pub "$capR"), (⟨"idI", .pub⟩, .pub "$idI"), (⟨"idR", .pub⟩, .pub "$idR")]
def i23 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs23, [57, 56, 48])⟩
def s23 : ExecTrace := runStep transition s22 i23
def bs24 : TamarinDyLean.Replay.Bindings := [(⟨"ni", .fresh⟩, .fresh 60), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .app "mult" [.fresh 19, .fresh 36]]]), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 19]]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]]), (⟨"ri", .msg⟩, .pub "0"), (⟨"rr", .msg⟩, .fresh 45), (⟨"capI", .pub⟩, .pub "$capI"), (⟨"capR", .pub⟩, .pub "$capR"), (⟨"idI", .pub⟩, .pub "$idI"), (⟨"idR", .pub⟩, .pub "$idR")]
def i24 : transition.Input := ⟨.rule ⟨20, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs24, [59])⟩
def s24 : ExecTrace := runStep transition s23 i24
def i25 : transition.Input := ⟨.isend, (.fresh 60 : GTerm).eval sig⟩
def s25 : ExecTrace := runStep transition s24 i25
def bs26 : TamarinDyLean.Replay.Bindings := [(⟨"nr", .fresh⟩, .fresh 66), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .app "mult" [.fresh 19, .fresh 36]]]), (⟨"ni", .msg⟩, .fresh 60), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 19]]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]]), (⟨"ri", .msg⟩, .pub "0"), (⟨"rr", .msg⟩, .fresh 45), (⟨"capI", .pub⟩, .pub "$capI"), (⟨"capR", .pub⟩, .pub "$capR"), (⟨"idI", .pub⟩, .pub "$idI"), (⟨"idR", .pub⟩, .pub "$idR")]
def i26 : transition.Input := ⟨.rule ⟨26, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs26, [47, 65])⟩
def s26 : ExecTrace := runStep transition s25 i26
def i27 : transition.Input := ⟨.isend, (.fresh 66 : GTerm).eval sig⟩
def s27 : ExecTrace := runStep transition s26 i27
def bs28 : TamarinDyLean.Replay.Bindings := [(⟨"ni", .fresh⟩, .fresh 60), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .app "mult" [.fresh 19, .fresh 36]]]), (⟨"nr", .msg⟩, .fresh 66), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 19]]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]]), (⟨"ri", .msg⟩, .pub "0"), (⟨"rr", .msg⟩, .fresh 45), (⟨"capI", .pub⟩, .pub "$capI"), (⟨"capR", .pub⟩, .pub "$capR"), (⟨"idI", .pub⟩, .pub "$idI"), (⟨"idR", .pub⟩, .pub "$idR")]
def i28 : transition.Input := ⟨.rule ⟨21, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs28, [62, 72])⟩
def s28 : ExecTrace := runStep transition s27 i28
def bs29 : TamarinDyLean.Replay.Bindings := [(⟨"ni", .fresh⟩, .fresh 60), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .app "mult" [.fresh 19, .fresh 36]]]), (⟨"nr", .msg⟩, .fresh 66), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 19]]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]]), (⟨"ri", .msg⟩, .pub "0"), (⟨"rr", .msg⟩, .fresh 45), (⟨"capI", .pub⟩, .pub "$capI"), (⟨"capR", .pub⟩, .pub "$capR"), (⟨"idI", .pub⟩, .pub "$idI"), (⟨"idR", .pub⟩, .pub "$idR")]
def i29 : transition.Input := ⟨.rule ⟨27, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs29, [74])⟩
def s29 : ExecTrace := runStep transition s28 i29
def i30 : transition.Input := ⟨.isend, (.app "hmac_sha256" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .app "mult" [.fresh 19, .fresh 36]]], .app "pair" [.fresh 60, .app "pair" [.fresh 66, .app "pair" [.fresh 45, .app "pair" [.pub "$capI", .app "pair" [.pub "$idI", .pub "$idR"]]]]]] : GTerm).eval sig⟩
def s30 : ExecTrace := runStep transition s29 i30
def bs31 : TamarinDyLean.Replay.Bindings := [(⟨"nr", .fresh⟩, .fresh 66), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .app "mult" [.fresh 19, .fresh 36]]]), (⟨"ni", .msg⟩, .fresh 60), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 19]]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]]), (⟨"ri", .msg⟩, .pub "0"), (⟨"rr", .msg⟩, .fresh 45), (⟨"capI", .pub⟩, .pub "$capI"), (⟨"capR", .pub⟩, .pub "$capR"), (⟨"idI", .pub⟩, .pub "$idI"), (⟨"idR", .pub⟩, .pub "$idR")]
def i31 : transition.Input := ⟨.rule ⟨29, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs31, [69, 79])⟩
def s31 : ExecTrace := runStep transition s30 i31
def i32 : transition.Input := ⟨.isend, (.app "hmac_sha256" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .app "mult" [.fresh 19, .fresh 36]]], .app "pair" [.fresh 66, .app "pair" [.fresh 60, .app "pair" [.pub "0", .app "pair" [.pub "$capR", .app "pair" [.pub "$idR", .pub "$idI"]]]]]] : GTerm).eval sig⟩
def s32 : ExecTrace := runStep transition s31 i32
def bs33 : TamarinDyLean.Replay.Bindings := [(⟨"ni", .fresh⟩, .fresh 60), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .app "mult" [.fresh 19, .fresh 36]]]), (⟨"ei", .msg⟩, .app "hmac_sha256" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .app "mult" [.fresh 19, .fresh 36]]], .app "pair" [.fresh 60, .app "pair" [.fresh 66, .app "pair" [.fresh 45, .app "pair" [.pub "$capI", .app "pair" [.pub "$idI", .pub "$idR"]]]]]]), (⟨"nr", .msg⟩, .fresh 66), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 19]]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]]), (⟨"ri", .msg⟩, .pub "0"), (⟨"rr", .msg⟩, .fresh 45), (⟨"capI", .pub⟩, .pub "$capI"), (⟨"capR", .pub⟩, .pub "$capR"), (⟨"idI", .pub⟩, .pub "$idI"), (⟨"idR", .pub⟩, .pub "$idR")]
def i33 : transition.Input := ⟨.rule ⟨28, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs33, [76, 84])⟩
def s33 : ExecTrace := runStep transition s32 i33
def bs34 : TamarinDyLean.Replay.Bindings := [(⟨"ni", .fresh⟩, .fresh 60), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .app "mult" [.fresh 19, .fresh 36]]]), (⟨"nr", .msg⟩, .fresh 66), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 19]]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]]), (⟨"capI", .pub⟩, .pub "$capI"), (⟨"capR", .pub⟩, .pub "$capR"), (⟨"idI", .pub⟩, .pub "$idI"), (⟨"idR", .pub⟩, .pub "$idR")]
def i34 : transition.Input := ⟨.rule ⟨30, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs34, [86])⟩
def s34 : ExecTrace := runStep transition s33 i34
def i35 : transition.Input := ⟨.isend, (.app "senc" [.pub "init", .app "hmac_sha256" [.app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .app "mult" [.fresh 19, .fresh 36]]], .app "pair" [.fresh 60, .app "pair" [.fresh 66, .app "pair" [.pub "bredr", .app "pair" [.pub "$idI", .pub "$idR"]]]]]] : GTerm).eval sig⟩
def s35 : ExecTrace := runStep transition s34 i35
def bs36 : TamarinDyLean.Replay.Bindings := [(⟨"nr", .fresh⟩, .fresh 66), (⟨"dh", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .app "mult" [.fresh 19, .fresh 36]]]), (⟨"ni", .msg⟩, .fresh 60), (⟨"pkI", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 19]]), (⟨"pkR", .msg⟩, .app "e" [.pub "C", .app "DH_neutral" [], .app "exp" [.pub "g", .fresh 36]]), (⟨"capI", .pub⟩, .pub "$capI"), (⟨"capR", .pub⟩, .pub "$capR"), (⟨"idI", .pub⟩, .pub "$idI"), (⟨"idR", .pub⟩, .pub "$idR")]
def i36 : transition.Input := ⟨.rule ⟨31, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs36, [81, 91])⟩
def s36 : ExecTrace := runStep transition s35 i36

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.app "pair" [.pub "$idI", .pub "$capI"]) _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.app "DH_neutral" []) _ (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (Deriv.sound sig s2 (.app "DH_neutral" []) _ (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (Deriv.sound sig s3 (.app "pair" [.pub "$idR", .pub "$capR"]) _ (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_SecOOBiSecOOBo.CreateDevice.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_SecOOBiSecOOBo.InitPreparePairing.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_SecOOBiSecOOBo.InitPrepareSecOOB.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_SecOOBiSecOOBo.InitChooseSecOOBi.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_SecOOBiSecOOBo.InitSendPublicKey.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (Deriv.sound sig s9 (.app "pair" [.app "fst" [.sent 22], .app "fst" [.sent 22]]) _ (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_SecOOBiSecOOBo.CreateDevice.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_SecOOBiSecOOBo.RespPreparePairing.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_SecOOBiSecOOBo.RespPrepareSecOOB.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_SecOOBiSecOOBo.RespChooseSecOOBo.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_SecOOBiSecOOBo.RespSendPublicKey.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_SecOOBiSecOOBo.RespDeriveNormalDHKey.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_SecOOBiSecOOBo.RespDoSecOOBo.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_SecOOBiSecOOBo.RespSecOOBOut.deep bs18 (by native_decide) (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (Deriv.sound sig s18 (.app "pair" [.app "fst" [.sent 39], .app "fst" [.sent 39]]) _ (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_SecOOBiSecOOBo.InitRecvPublicKey.deep bs20 (by native_decide) (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_SecOOBiSecOOBo.InitDeriveNormalDHKey.deep bs21 (by native_decide) (by native_decide))
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_SecOOBiSecOOBo.InitDoSecOOBi.deep bs22 (by native_decide) (by native_decide))
theorem r23 : s23.Reachable transition := reachable_step r22 i23 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_SecOOBiSecOOBo.InitSecOOBin.deep bs23 (by native_decide) (by native_decide))
theorem r24 : s24.Reachable transition := reachable_step r23 i24 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_SecOOBiSecOOBo.InitSecOOBSendRandom.deep bs24 (by native_decide) (by native_decide))
theorem r25 : s25.Reachable transition := reachable_step r24 i25 (Deriv.sound sig s24 (.sent 63) _ (by native_decide))
theorem r26 : s26.Reachable transition := reachable_step r25 i26 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_SecOOBiSecOOBo.RespSecOOBSendRandom.deep bs26 (by native_decide) (by native_decide))
theorem r27 : s27.Reachable transition := reachable_step r26 i27 (Deriv.sound sig s26 (.sent 70) _ (by native_decide))
theorem r28 : s28.Reachable transition := reachable_step r27 i28 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_SecOOBiSecOOBo.InitSecOOBRecvRandom.deep bs28 (by native_decide) (by native_decide))
theorem r29 : s29.Reachable transition := reachable_step r28 i29 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_SecOOBiSecOOBo.InitDHKeyCheck.deep bs29 (by native_decide) (by native_decide))
theorem r30 : s30.Reachable transition := reachable_step r29 i30 (Deriv.sound sig s29 (.sent 77) _ (by native_decide))
theorem r31 : s31.Reachable transition := reachable_step r30 i31 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_SecOOBiSecOOBo.RespDHKeyCheck.deep bs31 (by native_decide) (by native_decide))
theorem r32 : s32.Reachable transition := reachable_step r31 i32 (Deriv.sound sig s31 (.sent 82) _ (by native_decide))
theorem r33 : s33.Reachable transition := reachable_step r32 i33 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_SecOOBiSecOOBo.InitDoneDHKeyCheck.deep bs33 (by native_decide) (by native_decide))
theorem r34 : s34.Reachable transition := reachable_step r33 i34 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_SecOOBiSecOOBo.InitSecSendmsg.deep bs34 (by native_decide) (by native_decide))
theorem r35 : s35.Reachable transition := reachable_step r34 i35 (Deriv.sound sig s34 (.sent 89) _ (by native_decide))
theorem r36 : s36.Reachable transition := reachable_step r35 i36 (TamarinDyLean.Replay.wf sig BluetoothClassicPairing_SecOOBiSecOOBo.RespSecSendmsg.deep bs36 (by native_decide) (by native_decide))

theorem reachable : s36.Reachable transition := r36

theorem linear : Linear TamarinDyLean.DFact s36 := linear_of_nodup s36 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s36).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s36 BluetoothClassicPairing_SecOOBiSecOOBo.secOOBi_secOOBo_functional.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s36))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s36 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : BluetoothClassicPairing_SecOOBiSecOOBo.secOOBi_secOOBo_functional := (semantics_iff BluetoothClassicPairing_SecOOBiSecOOBo.secOOBi_secOOBo_functional.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s36, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s36) (by native_decide)⟩
end BluetoothClassicPairing_SecOOBiSecOOBo.Replay
