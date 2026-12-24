-- The replay of Tamarin's trace for lemma `exists_vote` of `examples/sapic/export/States/scytl-voting-system.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.sapic.export.States.scytl_voting_system.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.sapic.export.States.scytl_voting_system.ReplayModel

set_option tamarin.corpusLemmas true

namespace Scytl_Voting_System.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def i1 : transition.Input := ⟨.isend, (.pub "?Y_J" : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := []
def i2 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"election.1", .msg⟩, .fresh 4)]
def i3 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [3])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"election.1", .msg⟩, .fresh 4)]
def i4 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [6])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"election.1", .msg⟩, .fresh 4), (⟨"signature.1", .msg⟩, .fresh 10)]
def i5 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [8])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"election.1", .msg⟩, .fresh 4), (⟨"signature.1", .msg⟩, .fresh 10)]
def i6 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [12])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"election.1", .msg⟩, .fresh 4), (⟨"globalCGKP.1", .msg⟩, .fresh 16), (⟨"signature.1", .msg⟩, .fresh 10)]
def i7 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [14])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"election.1", .msg⟩, .fresh 4), (⟨"globalCGKP.1", .msg⟩, .fresh 16), (⟨"signature.1", .msg⟩, .fresh 10)]
def i8 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [18])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"election.1", .msg⟩, .fresh 4), (⟨"globalCGKP.1", .msg⟩, .fresh 16), (⟨"j.1", .msg⟩, .fresh 22), (⟨"signature.1", .msg⟩, .fresh 10)]
def i9 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [20])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"a1.1", .msg⟩, .fresh 25), (⟨"election.1", .msg⟩, .fresh 4), (⟨"globalCGKP.1", .msg⟩, .fresh 16), (⟨"j.1", .msg⟩, .fresh 22), (⟨"signature.1", .msg⟩, .fresh 10)]
def i10 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [24])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"a1.1", .msg⟩, .fresh 25), (⟨"election.1", .msg⟩, .fresh 4), (⟨"globalCGKP.1", .msg⟩, .fresh 16), (⟨"j.1", .msg⟩, .fresh 22), (⟨"signature.1", .msg⟩, .fresh 10)]
def i11 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [27])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"a1.1", .msg⟩, .fresh 25), (⟨"election.1", .msg⟩, .fresh 4), (⟨"globalCGKP.1", .msg⟩, .fresh 16), (⟨"j.1", .msg⟩, .fresh 22), (⟨"mAC1.1", .msg⟩, .fresh 31), (⟨"signature.1", .msg⟩, .fresh 10)]
def i12 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [29])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"a1.1", .msg⟩, .fresh 25), (⟨"election.1", .msg⟩, .fresh 4), (⟨"globalCGKP.1", .msg⟩, .fresh 16), (⟨"j.1", .msg⟩, .fresh 22), (⟨"mAC1.1", .msg⟩, .fresh 31), (⟨"mAC2.1", .msg⟩, .fresh 34), (⟨"signature.1", .msg⟩, .fresh 10)]
def i13 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [33])⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"a1.1", .msg⟩, .fresh 25), (⟨"election.1", .msg⟩, .fresh 4), (⟨"globalCGKP.1", .msg⟩, .fresh 16), (⟨"j.1", .msg⟩, .fresh 22), (⟨"mAC1.1", .msg⟩, .fresh 31), (⟨"mAC2.1", .msg⟩, .fresh 34), (⟨"mCA1.1", .msg⟩, .fresh 37), (⟨"signature.1", .msg⟩, .fresh 10)]
def i14 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [36])⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"a1.1", .msg⟩, .fresh 25), (⟨"election.1", .msg⟩, .fresh 4), (⟨"globalCGKP.1", .msg⟩, .fresh 16), (⟨"j.1", .msg⟩, .fresh 22), (⟨"mAC1.1", .msg⟩, .fresh 31), (⟨"mAC2.1", .msg⟩, .fresh 34), (⟨"mCA1.1", .msg⟩, .fresh 37), (⟨"mCA2.1", .msg⟩, .fresh 40), (⟨"signature.1", .msg⟩, .fresh 10)]
def i15 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [39])⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"a1.1", .msg⟩, .fresh 25), (⟨"election.1", .msg⟩, .fresh 4), (⟨"globalCGKP.1", .msg⟩, .fresh 16), (⟨"j.1", .msg⟩, .fresh 22), (⟨"mAC1.1", .msg⟩, .fresh 31), (⟨"mAC2.1", .msg⟩, .fresh 34), (⟨"mCA1.1", .msg⟩, .fresh 37), (⟨"mCA2.1", .msg⟩, .fresh 40), (⟨"signature.1", .msg⟩, .fresh 10)]
def i16 : transition.Input := ⟨.rule ⟨14, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [42])⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"a1.1", .msg⟩, .fresh 25), (⟨"election.1", .msg⟩, .fresh 4), (⟨"globalCGKP.1", .msg⟩, .fresh 16), (⟨"j.1", .msg⟩, .fresh 22), (⟨"mAC1.1", .msg⟩, .fresh 31), (⟨"mAC2.1", .msg⟩, .fresh 34), (⟨"mCA1.1", .msg⟩, .fresh 37), (⟨"mCA2.1", .msg⟩, .fresh 40), (⟨"signature.1", .msg⟩, .fresh 10)]
def i17 : transition.Input := ⟨.rule ⟨15, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [44])⟩
def s17 : ExecTrace := runStep transition s16 i17
def bs18 : TamarinDyLean.Replay.Bindings := [(⟨"a1.1", .msg⟩, .fresh 25), (⟨"election.1", .msg⟩, .fresh 4), (⟨"globalCGKP.1", .msg⟩, .fresh 16), (⟨"j.1", .msg⟩, .fresh 22), (⟨"locktb.1", .msg⟩, .fresh 49), (⟨"mAC1.1", .msg⟩, .fresh 31), (⟨"mAC2.1", .msg⟩, .fresh 34), (⟨"mCA1.1", .msg⟩, .fresh 37), (⟨"mCA2.1", .msg⟩, .fresh 40), (⟨"signature.1", .msg⟩, .fresh 10)]
def i18 : transition.Input := ⟨.rule ⟨16, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [47])⟩
def s18 : ExecTrace := runStep transition s17 i18
def bs19 : TamarinDyLean.Replay.Bindings := [(⟨"a1.1", .msg⟩, .fresh 25), (⟨"election.1", .msg⟩, .fresh 4), (⟨"globalCGKP.1", .msg⟩, .fresh 16), (⟨"j.1", .msg⟩, .fresh 22), (⟨"locktb.1", .msg⟩, .fresh 49), (⟨"mAC1.1", .msg⟩, .fresh 31), (⟨"mAC2.1", .msg⟩, .fresh 34), (⟨"mCA1.1", .msg⟩, .fresh 37), (⟨"mCA2.1", .msg⟩, .fresh 40), (⟨"signature.1", .msg⟩, .fresh 10)]
def i19 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs19, [51])⟩
def s19 : ExecTrace := runStep transition s18 i19
def bs20 : TamarinDyLean.Replay.Bindings := [(⟨"a1.1", .msg⟩, .fresh 25), (⟨"election.1", .msg⟩, .fresh 4), (⟨"globalCGKP.1", .msg⟩, .fresh 16), (⟨"j.1", .msg⟩, .fresh 22), (⟨"locktb.1", .msg⟩, .fresh 49), (⟨"mAC1.1", .msg⟩, .fresh 31), (⟨"mAC2.1", .msg⟩, .fresh 34), (⟨"mCA1.1", .msg⟩, .fresh 37), (⟨"mCA2.1", .msg⟩, .fresh 40), (⟨"signature.1", .msg⟩, .fresh 10)]
def i20 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [53])⟩
def s20 : ExecTrace := runStep transition s19 i20
def bs21 : TamarinDyLean.Replay.Bindings := [(⟨"a1.1", .msg⟩, .fresh 25), (⟨"election.1", .msg⟩, .fresh 4), (⟨"globalCGKP.1", .msg⟩, .fresh 16), (⟨"j.1", .msg⟩, .fresh 22), (⟨"locktb.1", .msg⟩, .fresh 49), (⟨"mAC1.1", .msg⟩, .fresh 31), (⟨"mAC2.1", .msg⟩, .fresh 34), (⟨"mCA1.1", .msg⟩, .fresh 37), (⟨"mCA2.1", .msg⟩, .fresh 40), (⟨"signature.1", .msg⟩, .fresh 10)]
def i21 : transition.Input := ⟨.rule ⟨44, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs21, [57])⟩
def s21 : ExecTrace := runStep transition s20 i21
def bs22 : TamarinDyLean.Replay.Bindings := [(⟨"a1.1", .msg⟩, .fresh 25), (⟨"election.1", .msg⟩, .fresh 4), (⟨"globalCGKP.1", .msg⟩, .fresh 16), (⟨"j.1", .msg⟩, .fresh 22), (⟨"locktb.1", .msg⟩, .fresh 49), (⟨"mAC1.1", .msg⟩, .fresh 31), (⟨"mAC2.1", .msg⟩, .fresh 34), (⟨"mCA1.1", .msg⟩, .fresh 37), (⟨"mCA2.1", .msg⟩, .fresh 40), (⟨"signature.1", .msg⟩, .fresh 10)]
def i22 : transition.Input := ⟨.rule ⟨45, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs22, [59])⟩
def s22 : ExecTrace := runStep transition s21 i22
def bs23 : TamarinDyLean.Replay.Bindings := [(⟨"Y_J.1", .msg⟩, .pub "?Y_J"), (⟨"a1.1", .msg⟩, .fresh 25), (⟨"election.1", .msg⟩, .fresh 4), (⟨"globalCGKP.1", .msg⟩, .fresh 16), (⟨"j.1", .msg⟩, .fresh 22), (⟨"locktb.1", .msg⟩, .fresh 49), (⟨"mAC1.1", .msg⟩, .fresh 31), (⟨"mAC2.1", .msg⟩, .fresh 34), (⟨"mCA1.1", .msg⟩, .fresh 37), (⟨"mCA2.1", .msg⟩, .fresh 40), (⟨"signature.1", .msg⟩, .fresh 10)]
def i23 : transition.Input := ⟨.rule ⟨46, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs23, [61, 1])⟩
def s23 : ExecTrace := runStep transition s22 i23
def bs24 : TamarinDyLean.Replay.Bindings := [(⟨"Y_J.1", .msg⟩, .pub "?Y_J"), (⟨"a1.1", .msg⟩, .fresh 25), (⟨"eid.1", .msg⟩, .fresh 64), (⟨"election.1", .msg⟩, .fresh 4), (⟨"globalCGKP.1", .msg⟩, .fresh 16), (⟨"j.1", .msg⟩, .fresh 22), (⟨"locktb.1", .msg⟩, .fresh 49), (⟨"mAC1.1", .msg⟩, .fresh 31), (⟨"mAC2.1", .msg⟩, .fresh 34), (⟨"mCA1.1", .msg⟩, .fresh 37), (⟨"mCA2.1", .msg⟩, .fresh 40), (⟨"signature.1", .msg⟩, .fresh 10)]
def i24 : transition.Input := ⟨.rule ⟨47, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs24, [63])⟩
def s24 : ExecTrace := runStep transition s23 i24
def bs25 : TamarinDyLean.Replay.Bindings := [(⟨"Y_J.1", .msg⟩, .pub "?Y_J"), (⟨"a1.1", .msg⟩, .fresh 25), (⟨"eid.1", .msg⟩, .fresh 64), (⟨"election.1", .msg⟩, .fresh 4), (⟨"globalCGKP.1", .msg⟩, .fresh 16), (⟨"j.1", .msg⟩, .fresh 22), (⟨"locktb.1", .msg⟩, .fresh 49), (⟨"mAC1.1", .msg⟩, .fresh 31), (⟨"mAC2.1", .msg⟩, .fresh 34), (⟨"mCA1.1", .msg⟩, .fresh 37), (⟨"mCA2.1", .msg⟩, .fresh 40), (⟨"signature.1", .msg⟩, .fresh 10)]
def i25 : transition.Input := ⟨.rule ⟨48, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs25, [66])⟩
def s25 : ExecTrace := runStep transition s24 i25
def bs26 : TamarinDyLean.Replay.Bindings := [(⟨"Y_J.1", .msg⟩, .pub "?Y_J"), (⟨"a1.1", .msg⟩, .fresh 25), (⟨"eid.1", .msg⟩, .fresh 64), (⟨"election.1", .msg⟩, .fresh 4), (⟨"globalCGKP.1", .msg⟩, .fresh 16), (⟨"j.1", .msg⟩, .fresh 22), (⟨"locktb.1", .msg⟩, .fresh 49), (⟨"mAC1.1", .msg⟩, .fresh 31), (⟨"mAC2.1", .msg⟩, .fresh 34), (⟨"mCA1.1", .msg⟩, .fresh 37), (⟨"mCA2.1", .msg⟩, .fresh 40), (⟨"signature.1", .msg⟩, .fresh 10)]
def i26 : transition.Input := ⟨.rule ⟨49, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs26, [68])⟩
def s26 : ExecTrace := runStep transition s25 i26
def i27 : transition.Input := ⟨.isend, (.app "pair" [.fresh 64, .app "pair" [.app "enc" [.app "pub" [.app "sk" [.fresh 4]], .app "phi" [.pub "?x"], .pub "?x.1"], .app "pair" [.app "w" [.app "sk" [.fresh 64], .pub "?x"], .app "pair" [.app "cut" [.app "enc" [.app "pub" [.app "sk" [.fresh 4]], .app "phi" [.app "w" [.app "sk" [.fresh 64], .pub "?x"]], .pub "?x.1"]], .app "pair" [.app "pub" [.app "sk" [.fresh 64]], .app "zkp" [.app "pub" [.app "sk" [.fresh 4]], .app "pub" [.app "sk" [.fresh 64]], .app "enc" [.app "pub" [.app "sk" [.fresh 4]], .app "phi" [.pub "?x"], .pub "?x.1"], .app "cut" [.app "enc" [.app "pub" [.app "sk" [.fresh 4]], .app "phi" [.app "w" [.app "sk" [.fresh 64], .pub "?x"]], .pub "?x.1"]], .app "w" [.app "sk" [.fresh 64], .pub "?x"], .pub "?x.1", .app "sk" [.fresh 64]]]]]]] : GTerm).eval sig⟩
def s27 : ExecTrace := runStep transition s26 i27
def bs28 : TamarinDyLean.Replay.Bindings := [(⟨"a1.1", .msg⟩, .fresh 25), (⟨"election.1", .msg⟩, .fresh 4), (⟨"globalCGKP.1", .msg⟩, .fresh 16), (⟨"j.1", .msg⟩, .fresh 22), (⟨"locktb.1", .msg⟩, .fresh 49), (⟨"mAC1.1", .msg⟩, .fresh 31), (⟨"mAC2.1", .msg⟩, .fresh 34), (⟨"mCA1.1", .msg⟩, .fresh 37), (⟨"mCA2.1", .msg⟩, .fresh 40), (⟨"signature.1", .msg⟩, .fresh 10)]
def i28 : transition.Input := ⟨.rule ⟨51, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs28, [54])⟩
def s28 : ExecTrace := runStep transition s27 i28
def bs29 : TamarinDyLean.Replay.Bindings := [(⟨"a1.1", .msg⟩, .fresh 25), (⟨"election.1", .msg⟩, .fresh 4), (⟨"globalCGKP.1", .msg⟩, .fresh 16), (⟨"j.1", .msg⟩, .fresh 22), (⟨"locktb.1", .msg⟩, .fresh 49), (⟨"mAC1.1", .msg⟩, .fresh 31), (⟨"mAC2.1", .msg⟩, .fresh 34), (⟨"mCA1.1", .msg⟩, .fresh 37), (⟨"mCA2.1", .msg⟩, .fresh 40), (⟨"signature.1", .msg⟩, .fresh 10)]
def i29 : transition.Input := ⟨.rule ⟨52, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs29, [76])⟩
def s29 : ExecTrace := runStep transition s28 i29
def bs30 : TamarinDyLean.Replay.Bindings := [(⟨"a1.1", .msg⟩, .fresh 25), (⟨"election.1", .msg⟩, .fresh 4), (⟨"globalCGKP.1", .msg⟩, .fresh 16), (⟨"j.1", .msg⟩, .fresh 22), (⟨"locktb.1", .msg⟩, .fresh 49), (⟨"mAC1.1", .msg⟩, .fresh 31), (⟨"mAC2.1", .msg⟩, .fresh 34), (⟨"mCA1.1", .msg⟩, .fresh 37), (⟨"mCA2.1", .msg⟩, .fresh 40), (⟨"signature.1", .msg⟩, .fresh 10)]
def i30 : transition.Input := ⟨.rule ⟨53, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs30, [78])⟩
def s30 : ExecTrace := runStep transition s29 i30
def bs31 : TamarinDyLean.Replay.Bindings := [(⟨"C.1", .msg⟩, .app "enc" [.app "pub" [.app "sk" [.fresh 4]], .app "phi" [.pub "?x"], .pub "?x.1"]), (⟨"ClientId.1", .msg⟩, .fresh 64), (⟨"EC.1", .msg⟩, .app "cut" [.app "enc" [.app "pub" [.app "sk" [.fresh 4]], .app "phi" [.app "w" [.app "sk" [.fresh 64], .pub "?x"]], .pub "?x.1"]]), (⟨"P.1", .msg⟩, .app "zkp" [.app "pub" [.app "sk" [.fresh 4]], .app "pub" [.app "sk" [.fresh 64]], .app "enc" [.app "pub" [.app "sk" [.fresh 4]], .app "phi" [.pub "?x"], .pub "?x.1"], .app "cut" [.app "enc" [.app "pub" [.app "sk" [.fresh 4]], .app "phi" [.app "w" [.app "sk" [.fresh 64], .pub "?x"]], .pub "?x.1"]], .app "w" [.app "sk" [.fresh 64], .pub "?x"], .pub "?x.1", .app "sk" [.fresh 64]]), (⟨"PkId.1", .msg⟩, .app "pub" [.app "sk" [.fresh 64]]), (⟨"W.1", .msg⟩, .app "w" [.app "sk" [.fresh 64], .pub "?x"]), (⟨"a1.1", .msg⟩, .fresh 25), (⟨"election.1", .msg⟩, .fresh 4), (⟨"globalCGKP.1", .msg⟩, .fresh 16), (⟨"j.1", .msg⟩, .fresh 22), (⟨"locktb.1", .msg⟩, .fresh 49), (⟨"mAC1.1", .msg⟩, .fresh 31), (⟨"mAC2.1", .msg⟩, .fresh 34), (⟨"mCA1.1", .msg⟩, .fresh 37), (⟨"mCA2.1", .msg⟩, .fresh 40), (⟨"signature.1", .msg⟩, .fresh 10)]
def i31 : transition.Input := ⟨.rule ⟨54, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs31, [80, 74])⟩
def s31 : ExecTrace := runStep transition s30 i31
def bs32 : TamarinDyLean.Replay.Bindings := [(⟨"C.1", .msg⟩, .app "enc" [.app "pub" [.app "sk" [.fresh 4]], .app "phi" [.pub "?x"], .pub "?x.1"]), (⟨"ClientId.1", .msg⟩, .fresh 64), (⟨"EC.1", .msg⟩, .app "cut" [.app "enc" [.app "pub" [.app "sk" [.fresh 4]], .app "phi" [.app "w" [.app "sk" [.fresh 64], .pub "?x"]], .pub "?x.1"]]), (⟨"P.1", .msg⟩, .app "zkp" [.app "pub" [.app "sk" [.fresh 4]], .app "pub" [.app "sk" [.fresh 64]], .app "enc" [.app "pub" [.app "sk" [.fresh 4]], .app "phi" [.pub "?x"], .pub "?x.1"], .app "cut" [.app "enc" [.app "pub" [.app "sk" [.fresh 4]], .app "phi" [.app "w" [.app "sk" [.fresh 64], .pub "?x"]], .pub "?x.1"]], .app "w" [.app "sk" [.fresh 64], .pub "?x"], .pub "?x.1", .app "sk" [.fresh 64]]), (⟨"PkId.1", .msg⟩, .app "pub" [.app "sk" [.fresh 64]]), (⟨"W.1", .msg⟩, .app "w" [.app "sk" [.fresh 64], .pub "?x"]), (⟨"a1.1", .msg⟩, .fresh 25), (⟨"election.1", .msg⟩, .fresh 4), (⟨"globalCGKP.1", .msg⟩, .fresh 16), (⟨"j.1", .msg⟩, .fresh 22), (⟨"locktb.1", .msg⟩, .fresh 49), (⟨"mAC1.1", .msg⟩, .fresh 31), (⟨"mAC2.1", .msg⟩, .fresh 34), (⟨"mCA1.1", .msg⟩, .fresh 37), (⟨"mCA2.1", .msg⟩, .fresh 40), (⟨"signature.1", .msg⟩, .fresh 10)]
def i32 : transition.Input := ⟨.rule ⟨55, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs32, [82])⟩
def s32 : ExecTrace := runStep transition s31 i32
def bs33 : TamarinDyLean.Replay.Bindings := [(⟨"C.1", .msg⟩, .app "enc" [.app "pub" [.app "sk" [.fresh 4]], .app "phi" [.pub "?x"], .pub "?x.1"]), (⟨"ClientId.1", .msg⟩, .fresh 64), (⟨"EC.1", .msg⟩, .app "cut" [.app "enc" [.app "pub" [.app "sk" [.fresh 4]], .app "phi" [.app "w" [.app "sk" [.fresh 64], .pub "?x"]], .pub "?x.1"]]), (⟨"P.1", .msg⟩, .app "zkp" [.app "pub" [.app "sk" [.fresh 4]], .app "pub" [.app "sk" [.fresh 64]], .app "enc" [.app "pub" [.app "sk" [.fresh 4]], .app "phi" [.pub "?x"], .pub "?x.1"], .app "cut" [.app "enc" [.app "pub" [.app "sk" [.fresh 4]], .app "phi" [.app "w" [.app "sk" [.fresh 64], .pub "?x"]], .pub "?x.1"]], .app "w" [.app "sk" [.fresh 64], .pub "?x"], .pub "?x.1", .app "sk" [.fresh 64]]), (⟨"PkId.1", .msg⟩, .app "pub" [.app "sk" [.fresh 64]]), (⟨"W.1", .msg⟩, .app "w" [.app "sk" [.fresh 64], .pub "?x"]), (⟨"a1.1", .msg⟩, .fresh 25), (⟨"election.1", .msg⟩, .fresh 4), (⟨"globalCGKP.1", .msg⟩, .fresh 16), (⟨"j.1", .msg⟩, .fresh 22), (⟨"locktb.1", .msg⟩, .fresh 49), (⟨"mAC1.1", .msg⟩, .fresh 31), (⟨"mAC2.1", .msg⟩, .fresh 34), (⟨"mCA1.1", .msg⟩, .fresh 37), (⟨"mCA2.1", .msg⟩, .fresh 40), (⟨"signature.1", .msg⟩, .fresh 10)]
def i33 : transition.Input := ⟨.rule ⟨57, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs33, [84])⟩
def s33 : ExecTrace := runStep transition s32 i33
def bs34 : TamarinDyLean.Replay.Bindings := [(⟨"C.1", .msg⟩, .app "enc" [.app "pub" [.app "sk" [.fresh 4]], .app "phi" [.pub "?x"], .pub "?x.1"]), (⟨"ClientId.1", .msg⟩, .fresh 64), (⟨"EC.1", .msg⟩, .app "cut" [.app "enc" [.app "pub" [.app "sk" [.fresh 4]], .app "phi" [.app "w" [.app "sk" [.fresh 64], .pub "?x"]], .pub "?x.1"]]), (⟨"P.1", .msg⟩, .app "zkp" [.app "pub" [.app "sk" [.fresh 4]], .app "pub" [.app "sk" [.fresh 64]], .app "enc" [.app "pub" [.app "sk" [.fresh 4]], .app "phi" [.pub "?x"], .pub "?x.1"], .app "cut" [.app "enc" [.app "pub" [.app "sk" [.fresh 4]], .app "phi" [.app "w" [.app "sk" [.fresh 64], .pub "?x"]], .pub "?x.1"]], .app "w" [.app "sk" [.fresh 64], .pub "?x"], .pub "?x.1", .app "sk" [.fresh 64]]), (⟨"PkId.1", .msg⟩, .app "pub" [.app "sk" [.fresh 64]]), (⟨"W.1", .msg⟩, .app "w" [.app "sk" [.fresh 64], .pub "?x"]), (⟨"a1.1", .msg⟩, .fresh 25), (⟨"election.1", .msg⟩, .fresh 4), (⟨"globalCGKP.1", .msg⟩, .fresh 16), (⟨"j.1", .msg⟩, .fresh 22), (⟨"locktb.1", .msg⟩, .fresh 49), (⟨"mAC1.1", .msg⟩, .fresh 31), (⟨"mAC2.1", .msg⟩, .fresh 34), (⟨"mCA1.1", .msg⟩, .fresh 37), (⟨"mCA2.1", .msg⟩, .fresh 40), (⟨"signature.1", .msg⟩, .fresh 10)]
def i34 : transition.Input := ⟨.rule ⟨59, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs34, [86])⟩
def s34 : ExecTrace := runStep transition s33 i34
def bs35 : TamarinDyLean.Replay.Bindings := [(⟨"C.1", .msg⟩, .app "enc" [.app "pub" [.app "sk" [.fresh 4]], .app "phi" [.pub "?x"], .pub "?x.1"]), (⟨"ClientId.1", .msg⟩, .fresh 64), (⟨"EC.1", .msg⟩, .app "cut" [.app "enc" [.app "pub" [.app "sk" [.fresh 4]], .app "phi" [.app "w" [.app "sk" [.fresh 64], .pub "?x"]], .pub "?x.1"]]), (⟨"P.1", .msg⟩, .app "zkp" [.app "pub" [.app "sk" [.fresh 4]], .app "pub" [.app "sk" [.fresh 64]], .app "enc" [.app "pub" [.app "sk" [.fresh 4]], .app "phi" [.pub "?x"], .pub "?x.1"], .app "cut" [.app "enc" [.app "pub" [.app "sk" [.fresh 4]], .app "phi" [.app "w" [.app "sk" [.fresh 64], .pub "?x"]], .pub "?x.1"]], .app "w" [.app "sk" [.fresh 64], .pub "?x"], .pub "?x.1", .app "sk" [.fresh 64]]), (⟨"PkId.1", .msg⟩, .app "pub" [.app "sk" [.fresh 64]]), (⟨"W.1", .msg⟩, .app "w" [.app "sk" [.fresh 64], .pub "?x"]), (⟨"a1.1", .msg⟩, .fresh 25), (⟨"election.1", .msg⟩, .fresh 4), (⟨"globalCGKP.1", .msg⟩, .fresh 16), (⟨"j.1", .msg⟩, .fresh 22), (⟨"lock", .msg⟩, .fresh 89), (⟨"locktb.1", .msg⟩, .fresh 49), (⟨"mAC1.1", .msg⟩, .fresh 31), (⟨"mAC2.1", .msg⟩, .fresh 34), (⟨"mCA1.1", .msg⟩, .fresh 37), (⟨"mCA2.1", .msg⟩, .fresh 40), (⟨"signature.1", .msg⟩, .fresh 10)]
def i35 : transition.Input := ⟨.rule ⟨61, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs35, [88])⟩
def s35 : ExecTrace := runStep transition s34 i35
def bs36 : TamarinDyLean.Replay.Bindings := [(⟨"C.1", .msg⟩, .app "enc" [.app "pub" [.app "sk" [.fresh 4]], .app "phi" [.pub "?x"], .pub "?x.1"]), (⟨"ClientId.1", .msg⟩, .fresh 64), (⟨"EC.1", .msg⟩, .app "cut" [.app "enc" [.app "pub" [.app "sk" [.fresh 4]], .app "phi" [.app "w" [.app "sk" [.fresh 64], .pub "?x"]], .pub "?x.1"]]), (⟨"P.1", .msg⟩, .app "zkp" [.app "pub" [.app "sk" [.fresh 4]], .app "pub" [.app "sk" [.fresh 64]], .app "enc" [.app "pub" [.app "sk" [.fresh 4]], .app "phi" [.pub "?x"], .pub "?x.1"], .app "cut" [.app "enc" [.app "pub" [.app "sk" [.fresh 4]], .app "phi" [.app "w" [.app "sk" [.fresh 64], .pub "?x"]], .pub "?x.1"]], .app "w" [.app "sk" [.fresh 64], .pub "?x"], .pub "?x.1", .app "sk" [.fresh 64]]), (⟨"PkId.1", .msg⟩, .app "pub" [.app "sk" [.fresh 64]]), (⟨"W.1", .msg⟩, .app "w" [.app "sk" [.fresh 64], .pub "?x"]), (⟨"a1.1", .msg⟩, .fresh 25), (⟨"election.1", .msg⟩, .fresh 4), (⟨"globalCGKP.1", .msg⟩, .fresh 16), (⟨"j.1", .msg⟩, .fresh 22), (⟨"lock", .msg⟩, .fresh 89), (⟨"locktb.1", .msg⟩, .fresh 49), (⟨"mAC1.1", .msg⟩, .fresh 31), (⟨"mAC2.1", .msg⟩, .fresh 34), (⟨"mCA1.1", .msg⟩, .fresh 37), (⟨"mCA2.1", .msg⟩, .fresh 40), (⟨"signature.1", .msg⟩, .fresh 10)]
def i36 : transition.Input := ⟨.rule ⟨63, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs36, [91])⟩
def s36 : ExecTrace := runStep transition s35 i36
def bs37 : TamarinDyLean.Replay.Bindings := [(⟨"C.1", .msg⟩, .app "enc" [.app "pub" [.app "sk" [.fresh 4]], .app "phi" [.pub "?x"], .pub "?x.1"]), (⟨"ClientId.1", .msg⟩, .fresh 64), (⟨"EC.1", .msg⟩, .app "cut" [.app "enc" [.app "pub" [.app "sk" [.fresh 4]], .app "phi" [.app "w" [.app "sk" [.fresh 64], .pub "?x"]], .pub "?x.1"]]), (⟨"P.1", .msg⟩, .app "zkp" [.app "pub" [.app "sk" [.fresh 4]], .app "pub" [.app "sk" [.fresh 64]], .app "enc" [.app "pub" [.app "sk" [.fresh 4]], .app "phi" [.pub "?x"], .pub "?x.1"], .app "cut" [.app "enc" [.app "pub" [.app "sk" [.fresh 4]], .app "phi" [.app "w" [.app "sk" [.fresh 64], .pub "?x"]], .pub "?x.1"]], .app "w" [.app "sk" [.fresh 64], .pub "?x"], .pub "?x.1", .app "sk" [.fresh 64]]), (⟨"PkId.1", .msg⟩, .app "pub" [.app "sk" [.fresh 64]]), (⟨"W.1", .msg⟩, .app "w" [.app "sk" [.fresh 64], .pub "?x"]), (⟨"a1.1", .msg⟩, .fresh 25), (⟨"election.1", .msg⟩, .fresh 4), (⟨"globalCGKP.1", .msg⟩, .fresh 16), (⟨"j.1", .msg⟩, .fresh 22), (⟨"lock", .msg⟩, .fresh 89), (⟨"locktb.1", .msg⟩, .fresh 49), (⟨"mAC1.1", .msg⟩, .fresh 31), (⟨"mAC2.1", .msg⟩, .fresh 34), (⟨"mCA1.1", .msg⟩, .fresh 37), (⟨"mCA2.1", .msg⟩, .fresh 40), (⟨"signature.1", .msg⟩, .fresh 10)]
def i37 : transition.Input := ⟨.rule ⟨66, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs37, [93])⟩
def s37 : ExecTrace := runStep transition s36 i37
def bs38 : TamarinDyLean.Replay.Bindings := [(⟨"C.1", .msg⟩, .app "enc" [.app "pub" [.app "sk" [.fresh 4]], .app "phi" [.pub "?x"], .pub "?x.1"]), (⟨"ClientId.1", .msg⟩, .fresh 64), (⟨"EC.1", .msg⟩, .app "cut" [.app "enc" [.app "pub" [.app "sk" [.fresh 4]], .app "phi" [.app "w" [.app "sk" [.fresh 64], .pub "?x"]], .pub "?x.1"]]), (⟨"P.1", .msg⟩, .app "zkp" [.app "pub" [.app "sk" [.fresh 4]], .app "pub" [.app "sk" [.fresh 64]], .app "enc" [.app "pub" [.app "sk" [.fresh 4]], .app "phi" [.pub "?x"], .pub "?x.1"], .app "cut" [.app "enc" [.app "pub" [.app "sk" [.fresh 4]], .app "phi" [.app "w" [.app "sk" [.fresh 64], .pub "?x"]], .pub "?x.1"]], .app "w" [.app "sk" [.fresh 64], .pub "?x"], .pub "?x.1", .app "sk" [.fresh 64]]), (⟨"PkId.1", .msg⟩, .app "pub" [.app "sk" [.fresh 64]]), (⟨"W.1", .msg⟩, .app "w" [.app "sk" [.fresh 64], .pub "?x"]), (⟨"a1.1", .msg⟩, .fresh 25), (⟨"election.1", .msg⟩, .fresh 4), (⟨"globalCGKP.1", .msg⟩, .fresh 16), (⟨"j.1", .msg⟩, .fresh 22), (⟨"lock", .msg⟩, .fresh 89), (⟨"locktb.1", .msg⟩, .fresh 49), (⟨"mAC1.1", .msg⟩, .fresh 31), (⟨"mAC2.1", .msg⟩, .fresh 34), (⟨"mCA1.1", .msg⟩, .fresh 37), (⟨"mCA2.1", .msg⟩, .fresh 40), (⟨"signature.1", .msg⟩, .fresh 10)]
def i38 : transition.Input := ⟨.rule ⟨67, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs38, [95])⟩
def s38 : ExecTrace := runStep transition s37 i38

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.pub "?Y_J") _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig Scytl_Voting_System.Init.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig Scytl_Voting_System.newelection_0_.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig Scytl_Voting_System.outelection_0_1.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig Scytl_Voting_System.newsignature_0_11.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig Scytl_Voting_System.outsignature_0_111.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig Scytl_Voting_System.newglobalCGKP_0_1111.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig Scytl_Voting_System.outglobalCGKP_0_11111.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig Scytl_Voting_System.newj_0_111111.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig Scytl_Voting_System.newa_0_1111111.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig Scytl_Voting_System.outja_0_11111111.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig Scytl_Voting_System.newmAC_0_111111111.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig Scytl_Voting_System.newmAC_0_1111111111.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig Scytl_Voting_System.newmCA_0_11111111111.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig Scytl_Voting_System.newmCA_0_111111111111.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig Scytl_Voting_System.outmACmACmCAmCA_0_1111111111111.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig Scytl_Voting_System.outpubskelectionpubsksignature_0_11111111111111.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (TamarinDyLean.Replay.wf sig Scytl_Voting_System.newlocktb_0_111111111111111.deep bs18 (by native_decide) (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (TamarinDyLean.Replay.wf sig Scytl_Voting_System.p_0_1111111111111111.deep bs19 (by native_decide) (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (TamarinDyLean.Replay.wf sig Scytl_Voting_System.p_0_11111111111111111.deep bs20 (by native_decide) (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (TamarinDyLean.Replay.wf sig Scytl_Voting_System.p_0_111111111111111112.deep bs21 (by native_decide) (by native_decide))
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (TamarinDyLean.Replay.wf sig Scytl_Voting_System.p_1_111111111111111112.deep bs22 (by native_decide) (by native_decide))
theorem r23 : s23.Reachable transition := reachable_step r22 i23 (TamarinDyLean.Replay.wf sig Scytl_Voting_System.inYJ_0_1111111111111111121.deep bs23 (by native_decide) (by native_decide))
theorem r24 : s24.Reachable transition := reachable_step r23 i24 (TamarinDyLean.Replay.wf sig Scytl_Voting_System.neweid_0_11111111111111111211.deep bs24 (by native_decide) (by native_decide))
theorem r25 : s25.Reachable transition := reachable_step r24 i25 (TamarinDyLean.Replay.wf sig Scytl_Voting_System.outeid_0_111111111111111112111.deep bs25 (by native_decide) (by native_decide))
theorem r26 : s26.Reachable transition := reachable_step r25 i26 (TamarinDyLean.Replay.wf sig Scytl_Voting_System.outeidskeidfskglobalCGKPwskeidvYJfskglobalCGKPwskeidcceidcceid_0_1111111111111111121111.deep bs26 (by native_decide) (by native_decide))
theorem r27 : s27.Reachable transition := reachable_step r26 i27 (Deriv.sound sig s26 (.app "pair" [.sent 69, .app "pair" [.app "enc" [.app "fst" [.sent 48], .app "phi" [.pub "?x"], .pub "?x.1"], .app "pair" [.app "w" [.app "fst" [.app "snd" [.sent 72]], .pub "?x"], .app "pair" [.app "cut" [.app "enc" [.app "fst" [.sent 48], .app "phi" [.app "w" [.app "fst" [.app "snd" [.sent 72]], .pub "?x"]], .pub "?x.1"]], .app "pair" [.app "pub" [.app "fst" [.app "snd" [.sent 72]]], .app "zkp" [.app "fst" [.sent 48], .app "pub" [.app "fst" [.app "snd" [.sent 72]]], .app "enc" [.app "fst" [.sent 48], .app "phi" [.pub "?x"], .pub "?x.1"], .app "cut" [.app "enc" [.app "fst" [.sent 48], .app "phi" [.app "w" [.app "fst" [.app "snd" [.sent 72]], .pub "?x"]], .pub "?x.1"]], .app "w" [.app "fst" [.app "snd" [.sent 72]], .pub "?x"], .pub "?x.1", .app "fst" [.app "snd" [.sent 72]]]]]]]]) _ (by native_decide))
theorem r28 : s28.Reachable transition := reachable_step r27 i28 (TamarinDyLean.Replay.wf sig Scytl_Voting_System.p_0_11111111111111112.deep bs28 (by native_decide) (by native_decide))
theorem r29 : s29.Reachable transition := reachable_step r28 i29 (TamarinDyLean.Replay.wf sig Scytl_Voting_System.p_1_11111111111111112.deep bs29 (by native_decide) (by native_decide))
theorem r30 : s30.Reachable transition := reachable_step r29 i30 (TamarinDyLean.Replay.wf sig Scytl_Voting_System.Serv_0_111111111111111121.deep bs30 (by native_decide) (by native_decide))
theorem r31 : s31.Reachable transition := reachable_step r30 i31 (TamarinDyLean.Replay.wf sig Scytl_Voting_System.inClientIdCWECPkIdP_0_1111111111111111211.deep bs31 (by native_decide) (by native_decide))
theorem r32 : s32.Reachable transition := reachable_step r31 i32 (TamarinDyLean.Replay.wf sig Scytl_Voting_System.ifPkIdpkClientId_0_11111111111111112111.deep bs32 (by native_decide) (by native_decide))
theorem r33 : s33.Reachable transition := reachable_step r32 i33 (TamarinDyLean.Replay.wf sig Scytl_Voting_System.ifverifPpubskelectionpkClientIdCECWPtrue_0_111111111111111121111.deep bs33 (by native_decide) (by native_decide))
theorem r34 : s34.Reachable transition := reachable_step r33 i34 (TamarinDyLean.Replay.wf sig Scytl_Voting_System.ifverifEpubskelectionCtrue_0_1111111111111111211111.deep bs34 (by native_decide) (by native_decide))
theorem r35 : s35.Reachable transition := reachable_step r34 i35 (TamarinDyLean.Replay.wf sig Scytl_Voting_System.locklocktb_0_11111111111111112111111.deep bs35 (by native_decide) (by native_decide))
theorem r36 : s36.Reachable transition := reachable_step r35 i36 (TamarinDyLean.Replay.wf sig Scytl_Voting_System.lookupClientIdasotherB_1_111111111111111121111111.deep bs36 (by native_decide) (by native_decide))
theorem r37 : s37.Reachable transition := reachable_step r36 i37 (TamarinDyLean.Replay.wf sig Scytl_Voting_System.insertClientIdCWECPkIdP_0_1111111111111111211111112.deep bs37 (by native_decide) (by native_decide))
theorem r38 : s38.Reachable transition := reachable_step r37 i38 (TamarinDyLean.Replay.wf sig Scytl_Voting_System.eventInsertBBClientIdCWECPkIdP_0_11111111111111112111111121.deep bs38 (by native_decide) (by native_decide))

theorem reachable : s38.Reachable transition := r38

theorem linear : Linear TamarinDyLean.DFact s38 := linear_of_nodup s38 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s38).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s38 Scytl_Voting_System.exists_vote.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s38))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s38 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : Scytl_Voting_System.exists_vote := (semantics_iff Scytl_Voting_System.exists_vote.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s38, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s38) (by native_decide)⟩
end Scytl_Voting_System.Replay
