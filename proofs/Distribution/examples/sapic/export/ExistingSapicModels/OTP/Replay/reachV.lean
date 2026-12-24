-- The replay of Tamarin's trace for lemma `reachV` of `examples/sapic/export/ExistingSapicModels/OTP.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.sapic.export.ExistingSapicModels.OTP.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.sapic.export.ExistingSapicModels.OTP.ReplayModel

set_option tamarin.corpusLemmas true

namespace OTP.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := []
def i1 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"skV.1", .msg⟩, .fresh 2)]
def i2 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [1])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"pc.1", .msg⟩, .fresh 5), (⟨"skV.1", .msg⟩, .fresh 2)]
def i3 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [4])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"cu.1", .msg⟩, .fresh 8), (⟨"pc.1", .msg⟩, .fresh 5), (⟨"skV.1", .msg⟩, .fresh 2)]
def i4 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [7])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"cu.1", .msg⟩, .fresh 8), (⟨"pc.1", .msg⟩, .fresh 5), (⟨"pw.1", .msg⟩, .fresh 11), (⟨"skV.1", .msg⟩, .fresh 2)]
def i5 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [10])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"cu.1", .msg⟩, .fresh 8), (⟨"pc.1", .msg⟩, .fresh 5), (⟨"pw.1", .msg⟩, .fresh 11), (⟨"skV.1", .msg⟩, .fresh 2)]
def i6 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [13])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"cu.1", .msg⟩, .fresh 8), (⟨"pc.1", .msg⟩, .fresh 5), (⟨"pw.1", .msg⟩, .fresh 11), (⟨"skV.1", .msg⟩, .fresh 2)]
def i7 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [15])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"cu.1", .msg⟩, .fresh 8), (⟨"pc.1", .msg⟩, .fresh 5), (⟨"pw.1", .msg⟩, .fresh 11), (⟨"skV.1", .msg⟩, .fresh 2)]
def i8 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [17])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"cu.1", .msg⟩, .fresh 8), (⟨"pc.1", .msg⟩, .fresh 5), (⟨"pw.1", .msg⟩, .fresh 11), (⟨"skV.1", .msg⟩, .fresh 2)]
def i9 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [19])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"cu.1", .msg⟩, .fresh 8), (⟨"pc.1", .msg⟩, .fresh 5), (⟨"pw.1", .msg⟩, .fresh 11), (⟨"skV.1", .msg⟩, .fresh 2)]
def i10 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [22])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"cu.1", .msg⟩, .fresh 8), (⟨"pc.1", .msg⟩, .fresh 5), (⟨"pw.1", .msg⟩, .fresh 11), (⟨"skV.1", .msg⟩, .fresh 2)]
def i11 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [24])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"cu.1", .msg⟩, .fresh 8), (⟨"pc.1", .msg⟩, .fresh 5), (⟨"pw.1", .msg⟩, .fresh 11), (⟨"skV.1", .msg⟩, .fresh 2)]
def i12 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [27])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"cu.1", .msg⟩, .fresh 8), (⟨"pc.1", .msg⟩, .fresh 5), (⟨"pw.1", .msg⟩, .fresh 11), (⟨"skV.1", .msg⟩, .fresh 2)]
def i13 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [29])⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"cu.1", .msg⟩, .fresh 8), (⟨"pc.1", .msg⟩, .fresh 5), (⟨"pw.1", .msg⟩, .fresh 11), (⟨"skV.1", .msg⟩, .fresh 2)]
def i14 : transition.Input := ⟨.rule ⟨49, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [32])⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"cu.1", .msg⟩, .fresh 8), (⟨"pc.1", .msg⟩, .fresh 5), (⟨"pw.1", .msg⟩, .fresh 11), (⟨"skV.1", .msg⟩, .fresh 2)]
def i15 : transition.Input := ⟨.rule ⟨50, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [34])⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"cu.1", .msg⟩, .fresh 8), (⟨"pc.1", .msg⟩, .fresh 5), (⟨"pw.1", .msg⟩, .fresh 11), (⟨"skV.1", .msg⟩, .fresh 2)]
def i16 : transition.Input := ⟨.rule ⟨51, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [36])⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"cu.1", .msg⟩, .fresh 8), (⟨"pc.1", .msg⟩, .fresh 5), (⟨"pw.1", .msg⟩, .fresh 11), (⟨"skV.1", .msg⟩, .fresh 2)]
def i17 : transition.Input := ⟨.rule ⟨64, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [39])⟩
def s17 : ExecTrace := runStep transition s16 i17
def bs18 : TamarinDyLean.Replay.Bindings := [(⟨"cu.1", .msg⟩, .fresh 8), (⟨"pc.1", .msg⟩, .fresh 5), (⟨"pw.1", .msg⟩, .fresh 11), (⟨"skV.1", .msg⟩, .fresh 2)]
def i18 : transition.Input := ⟨.rule ⟨65, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [41])⟩
def s18 : ExecTrace := runStep transition s17 i18
def bs19 : TamarinDyLean.Replay.Bindings := [(⟨"cu.1", .msg⟩, .fresh 8), (⟨"pc.1", .msg⟩, .fresh 5), (⟨"pw.1", .msg⟩, .fresh 11), (⟨"skV.1", .msg⟩, .fresh 2)]
def i19 : transition.Input := ⟨.rule ⟨66, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs19, [43])⟩
def s19 : ExecTrace := runStep transition s18 i19
def bs20 : TamarinDyLean.Replay.Bindings := [(⟨"cu.1", .msg⟩, .fresh 8), (⟨"pc.1", .msg⟩, .fresh 5), (⟨"pw.1", .msg⟩, .fresh 11), (⟨"shared_k.2", .msg⟩, .fresh 46), (⟨"skV.1", .msg⟩, .fresh 2)]
def i20 : transition.Input := ⟨.rule ⟨67, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [45])⟩
def s20 : ExecTrace := runStep transition s19 i20
def bs21 : TamarinDyLean.Replay.Bindings := [(⟨"cu.1", .msg⟩, .fresh 8), (⟨"pc.1", .msg⟩, .fresh 5), (⟨"pw.1", .msg⟩, .fresh 11), (⟨"shared_k.2", .msg⟩, .fresh 46), (⟨"skV.1", .msg⟩, .fresh 2)]
def i21 : transition.Input := ⟨.rule ⟨68, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs21, [48])⟩
def s21 : ExecTrace := runStep transition s20 i21
def bs22 : TamarinDyLean.Replay.Bindings := [(⟨"cu.1", .msg⟩, .fresh 8), (⟨"pc.1", .msg⟩, .fresh 5), (⟨"pw.1", .msg⟩, .fresh 11), (⟨"shared_k.2", .msg⟩, .fresh 46), (⟨"skV.1", .msg⟩, .fresh 2)]
def i22 : transition.Input := ⟨.rule ⟨69, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs22, [50])⟩
def s22 : ExecTrace := runStep transition s21 i22
def i23 : transition.Input := ⟨.isend, (.app "shared" [.app "pair" [.app "aenc" [.fresh 46, .app "pk" [.fresh 2]], .app "rep" [.app "aenc" [.fresh 46, .app "pk" [.fresh 2]], .pub "loc"]]] : GTerm).eval sig⟩
def s23 : ExecTrace := runStep transition s22 i23
def bs24 : TamarinDyLean.Replay.Bindings := [(⟨"cu.1", .msg⟩, .fresh 8), (⟨"pc.1", .msg⟩, .fresh 5), (⟨"pw.1", .msg⟩, .fresh 11), (⟨"skV.1", .msg⟩, .fresh 2)]
def i24 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs24, [27])⟩
def s24 : ExecTrace := runStep transition s23 i24
def bs25 : TamarinDyLean.Replay.Bindings := [(⟨"cu.1", .msg⟩, .fresh 8), (⟨"pc.1", .msg⟩, .fresh 5), (⟨"pw.1", .msg⟩, .fresh 11), (⟨"skV.1", .msg⟩, .fresh 2)]
def i25 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs25, [57])⟩
def s25 : ExecTrace := runStep transition s24 i25
def bs26 : TamarinDyLean.Replay.Bindings := [(⟨"cu.1", .msg⟩, .fresh 8), (⟨"pc.1", .msg⟩, .fresh 5), (⟨"pw.1", .msg⟩, .fresh 11), (⟨"skV.1", .msg⟩, .fresh 2)]
def i26 : transition.Input := ⟨.rule ⟨14, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs26, [59])⟩
def s26 : ExecTrace := runStep transition s25 i26
def bs27 : TamarinDyLean.Replay.Bindings := [(⟨"cu.1", .msg⟩, .fresh 8), (⟨"pc.1", .msg⟩, .fresh 5), (⟨"pw.1", .msg⟩, .fresh 11), (⟨"share.1", .msg⟩, .app "shared" [.app "pair" [.app "aenc" [.fresh 46, .app "pk" [.fresh 2]], .app "rep" [.app "aenc" [.fresh 46, .app "pk" [.fresh 2]], .pub "loc"]]]), (⟨"skV.1", .msg⟩, .fresh 2)]
def i27 : transition.Input := ⟨.rule ⟨15, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs27, [62, 55])⟩
def s27 : ExecTrace := runStep transition s26 i27
def bs28 : TamarinDyLean.Replay.Bindings := [(⟨"cu.1", .msg⟩, .fresh 8), (⟨"pc.1", .msg⟩, .fresh 5), (⟨"pw.1", .msg⟩, .fresh 11), (⟨"share.1", .msg⟩, .app "shared" [.app "pair" [.app "aenc" [.fresh 46, .app "pk" [.fresh 2]], .app "rep" [.app "aenc" [.fresh 46, .app "pk" [.fresh 2]], .pub "loc"]]]), (⟨"skV.1", .msg⟩, .fresh 2)]
def i28 : transition.Input := ⟨.rule ⟨16, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs28, [64])⟩
def s28 : ExecTrace := runStep transition s27 i28
def bs29 : TamarinDyLean.Replay.Bindings := [(⟨"cu.1", .msg⟩, .fresh 8), (⟨"cypher.1", .msg⟩, .app "aenc" [.fresh 46, .app "pk" [.fresh 2]]), (⟨"pc.1", .msg⟩, .fresh 5), (⟨"pw.1", .msg⟩, .fresh 11), (⟨"share.1", .msg⟩, .app "shared" [.app "pair" [.app "aenc" [.fresh 46, .app "pk" [.fresh 2]], .app "rep" [.app "aenc" [.fresh 46, .app "pk" [.fresh 2]], .pub "loc"]]]), (⟨"signed.1", .msg⟩, .app "rep" [.app "aenc" [.fresh 46, .app "pk" [.fresh 2]], .pub "loc"]), (⟨"skV.1", .msg⟩, .fresh 2)]
def i29 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs29, [66])⟩
def s29 : ExecTrace := runStep transition s28 i29
def bs30 : TamarinDyLean.Replay.Bindings := [(⟨"cu.1", .msg⟩, .fresh 8), (⟨"cypher.1", .msg⟩, .app "aenc" [.fresh 46, .app "pk" [.fresh 2]]), (⟨"pc.1", .msg⟩, .fresh 5), (⟨"pw.1", .msg⟩, .fresh 11), (⟨"share.1", .msg⟩, .app "shared" [.app "pair" [.app "aenc" [.fresh 46, .app "pk" [.fresh 2]], .app "rep" [.app "aenc" [.fresh 46, .app "pk" [.fresh 2]], .pub "loc"]]]), (⟨"signed.1", .msg⟩, .app "rep" [.app "aenc" [.fresh 46, .app "pk" [.fresh 2]], .pub "loc"]), (⟨"skV.1", .msg⟩, .fresh 2)]
def i30 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs30, [68])⟩
def s30 : ExecTrace := runStep transition s29 i30
def bs31 : TamarinDyLean.Replay.Bindings := [(⟨"cu.1", .msg⟩, .fresh 8), (⟨"cypher.1", .msg⟩, .app "aenc" [.fresh 46, .app "pk" [.fresh 2]]), (⟨"pc.1", .msg⟩, .fresh 5), (⟨"pw.1", .msg⟩, .fresh 11), (⟨"share.1", .msg⟩, .app "shared" [.app "pair" [.app "aenc" [.fresh 46, .app "pk" [.fresh 2]], .app "rep" [.app "aenc" [.fresh 46, .app "pk" [.fresh 2]], .pub "loc"]]]), (⟨"signed.1", .msg⟩, .app "rep" [.app "aenc" [.fresh 46, .app "pk" [.fresh 2]], .pub "loc"]), (⟨"skV.1", .msg⟩, .fresh 2), (⟨"x.4", .msg⟩, .fresh 46), (⟨"x.5", .msg⟩, .fresh 2)]
def i31 : transition.Input := ⟨.rule ⟨19, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs31, [70])⟩
def s31 : ExecTrace := runStep transition s30 i31
def bs32 : TamarinDyLean.Replay.Bindings := [(⟨"cu.1", .msg⟩, .fresh 8), (⟨"cypher.1", .msg⟩, .app "aenc" [.fresh 46, .app "pk" [.fresh 2]]), (⟨"pc.1", .msg⟩, .fresh 5), (⟨"pw.1", .msg⟩, .fresh 11), (⟨"share.1", .msg⟩, .app "shared" [.app "pair" [.app "aenc" [.fresh 46, .app "pk" [.fresh 2]], .app "rep" [.app "aenc" [.fresh 46, .app "pk" [.fresh 2]], .pub "loc"]]]), (⟨"shared_k.1", .msg⟩, .fresh 46), (⟨"signed.1", .msg⟩, .app "rep" [.app "aenc" [.fresh 46, .app "pk" [.fresh 2]], .pub "loc"]), (⟨"skV.1", .msg⟩, .fresh 2)]
def i32 : transition.Input := ⟨.rule ⟨20, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs32, [72])⟩
def s32 : ExecTrace := runStep transition s31 i32
def bs33 : TamarinDyLean.Replay.Bindings := [(⟨"cu.1", .msg⟩, .fresh 8), (⟨"cypher.1", .msg⟩, .app "aenc" [.fresh 46, .app "pk" [.fresh 2]]), (⟨"pc.1", .msg⟩, .fresh 5), (⟨"pw.1", .msg⟩, .fresh 11), (⟨"share.1", .msg⟩, .app "shared" [.app "pair" [.app "aenc" [.fresh 46, .app "pk" [.fresh 2]], .app "rep" [.app "aenc" [.fresh 46, .app "pk" [.fresh 2]], .pub "loc"]]]), (⟨"shared_k.1", .msg⟩, .fresh 46), (⟨"signed.1", .msg⟩, .app "rep" [.app "aenc" [.fresh 46, .app "pk" [.fresh 2]], .pub "loc"]), (⟨"skV.1", .msg⟩, .fresh 2)]
def i33 : transition.Input := ⟨.rule ⟨21, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs33, [74])⟩
def s33 : ExecTrace := runStep transition s32 i33
def bs34 : TamarinDyLean.Replay.Bindings := [(⟨"cu.1", .msg⟩, .fresh 8), (⟨"cypher.1", .msg⟩, .app "aenc" [.fresh 46, .app "pk" [.fresh 2]]), (⟨"pc.1", .msg⟩, .fresh 5), (⟨"pw.1", .msg⟩, .fresh 11), (⟨"share.1", .msg⟩, .app "shared" [.app "pair" [.app "aenc" [.fresh 46, .app "pk" [.fresh 2]], .app "rep" [.app "aenc" [.fresh 46, .app "pk" [.fresh 2]], .pub "loc"]]]), (⟨"shared_k.1", .msg⟩, .fresh 46), (⟨"signed.1", .msg⟩, .app "rep" [.app "aenc" [.fresh 46, .app "pk" [.fresh 2]], .pub "loc"]), (⟨"skV.1", .msg⟩, .fresh 2)]
def i34 : transition.Input := ⟨.rule ⟨23, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs34, [76])⟩
def s34 : ExecTrace := runStep transition s33 i34

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig OTP.Init.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig OTP.newskV_0_.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig OTP.newpcchannel_0_1.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig OTP.newcuchannel_0_11.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig OTP.newpw_0_111.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig OTP.eventChancuchannel_0_1111.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig OTP.eventChanpcchannel_0_11111.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig OTP.outpw_0_111111.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig OTP.eventKeyskV_0_1111111.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig OTP.outpkskV_0_11111111.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig OTP.p_0_111111111.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig OTP.p_1_111111111.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig OTP.p_0_1111111111.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig OTP.p_0_11111111112.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig OTP.p_1_11111111112.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig OTP.p_0_111111111121.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig OTP.p_0_1111111111212.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (TamarinDyLean.Replay.wf sig OTP.p_1_1111111111212.deep bs18 (by native_decide) (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (TamarinDyLean.Replay.wf sig OTP.enclave_0_11111111112121.deep bs19 (by native_decide) (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (TamarinDyLean.Replay.wf sig OTP.newsharedk_0_111111111121211.deep bs20 (by native_decide) (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (TamarinDyLean.Replay.wf sig OTP.eventSessionPpkskVsharedk_0_1111111111212111.deep bs21 (by native_decide) (by native_decide))
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (TamarinDyLean.Replay.wf sig OTP.outsharedaencsharedkpkskVrepaencsharedkpkskVloc_0_11111111112121111.deep bs22 (by native_decide) (by native_decide))
theorem r23 : s23.Reachable transition := reachable_step r22 i23 (Deriv.sound sig s22 (.sent 53) _ (by native_decide))
theorem r24 : s24.Reachable transition := reachable_step r23 i24 (TamarinDyLean.Replay.wf sig OTP.p_1_111111111.deep bs24 (by native_decide) (by native_decide))
theorem r25 : s25.Reachable transition := reachable_step r24 i25 (TamarinDyLean.Replay.wf sig OTP.p_0_1111111111.deep bs25 (by native_decide) (by native_decide))
theorem r26 : s26.Reachable transition := reachable_step r25 i26 (TamarinDyLean.Replay.wf sig OTP.server_0_11111111111.deep bs26 (by native_decide) (by native_decide))
theorem r27 : s27.Reachable transition := reachable_step r26 i27 (TamarinDyLean.Replay.wf sig OTP.inshare_0_111111111111.deep bs27 (by native_decide) (by native_decide))
theorem r28 : s28.Reachable transition := reachable_step r27 i28 (TamarinDyLean.Replay.wf sig OTP.letcyphersigneddsharedshare_0_1111111111111.deep bs28 (by native_decide) (by native_decide))
theorem r29 : s29.Reachable transition := reachable_step r28 i29 (TamarinDyLean.Replay.wf sig OTP.letcyphersigneddsharedshare_1_1111111111111.deep bs29 (by native_decide) (by native_decide))
theorem r30 : s30.Reachable transition := reachable_step r29 i30 (TamarinDyLean.Replay.wf sig OTP.letsharedkadeccypherskV_0_11111111111111.deep bs30 (by native_decide) (by native_decide))
theorem r31 : s31.Reachable transition := reachable_step r30 i31 (TamarinDyLean.Replay.wf sig OTP.letsharedkadeccypherskV_1_11111111111111.deep bs31 (by native_decide) (by native_decide))
theorem r32 : s32.Reachable transition := reachable_step r31 i32 (TamarinDyLean.Replay.wf sig OTP.letsharedkadeccypherskV_2_11111111111111.deep bs32 (by native_decide) (by native_decide))
theorem r33 : s33.Reachable transition := reachable_step r32 i33 (TamarinDyLean.Replay.wf sig OTP.ifaencsharedkpkskVcheckrepsignedloc_0_111111111111111.deep bs33 (by native_decide) (by native_decide))
theorem r34 : s34.Reachable transition := reachable_step r33 i34 (TamarinDyLean.Replay.wf sig OTP.eventSessionVpkskVsharedk_0_1111111111111111.deep bs34 (by native_decide) (by native_decide))

theorem reachable : s34.Reachable transition := r34

theorem linear : Linear TamarinDyLean.DFact s34 := linear_of_nodup s34 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s34).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s34 OTP.reachV.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s34))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s34 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : OTP.reachV := (semantics_iff OTP.reachV.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s34, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s34) (by native_decide)⟩
end OTP.Replay
