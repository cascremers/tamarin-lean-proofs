-- The replay of Tamarin's trace for lemma `auto_verify_multiple_pkes` of `examples/asiaccs20-eccDAA/CERTIFY/TPM_DAA_JoinCertify_with_fix_noBSN.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.asiaccs20_eccDAA.CERTIFY.TPM_DAA_JoinCertify_with_fix_noBSN.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.asiaccs20_eccDAA.CERTIFY.TPM_DAA_JoinCertify_with_fix_noBSN.ReplayModel

set_option tamarin.corpusLemmas true

namespace TPM_DAA_JoinCertify_with_fix_noBSN.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"TPM_AES_Seed", .fresh⟩, .fresh 0), (⟨"TPM_EK_Seed", .fresh⟩, .fresh 1), (⟨"PS", .pub⟩, .pub "$PS.1")]
def i1 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"AS", .pub⟩, .pub "$AS.1")]
def i2 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"TPM_AES_Seed", .fresh⟩, .fresh 8), (⟨"TPM_EK_Seed", .fresh⟩, .fresh 9), (⟨"PS", .pub⟩, .pub "$PS")]
def i3 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"AS", .pub⟩, .pub "$AS")]
def i4 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"x", .fresh⟩, .fresh 16), (⟨"y", .fresh⟩, .fresh 17)]
def i5 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"I", .msg⟩, .pub "Issuer"), (⟨"AS", .pub⟩, .pub "$AS.1"), (⟨"PS", .pub⟩, .pub "$PS.1")]
def i6 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [5, 7, 21])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .pub "createPrimary"), (⟨"A", .pub⟩, .pub "$AS.1"), (⟨"B", .pub⟩, .pub "$PS.1")]
def i7 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [24, 25])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .pub "createPrimary"), (⟨"A", .pub⟩, .pub "$AS.1"), (⟨"B", .pub⟩, .pub "$PS.1")]
def i8 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [28])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"TPM_EK_Seed", .fresh⟩, .fresh 1), (⟨"AS", .pub⟩, .pub "$AS.1"), (⟨"PS", .pub⟩, .pub "$PS.1")]
def i9 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [30, 4])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.app "pair" [.pub "EK_public_data", .app "pk" [.app "KDF_EK" [.fresh 1]]], .pub "returnEK"]), (⟨"A", .pub⟩, .pub "$PS.1"), (⟨"B", .pub⟩, .pub "$AS.1")]
def i10 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [32, 26])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.app "pair" [.pub "EK_public_data", .app "pk" [.app "KDF_EK" [.fresh 1]]], .pub "returnEK"]), (⟨"A", .pub⟩, .pub "$PS.1"), (⟨"B", .pub⟩, .pub "$AS.1")]
def i11 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [36])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"TPM_EK_Seed", .fresh⟩, .fresh 1), (⟨"AS", .pub⟩, .pub "$AS.1"), (⟨"PS", .pub⟩, .pub "$PS.1")]
def i12 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [38])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.app "pk" [.app "KDF_EK" [.fresh 1]], .pub "createDAAKey"]), (⟨"A", .pub⟩, .pub "$AS.1"), (⟨"B", .pub⟩, .pub "$PS.1")]
def i13 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [40, 25])⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.app "pk" [.app "KDF_EK" [.fresh 1]], .pub "createDAAKey"]), (⟨"A", .pub⟩, .pub "$AS.1"), (⟨"B", .pub⟩, .pub "$PS.1")]
def i14 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [43])⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"TPM_EK_Seed", .fresh⟩, .fresh 1), (⟨"f", .fresh⟩, .fresh 46), (⟨"aes_key", .msg⟩, .app "KDF_AES" [.fresh 0]), (⟨"AS", .pub⟩, .pub "$AS.1"), (⟨"PS", .pub⟩, .pub "$PS.1")]
def i15 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [45, 3])⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.app "senc" [.fresh 46, .app "KDF_AES" [.fresh 0]], .app "pair" [.app "pair" [.pub "DAA_public_data", .app "multp" [.fresh 46, .pub "P1"]], .pub "returnDAAKey"]]), (⟨"A", .pub⟩, .pub "$PS.1"), (⟨"B", .pub⟩, .pub "$AS.1")]
def i16 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [48, 26])⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"I", .msg⟩, .pub "Issuer"), (⟨"AS", .pub⟩, .pub "$AS"), (⟨"PS", .pub⟩, .pub "$PS")]
def i17 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [13, 15, 21])⟩
def s17 : ExecTrace := runStep transition s16 i17
def bs18 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .pub "createPrimary"), (⟨"A", .pub⟩, .pub "$AS"), (⟨"B", .pub⟩, .pub "$PS")]
def i18 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [53, 54])⟩
def s18 : ExecTrace := runStep transition s17 i18
def bs19 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .pub "createPrimary"), (⟨"A", .pub⟩, .pub "$AS"), (⟨"B", .pub⟩, .pub "$PS")]
def i19 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs19, [57])⟩
def s19 : ExecTrace := runStep transition s18 i19
def bs20 : TamarinDyLean.Replay.Bindings := [(⟨"TPM_EK_Seed", .fresh⟩, .fresh 9), (⟨"AS", .pub⟩, .pub "$AS"), (⟨"PS", .pub⟩, .pub "$PS")]
def i20 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [59, 12])⟩
def s20 : ExecTrace := runStep transition s19 i20
def bs21 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.app "pair" [.pub "EK_public_data", .app "pk" [.app "KDF_EK" [.fresh 9]]], .pub "returnEK"]), (⟨"A", .pub⟩, .pub "$PS"), (⟨"B", .pub⟩, .pub "$AS")]
def i21 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs21, [61, 55])⟩
def s21 : ExecTrace := runStep transition s20 i21
def bs22 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.app "pair" [.pub "EK_public_data", .app "pk" [.app "KDF_EK" [.fresh 9]]], .pub "returnEK"]), (⟨"A", .pub⟩, .pub "$PS"), (⟨"B", .pub⟩, .pub "$AS")]
def i22 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs22, [65])⟩
def s22 : ExecTrace := runStep transition s21 i22
def bs23 : TamarinDyLean.Replay.Bindings := [(⟨"TPM_EK_Seed", .fresh⟩, .fresh 9), (⟨"AS", .pub⟩, .pub "$AS"), (⟨"PS", .pub⟩, .pub "$PS")]
def i23 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs23, [67])⟩
def s23 : ExecTrace := runStep transition s22 i23
def bs24 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.app "pk" [.app "KDF_EK" [.fresh 9]], .pub "createDAAKey"]), (⟨"A", .pub⟩, .pub "$AS"), (⟨"B", .pub⟩, .pub "$PS")]
def i24 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs24, [69, 54])⟩
def s24 : ExecTrace := runStep transition s23 i24
def bs25 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.app "pk" [.app "KDF_EK" [.fresh 9]], .pub "createDAAKey"]), (⟨"A", .pub⟩, .pub "$AS"), (⟨"B", .pub⟩, .pub "$PS")]
def i25 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs25, [72])⟩
def s25 : ExecTrace := runStep transition s24 i25
def bs26 : TamarinDyLean.Replay.Bindings := [(⟨"TPM_EK_Seed", .fresh⟩, .fresh 9), (⟨"f", .fresh⟩, .fresh 75), (⟨"aes_key", .msg⟩, .app "KDF_AES" [.fresh 8]), (⟨"AS", .pub⟩, .pub "$AS"), (⟨"PS", .pub⟩, .pub "$PS")]
def i26 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs26, [74, 11])⟩
def s26 : ExecTrace := runStep transition s25 i26
def bs27 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.app "senc" [.fresh 75, .app "KDF_AES" [.fresh 8]], .app "pair" [.app "pair" [.pub "DAA_public_data", .app "multp" [.fresh 75, .pub "P1"]], .pub "returnDAAKey"]]), (⟨"A", .pub⟩, .pub "$PS"), (⟨"B", .pub⟩, .pub "$AS")]
def i27 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs27, [77, 55])⟩
def s27 : ExecTrace := runStep transition s26 i27
def bs28 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.app "senc" [.fresh 75, .app "KDF_AES" [.fresh 8]], .app "pair" [.app "pair" [.pub "DAA_public_data", .app "multp" [.fresh 75, .pub "P1"]], .pub "returnDAAKey"]]), (⟨"A", .pub⟩, .pub "$PS"), (⟨"B", .pub⟩, .pub "$AS")]
def i28 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs28, [80])⟩
def s28 : ExecTrace := runStep transition s27 i28
def bs29 : TamarinDyLean.Replay.Bindings := [(⟨"TPM_AES_Seed", .fresh⟩, .fresh 8), (⟨"TPM_EK_Seed", .fresh⟩, .fresh 9), (⟨"f", .fresh⟩, .fresh 75), (⟨"AS", .pub⟩, .pub "$AS"), (⟨"PS", .pub⟩, .pub "$PS")]
def i29 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs29, [82, 70])⟩
def s29 : ExecTrace := runStep transition s28 i29
def i30 : transition.Input := ⟨.isend, (.app "pair" [.app "pk" [.app "KDF_EK" [.fresh 9]], .app "pair" [.app "pair" [.pub "DAA_public_data", .app "multp" [.fresh 75, .pub "P1"]], .pub "join_Issuer_1"]] : GTerm).eval sig⟩
def s30 : ExecTrace := runStep transition s29 i30
def bs31 : TamarinDyLean.Replay.Bindings := [(⟨"K_1", .fresh⟩, .fresh 89), (⟨"s", .fresh⟩, .fresh 90), (⟨"TPM_EK_Seed", .msg⟩, .fresh 9), (⟨"f", .msg⟩, .fresh 75)]
def i31 : transition.Input := ⟨.rule ⟨14, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs31, [88, 84])⟩
def s31 : ExecTrace := runStep transition s30 i31
def bs32 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.app "senc" [.fresh 46, .app "KDF_AES" [.fresh 0]], .app "pair" [.app "pair" [.pub "DAA_public_data", .app "multp" [.fresh 46, .pub "P1"]], .pub "returnDAAKey"]]), (⟨"A", .pub⟩, .pub "$PS.1"), (⟨"B", .pub⟩, .pub "$AS.1")]
def i32 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs32, [51])⟩
def s32 : ExecTrace := runStep transition s31 i32
def bs33 : TamarinDyLean.Replay.Bindings := [(⟨"TPM_AES_Seed", .fresh⟩, .fresh 0), (⟨"TPM_EK_Seed", .fresh⟩, .fresh 1), (⟨"f", .fresh⟩, .fresh 46), (⟨"AS", .pub⟩, .pub "$AS.1"), (⟨"PS", .pub⟩, .pub "$PS.1")]
def i33 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs33, [95, 41])⟩
def s33 : ExecTrace := runStep transition s32 i33
def i34 : transition.Input := ⟨.isend, (.app "pair" [.app "pk" [.app "KDF_EK" [.fresh 1]], .app "pair" [.app "pair" [.pub "DAA_public_data", .app "multp" [.fresh 46, .pub "P1"]], .pub "join_Issuer_1"]] : GTerm).eval sig⟩
def s34 : ExecTrace := runStep transition s33 i34
def bs35 : TamarinDyLean.Replay.Bindings := [(⟨"K_1", .fresh⟩, .fresh 102), (⟨"s", .fresh⟩, .fresh 103), (⟨"TPM_EK_Seed", .msg⟩, .fresh 1), (⟨"f", .msg⟩, .fresh 46)]
def i35 : transition.Input := ⟨.rule ⟨14, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs35, [101, 97])⟩
def s35 : ExecTrace := runStep transition s34 i35

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig TPM_DAA_JoinCertify_with_fix_noBSN.TPM_INIT.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig TPM_DAA_JoinCertify_with_fix_noBSN.Host_Init.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig TPM_DAA_JoinCertify_with_fix_noBSN.TPM_INIT.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig TPM_DAA_JoinCertify_with_fix_noBSN.Host_Init.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig TPM_DAA_JoinCertify_with_fix_noBSN.Issuer_Init.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig TPM_DAA_JoinCertify_with_fix_noBSN.Platform_Setup.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig TPM_DAA_JoinCertify_with_fix_noBSN.ChanOut_S.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig TPM_DAA_JoinCertify_with_fix_noBSN.ChanIn_S.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig TPM_DAA_JoinCertify_with_fix_noBSN.TPM2_CreatePrimary.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig TPM_DAA_JoinCertify_with_fix_noBSN.ChanOut_S.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig TPM_DAA_JoinCertify_with_fix_noBSN.ChanIn_S.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig TPM_DAA_JoinCertify_with_fix_noBSN.Host_Store_EK.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig TPM_DAA_JoinCertify_with_fix_noBSN.ChanOut_S.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig TPM_DAA_JoinCertify_with_fix_noBSN.ChanIn_S.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig TPM_DAA_JoinCertify_with_fix_noBSN.TPM2_Create.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig TPM_DAA_JoinCertify_with_fix_noBSN.ChanOut_S.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig TPM_DAA_JoinCertify_with_fix_noBSN.Platform_Setup.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (TamarinDyLean.Replay.wf sig TPM_DAA_JoinCertify_with_fix_noBSN.ChanOut_S.deep bs18 (by native_decide) (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (TamarinDyLean.Replay.wf sig TPM_DAA_JoinCertify_with_fix_noBSN.ChanIn_S.deep bs19 (by native_decide) (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (TamarinDyLean.Replay.wf sig TPM_DAA_JoinCertify_with_fix_noBSN.TPM2_CreatePrimary.deep bs20 (by native_decide) (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (TamarinDyLean.Replay.wf sig TPM_DAA_JoinCertify_with_fix_noBSN.ChanOut_S.deep bs21 (by native_decide) (by native_decide))
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (TamarinDyLean.Replay.wf sig TPM_DAA_JoinCertify_with_fix_noBSN.ChanIn_S.deep bs22 (by native_decide) (by native_decide))
theorem r23 : s23.Reachable transition := reachable_step r22 i23 (TamarinDyLean.Replay.wf sig TPM_DAA_JoinCertify_with_fix_noBSN.Host_Store_EK.deep bs23 (by native_decide) (by native_decide))
theorem r24 : s24.Reachable transition := reachable_step r23 i24 (TamarinDyLean.Replay.wf sig TPM_DAA_JoinCertify_with_fix_noBSN.ChanOut_S.deep bs24 (by native_decide) (by native_decide))
theorem r25 : s25.Reachable transition := reachable_step r24 i25 (TamarinDyLean.Replay.wf sig TPM_DAA_JoinCertify_with_fix_noBSN.ChanIn_S.deep bs25 (by native_decide) (by native_decide))
theorem r26 : s26.Reachable transition := reachable_step r25 i26 (TamarinDyLean.Replay.wf sig TPM_DAA_JoinCertify_with_fix_noBSN.TPM2_Create.deep bs26 (by native_decide) (by native_decide))
theorem r27 : s27.Reachable transition := reachable_step r26 i27 (TamarinDyLean.Replay.wf sig TPM_DAA_JoinCertify_with_fix_noBSN.ChanOut_S.deep bs27 (by native_decide) (by native_decide))
theorem r28 : s28.Reachable transition := reachable_step r27 i28 (TamarinDyLean.Replay.wf sig TPM_DAA_JoinCertify_with_fix_noBSN.ChanIn_S.deep bs28 (by native_decide) (by native_decide))
theorem r29 : s29.Reachable transition := reachable_step r28 i29 (TamarinDyLean.Replay.wf sig TPM_DAA_JoinCertify_with_fix_noBSN.Host_Store_DAA_Key.deep bs29 (by native_decide) (by native_decide))
theorem r30 : s30.Reachable transition := reachable_step r29 i30 (Deriv.sound sig s29 (.app "pair" [.app "fst" [.sent 86], .app "pair" [.app "pair" [.pub "DAA_public_data", .app "snd" [.app "fst" [.app "snd" [.sent 86]]]], .pub "join_Issuer_1"]]) _ (by native_decide))
theorem r31 : s31.Reachable transition := reachable_step r30 i31 (TamarinDyLean.Replay.wf sig TPM_DAA_JoinCertify_with_fix_noBSN.Issuer_Check_EK_Send_Challenge.deep bs31 (by native_decide) (by native_decide))
theorem r32 : s32.Reachable transition := reachable_step r31 i32 (TamarinDyLean.Replay.wf sig TPM_DAA_JoinCertify_with_fix_noBSN.ChanIn_S.deep bs32 (by native_decide) (by native_decide))
theorem r33 : s33.Reachable transition := reachable_step r32 i33 (TamarinDyLean.Replay.wf sig TPM_DAA_JoinCertify_with_fix_noBSN.Host_Store_DAA_Key.deep bs33 (by native_decide) (by native_decide))
theorem r34 : s34.Reachable transition := reachable_step r33 i34 (Deriv.sound sig s33 (.app "pair" [.app "fst" [.sent 99], .app "pair" [.app "pair" [.pub "DAA_public_data", .app "snd" [.app "fst" [.app "snd" [.sent 99]]]], .pub "join_Issuer_1"]]) _ (by native_decide))
theorem r35 : s35.Reachable transition := reachable_step r34 i35 (TamarinDyLean.Replay.wf sig TPM_DAA_JoinCertify_with_fix_noBSN.Issuer_Check_EK_Send_Challenge.deep bs35 (by native_decide) (by native_decide))

theorem reachable : s35.Reachable transition := r35

theorem linear : Linear TamarinDyLean.DFact s35 := linear_of_nodup s35 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s35).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s35 TPM_DAA_JoinCertify_with_fix_noBSN.auto_verify_multiple_pkes.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s35))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s35 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : TPM_DAA_JoinCertify_with_fix_noBSN.auto_verify_multiple_pkes := (semantics_iff TPM_DAA_JoinCertify_with_fix_noBSN.auto_verify_multiple_pkes.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s35, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s35) (by native_decide)⟩
end TPM_DAA_JoinCertify_with_fix_noBSN.Replay
