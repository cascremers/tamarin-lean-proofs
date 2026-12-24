import Distribution.examples.asiaccs20_eccDAA.SIGN.TPM_DAA_JoinSign_withFix_BSN.Theory
import Distribution.examples.asiaccs20_eccDAA.SIGN.TPM_DAA_JoinSign_withFix_BSN.DaaSignBsnCorrectnessWithVerifyProofs

namespace TPM_DAA_JoinSign_withFix_BSN.Replay.Signing.DifferentCredentialsDifferentBasename
open DY Tamarin

/-- Host_Randomise_Credentials in the honest transcript. -/
def bs79 : TamarinDyLean.Replay.Bindings :=
  [(⟨"PS", .pub⟩, .pub "$PS"),
   (⟨"AS", .pub⟩, .pub "$AS"),
   (⟨"TPM_EK_Seed", .fresh⟩, .fresh 10),
   (⟨"A", .msg⟩, .app "multp" [.fresh 123, .pub "P1"]),
   (⟨"B", .msg⟩, TamarinDyLean.Replay.ground bs54 ⟨"B", .msg⟩),
   (⟨"C", .msg⟩, TamarinDyLean.Replay.ground bs54 ⟨"C", .msg⟩),
   (⟨"D", .msg⟩, TamarinDyLean.Replay.ground bs54 ⟨"D", .msg⟩),
   (⟨"l", .fresh⟩, .fresh 210)]
def i79 : transition.Input := ⟨.rule ⟨29, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs79, [145])⟩
def s79 : ExecTrace := runStep transition s78 i79
theorem r79 : s79.Reachable transition := reachable_step r78 i79
  (TamarinDyLean.Replay.wf sig Host_Randomise_Credentials.deep bs79 (by decide +kernel) (by native_decide))

/-- Generate_Basename in the honest transcript. -/
def bs80 : TamarinDyLean.Replay.Bindings :=
  [(⟨"PS", .pub⟩, .pub "$PS"),
   (⟨"AS", .pub⟩, .pub "$AS"),
   (⟨"TPM_EK_Seed", .fresh⟩, .fresh 10),
   (⟨"BaseName", .fresh⟩, .fresh 213)]
def i80 : transition.Input := ⟨.rule ⟨30, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs80, [146])⟩
def s80 : ExecTrace := runStep transition s79 i80
theorem r80 : s80.Reachable transition := reachable_step r79 i80
  (TamarinDyLean.Replay.wf sig Generate_Basename.deep bs80 (by decide +kernel) (by native_decide))

/-- Host_Basename in the honest transcript. -/
def bs81 : TamarinDyLean.Replay.Bindings :=
  [(⟨"PS", .pub⟩, .pub "$PS"),
   (⟨"AS", .pub⟩, .pub "$AS"),
   (⟨"TPM_EK_Seed", .fresh⟩, .fresh 10),
   (⟨"R", .msg⟩, .app "multp" [.fresh 210, .app "multp" [.fresh 123, .pub "P1"]]),
   (⟨"S", .msg⟩, .app "multp" [.fresh 210, TamarinDyLean.Replay.ground bs54 ⟨"B", .msg⟩]),
   (⟨"T", .msg⟩, .app "multp" [.fresh 210, TamarinDyLean.Replay.ground bs54 ⟨"C", .msg⟩]),
   (⟨"W", .msg⟩, .app "multp" [.fresh 210, TamarinDyLean.Replay.ground bs54 ⟨"D", .msg⟩]),
   (⟨"bsn", .msg⟩, .app "BSN" [.fresh 213])]
def i81 : transition.Input := ⟨.rule ⟨31, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs81, [212, 215])⟩
def s81 : ExecTrace := runStep transition s80 i81
theorem r81 : s81.Reachable transition := reachable_step r80 i81
  (TamarinDyLean.Replay.wf sig Host_Basename.deep bs81 (by decide +kernel) (by native_decide))

/-- Host_Process_Credentials in the honest transcript. -/
def bs82 : TamarinDyLean.Replay.Bindings :=
  [(⟨"PS", .pub⟩, .pub "$PS"),
   (⟨"AS", .pub⟩, .pub "$AS"),
   (⟨"TPM_EK_Seed", .fresh⟩, .fresh 10),
   (⟨"l", .fresh⟩, .fresh 210),
   (⟨"r", .msg⟩, .fresh 123),
   (⟨"y", .msg⟩, .fresh 1),
   (⟨"x", .msg⟩, .fresh 0),
   (⟨"Q", .msg⟩, .app "multp" [.fresh 38, .pub "P1"]),
   (⟨"basename", .msg⟩, .fresh 213)]
def i82 : transition.Input := ⟨.rule ⟨32, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs82, [217])⟩
def s82 : ExecTrace := runStep transition s81 i82
theorem r82 : s82.Reachable transition := reachable_step r81 i82
  (TamarinDyLean.Replay.wf sig Host_Process_Credentials.deep bs82 (by decide +kernel) (by native_decide))

/-- ChanOut_S in the honest transcript. -/
def bs83 : TamarinDyLean.Replay.Bindings :=
  [(⟨"A", .pub⟩, .pub "$AS"),
   (⟨"B", .pub⟩, .pub "$PS"),
   (⟨"x", .msg⟩, .app "pair" [.app "F1" [.app "BSN" [.fresh 213]], .app "pair" [.app "F2" [.app "BSN" [.fresh 213]], .app "pair" [TamarinDyLean.Replay.ground bs81 ⟨"S", .msg⟩, .pub "TPM2_Commit_rand"]]])]
def i83 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs83, [219, 17])⟩
def s83 : ExecTrace := runStep transition s82 i83
theorem r83 : s83.Reachable transition := reachable_step r82 i83
  (TamarinDyLean.Replay.wf sig ChanOut_S.deep bs83 (by decide +kernel) (by native_decide))

/-- ChanIn_S in the honest transcript. -/
def bs84 : TamarinDyLean.Replay.Bindings :=
  [(⟨"A", .pub⟩, .pub "$AS"),
   (⟨"B", .pub⟩, .pub "$PS"),
   (⟨"x", .msg⟩, TamarinDyLean.Replay.ground bs83 ⟨"x", .msg⟩)]
def i84 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs84, [223])⟩
def s84 : ExecTrace := runStep transition s83 i84
theorem r84 : s84.Reachable transition := reachable_step r83 i84
  (TamarinDyLean.Replay.wf sig ChanIn_S.deep bs84 (by decide +kernel) (by native_decide))

/-- TPM2_Commit_2 in the honest transcript. -/
def bs85 : TamarinDyLean.Replay.Bindings :=
  [(⟨"AS", .pub⟩, .pub "$AS"),
   (⟨"PS", .pub⟩, .pub "$PS"),
   (⟨"bsn", .msg⟩, .app "BSN" [.fresh 213]),
   (⟨"S", .msg⟩, TamarinDyLean.Replay.ground bs81 ⟨"S", .msg⟩),
   (⟨"TPM_EK_Seed", .fresh⟩, .fresh 10),
   (⟨"f", .fresh⟩, .fresh 38),
   (⟨"cv1", .fresh⟩, .fresh 226),
   (⟨"r_cv1", .fresh⟩, .fresh 227)]
def i85 : transition.Input := ⟨.rule ⟨34, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs85, [225, 41])⟩
def s85 : ExecTrace := runStep transition s84 i85
theorem r85 : s85.Reachable transition := reachable_step r84 i85
  (TamarinDyLean.Replay.wf sig TPM2_Commit_2.deep bs85 (by decide +kernel) (by native_decide))

/-- ChanOut_S in the honest transcript. -/
def bs86 : TamarinDyLean.Replay.Bindings :=
  [(⟨"A", .pub⟩, .pub "$PS"),
   (⟨"B", .pub⟩, .pub "$AS"),
   (⟨"x", .msg⟩, .app "pair" [.app "multp" [.fresh 38, .app "PointG1" [.app "H_p" [.app "F1" [.app "BSN" [.fresh 213]]], .app "F2" [.app "BSN" [.fresh 213]]]], .app "pair" [.app "L_J" [.fresh 227, .app "PointG1" [.app "H_p" [.app "F1" [.app "BSN" [.fresh 213]]], .app "F2" [.app "BSN" [.fresh 213]]]], .app "pair" [.app "E_S" [.fresh 227, TamarinDyLean.Replay.ground bs81 ⟨"S", .msg⟩], .app "pair" [.app "Nonce" [.fresh 226], .pub "ret_TPM2_Commit_rand"]]]])]
def i86 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs86, [229, 18])⟩
def s86 : ExecTrace := runStep transition s85 i86
theorem r86 : s86.Reachable transition := reachable_step r85 i86
  (TamarinDyLean.Replay.wf sig ChanOut_S.deep bs86 (by decide +kernel) (by native_decide))

/-- ChanIn_S in the honest transcript. -/
def bs87 : TamarinDyLean.Replay.Bindings :=
  [(⟨"A", .pub⟩, .pub "$PS"),
   (⟨"B", .pub⟩, .pub "$AS"),
   (⟨"x", .msg⟩, TamarinDyLean.Replay.ground bs86 ⟨"x", .msg⟩)]
def i87 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs87, [232])⟩
def s87 : ExecTrace := runStep transition s86 i87
theorem r87 : s87.Reachable transition := reachable_step r86 i87
  (TamarinDyLean.Replay.wf sig ChanIn_S.deep bs87 (by decide +kernel) (by native_decide))

/-- Host_Generate_Message_for_Signing in the honest transcript. -/
def bs88 : TamarinDyLean.Replay.Bindings :=
  [(⟨"PS", .pub⟩, .pub "$PS"),
   (⟨"AS", .pub⟩, .pub "$AS"),
   (⟨"K", .msg⟩, .app "multp" [.fresh 38, .app "PointG1" [.app "H_p" [.app "F1" [.app "BSN" [.fresh 213]]], .app "F2" [.app "BSN" [.fresh 213]]]]),
   (⟨"L", .msg⟩, .app "L_J" [.fresh 227, .app "PointG1" [.app "H_p" [.app "F1" [.app "BSN" [.fresh 213]]], .app "F2" [.app "BSN" [.fresh 213]]]]),
   (⟨"E", .msg⟩, .app "E_S" [.fresh 227, TamarinDyLean.Replay.ground bs81 ⟨"S", .msg⟩]),
   (⟨"cv1", .msg⟩, .fresh 226),
   (⟨"m", .fresh⟩, .fresh 235),
   (⟨"TPM_EK_Seed", .fresh⟩, .fresh 10),
   (⟨"basename", .msg⟩, .fresh 213),
   (⟨"sl", .msg⟩, .fresh 210),
   (⟨"r", .msg⟩, .fresh 123),
   (⟨"y", .msg⟩, .fresh 1),
   (⟨"x", .msg⟩, .fresh 0),
   (⟨"Q", .msg⟩, .app "multp" [.fresh 38, .pub "P1"]),
   (⟨"J", .msg⟩, .app "PointG1" [.app "H_p" [.app "F1" [.app "BSN" [.fresh 213]]], .app "F2" [.app "BSN" [.fresh 213]]])]
def i88 : transition.Input := ⟨.rule ⟨35, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs88, [234, 220])⟩
def s88 : ExecTrace := runStep transition s87 i88
theorem r88 : s88.Reachable transition := reachable_step r87 i88
  (TamarinDyLean.Replay.wf sig Host_Generate_Message_for_Signing.deep bs88 (by decide +kernel) (by native_decide))

/-- ChanOut_S in the honest transcript. -/
def bs89 : TamarinDyLean.Replay.Bindings :=
  [(⟨"A", .pub⟩, .pub "$AS"),
   (⟨"B", .pub⟩, .pub "$PS"),
   (⟨"x", .msg⟩, .app "pair" [.app "pk" [.app "KDF_EK" [.fresh 10]], .app "pair" [.app "H_k_9" [.app "Message" [.fresh 235], TamarinDyLean.Replay.ground bs81 ⟨"R", .msg⟩, TamarinDyLean.Replay.ground bs81 ⟨"S", .msg⟩, TamarinDyLean.Replay.ground bs81 ⟨"T", .msg⟩, TamarinDyLean.Replay.ground bs81 ⟨"W", .msg⟩, TamarinDyLean.Replay.ground bs88 ⟨"J", .msg⟩, TamarinDyLean.Replay.ground bs88 ⟨"K", .msg⟩, TamarinDyLean.Replay.ground bs88 ⟨"L", .msg⟩, TamarinDyLean.Replay.ground bs88 ⟨"E", .msg⟩], .app "pair" [.app "Nonce" [.fresh 226], .pub "TPM2_Hash_2"]]])]
def i89 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs89, [237, 17])⟩
def s89 : ExecTrace := runStep transition s88 i89
theorem r89 : s89.Reachable transition := reachable_step r88 i89
  (TamarinDyLean.Replay.wf sig ChanOut_S.deep bs89 (by decide +kernel) (by native_decide))

/-- ChanIn_S in the honest transcript. -/
def bs90 : TamarinDyLean.Replay.Bindings :=
  [(⟨"A", .pub⟩, .pub "$AS"),
   (⟨"B", .pub⟩, .pub "$PS"),
   (⟨"x", .msg⟩, TamarinDyLean.Replay.ground bs89 ⟨"x", .msg⟩)]
def i90 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs90, [241])⟩
def s90 : ExecTrace := runStep transition s89 i90
theorem r90 : s90.Reachable transition := reachable_step r89 i90
  (TamarinDyLean.Replay.wf sig ChanIn_S.deep bs90 (by decide +kernel) (by native_decide))

/-- TPM2_Hash_2 in the honest transcript. -/
def bs91 : TamarinDyLean.Replay.Bindings :=
  [(⟨"AS", .pub⟩, .pub "$AS"),
   (⟨"PS", .pub⟩, .pub "$PS"),
   (⟨"TPM_EK_Seed", .fresh⟩, .fresh 10),
   (⟨"msg", .msg⟩, .app "Message" [.fresh 235]),
   (⟨"R", .msg⟩, TamarinDyLean.Replay.ground bs81 ⟨"R", .msg⟩),
   (⟨"S", .msg⟩, TamarinDyLean.Replay.ground bs81 ⟨"S", .msg⟩),
   (⟨"T", .msg⟩, TamarinDyLean.Replay.ground bs81 ⟨"T", .msg⟩),
   (⟨"W", .msg⟩, TamarinDyLean.Replay.ground bs81 ⟨"W", .msg⟩),
   (⟨"J", .msg⟩, TamarinDyLean.Replay.ground bs88 ⟨"J", .msg⟩),
   (⟨"K", .msg⟩, TamarinDyLean.Replay.ground bs88 ⟨"K", .msg⟩),
   (⟨"L", .msg⟩, TamarinDyLean.Replay.ground bs88 ⟨"L", .msg⟩),
   (⟨"E", .msg⟩, TamarinDyLean.Replay.ground bs88 ⟨"E", .msg⟩),
   (⟨"cv1val_in", .msg⟩, .app "Nonce" [.fresh 226]),
   (⟨"c_tkt", .fresh⟩, .fresh 244),
   (⟨"cv1val", .msg⟩, .app "Nonce" [.fresh 226]),
   (⟨"r_cv1", .fresh⟩, .fresh 227)]
def i91 : transition.Input := ⟨.rule ⟨36, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs91, [243, 230])⟩
def s91 : ExecTrace := runStep transition s90 i91
theorem r91 : s91.Reachable transition := reachable_step r90 i91
  (TamarinDyLean.Replay.wf sig TPM2_Hash_2.deep bs91 (by decide +kernel) (by native_decide))

/-- ChanOut_S in the honest transcript. -/
def bs92 : TamarinDyLean.Replay.Bindings :=
  [(⟨"A", .pub⟩, .pub "$PS"),
   (⟨"B", .pub⟩, .pub "$AS"),
   (⟨"x", .msg⟩, .app "pair" [.app "H_k_1" [.app "H_k_9" [.app "Message" [.fresh 235], TamarinDyLean.Replay.ground bs81 ⟨"R", .msg⟩, TamarinDyLean.Replay.ground bs81 ⟨"S", .msg⟩, TamarinDyLean.Replay.ground bs81 ⟨"T", .msg⟩, TamarinDyLean.Replay.ground bs81 ⟨"W", .msg⟩, TamarinDyLean.Replay.ground bs88 ⟨"J", .msg⟩, TamarinDyLean.Replay.ground bs88 ⟨"K", .msg⟩, TamarinDyLean.Replay.ground bs88 ⟨"L", .msg⟩, TamarinDyLean.Replay.ground bs88 ⟨"E", .msg⟩]], .app "pair" [.app "Nonce" [.fresh 244], .pub "ret_TPM2_Hash_2"]])]
def i92 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs92, [246, 18])⟩
def s92 : ExecTrace := runStep transition s91 i92
theorem r92 : s92.Reachable transition := reachable_step r91 i92
  (TamarinDyLean.Replay.wf sig ChanOut_S.deep bs92 (by decide +kernel) (by native_decide))

/-- ChanIn_S in the honest transcript. -/
def bs93 : TamarinDyLean.Replay.Bindings :=
  [(⟨"A", .pub⟩, .pub "$PS"),
   (⟨"B", .pub⟩, .pub "$AS"),
   (⟨"x", .msg⟩, TamarinDyLean.Replay.ground bs92 ⟨"x", .msg⟩)]
def i93 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs93, [249])⟩
def s93 : ExecTrace := runStep transition s92 i93
theorem r93 : s93.Reachable transition := reachable_step r92 i93
  (TamarinDyLean.Replay.wf sig ChanIn_S.deep bs93 (by decide +kernel) (by native_decide))

/-- Host_Receive_C_TPM_TKT in the honest transcript. -/
def bs94 : TamarinDyLean.Replay.Bindings :=
  [(⟨"PS", .pub⟩, .pub "$PS"),
   (⟨"AS", .pub⟩, .pub "$AS"),
   (⟨"c_tpm", .msg⟩, .app "H_k_1" [.app "H_k_9" [.app "Message" [.fresh 235], TamarinDyLean.Replay.ground bs81 ⟨"R", .msg⟩, TamarinDyLean.Replay.ground bs81 ⟨"S", .msg⟩, TamarinDyLean.Replay.ground bs81 ⟨"T", .msg⟩, TamarinDyLean.Replay.ground bs81 ⟨"W", .msg⟩, TamarinDyLean.Replay.ground bs88 ⟨"J", .msg⟩, TamarinDyLean.Replay.ground bs88 ⟨"K", .msg⟩, TamarinDyLean.Replay.ground bs88 ⟨"L", .msg⟩, TamarinDyLean.Replay.ground bs88 ⟨"E", .msg⟩]]),
   (⟨"c_tkt", .msg⟩, .fresh 244),
   (⟨"TPM_EK_Seed", .fresh⟩, .fresh 10),
   (⟨"c", .msg⟩, .app "H_k_9" [.app "Message" [.fresh 235], TamarinDyLean.Replay.ground bs81 ⟨"R", .msg⟩, TamarinDyLean.Replay.ground bs81 ⟨"S", .msg⟩, TamarinDyLean.Replay.ground bs81 ⟨"T", .msg⟩, TamarinDyLean.Replay.ground bs81 ⟨"W", .msg⟩, TamarinDyLean.Replay.ground bs88 ⟨"J", .msg⟩, TamarinDyLean.Replay.ground bs88 ⟨"K", .msg⟩, TamarinDyLean.Replay.ground bs88 ⟨"L", .msg⟩, TamarinDyLean.Replay.ground bs88 ⟨"E", .msg⟩]),
   (⟨"cv1", .msg⟩, .app "Nonce" [.fresh 226])]
def i94 : transition.Input := ⟨.rule ⟨37, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs94, [251, 238])⟩
def s94 : ExecTrace := runStep transition s93 i94
theorem r94 : s94.Reachable transition := reachable_step r93 i94
  (TamarinDyLean.Replay.wf sig Host_Receive_C_TPM_TKT.deep bs94 (by decide +kernel) (by native_decide))

/-- ChanOut_S in the honest transcript. -/
def bs95 : TamarinDyLean.Replay.Bindings :=
  [(⟨"A", .pub⟩, .pub "$AS"),
   (⟨"B", .pub⟩, .pub "$PS"),
   (⟨"x", .msg⟩, .app "pair" [TamarinDyLean.Replay.ground bs94 ⟨"c_tpm", .msg⟩, .app "pair" [.app "Nonce" [.fresh 244], .pub "TPM2_Sign_2"]])]
def i95 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs95, [253, 17])⟩
def s95 : ExecTrace := runStep transition s94 i95
theorem r95 : s95.Reachable transition := reachable_step r94 i95
  (TamarinDyLean.Replay.wf sig ChanOut_S.deep bs95 (by decide +kernel) (by native_decide))

/-- ChanIn_S in the honest transcript. -/
def bs96 : TamarinDyLean.Replay.Bindings :=
  [(⟨"A", .pub⟩, .pub "$AS"),
   (⟨"B", .pub⟩, .pub "$PS"),
   (⟨"x", .msg⟩, TamarinDyLean.Replay.ground bs95 ⟨"x", .msg⟩)]
def i96 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs96, [256])⟩
def s96 : ExecTrace := runStep transition s95 i96
theorem r96 : s96.Reachable transition := reachable_step r95 i96
  (TamarinDyLean.Replay.wf sig ChanIn_S.deep bs96 (by decide +kernel) (by native_decide))

/-- TPM2_Sign_2 in the honest transcript. -/
def bs97 : TamarinDyLean.Replay.Bindings :=
  [(⟨"AS", .pub⟩, .pub "$AS"),
   (⟨"PS", .pub⟩, .pub "$PS"),
   (⟨"c_tpm", .msg⟩, TamarinDyLean.Replay.ground bs94 ⟨"c_tpm", .msg⟩),
   (⟨"c_ticket_in", .msg⟩, .app "Nonce" [.fresh 244]),
   (⟨"TPM_EK_Seed", .fresh⟩, .fresh 10),
   (⟨"f", .fresh⟩, .fresh 38),
   (⟨"c_ticket", .msg⟩, .app "Nonce" [.fresh 244]),
   (⟨"r_cv1", .fresh⟩, .fresh 227),
   (⟨"rnd_n_M", .fresh⟩, .fresh 259)]
def i97 : transition.Input := ⟨.rule ⟨38, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs97, [258, 41, 247])⟩
def s97 : ExecTrace := runStep transition s96 i97
theorem r97 : s97.Reachable transition := reachable_step r96 i97
  (TamarinDyLean.Replay.wf sig TPM2_Sign_2.deep bs97 (by decide +kernel) (by native_decide))

/-- ChanOut_S in the honest transcript. -/
def bs98 : TamarinDyLean.Replay.Bindings :=
  [(⟨"A", .pub⟩, .pub "$PS"),
   (⟨"B", .pub⟩, .pub "$AS"),
   (⟨"x", .msg⟩, .app "pair" [.app "Nonce" [.fresh 259], .app "pair" [.app "plus" [.fresh 227, .app "multp" [.app "H_n_2" [.app "Nonce" [.fresh 259], TamarinDyLean.Replay.ground bs94 ⟨"c_tpm", .msg⟩], .fresh 38]], .pub "ret_TPM2_Sign_2"]])]
def i98 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs98, [261, 18])⟩
def s98 : ExecTrace := runStep transition s97 i98
theorem r98 : s98.Reachable transition := reachable_step r97 i98
  (TamarinDyLean.Replay.wf sig ChanOut_S.deep bs98 (by decide +kernel) (by native_decide))

/-- ChanIn_S in the honest transcript. -/
def bs99 : TamarinDyLean.Replay.Bindings :=
  [(⟨"A", .pub⟩, .pub "$PS"),
   (⟨"B", .pub⟩, .pub "$AS"),
   (⟨"x", .msg⟩, TamarinDyLean.Replay.ground bs98 ⟨"x", .msg⟩)]
def i99 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs99, [263])⟩
def s99 : ExecTrace := runStep transition s98 i99
theorem r99 : s99.Reachable transition := reachable_step r98 i99
  (TamarinDyLean.Replay.wf sig ChanIn_S.deep bs99 (by decide +kernel) (by native_decide))

/-- Host_Receive_Signature_C_TPM in the honest transcript. -/
def bs100 : TamarinDyLean.Replay.Bindings :=
  [(⟨"PS", .pub⟩, .pub "$PS"),
   (⟨"AS", .pub⟩, .pub "$AS"),
   (⟨"rnd_n_M", .fresh⟩, .fresh 259),
   (⟨"r_cv1", .msg⟩, .fresh 227),
   (⟨"h2", .msg⟩, .app "H_n_2" [.app "Nonce" [.fresh 259], TamarinDyLean.Replay.ground bs94 ⟨"c_tpm", .msg⟩]),
   (⟨"f", .msg⟩, .fresh 38),
   (⟨"TPM_EK_Seed", .fresh⟩, .fresh 10),
   (⟨"c_tpm", .msg⟩, TamarinDyLean.Replay.ground bs94 ⟨"c_tpm", .msg⟩),
   (⟨"m", .msg⟩, .fresh 235),
   (⟨"basename", .msg⟩, .fresh 213),
   (⟨"sl", .msg⟩, .fresh 210),
   (⟨"A", .msg⟩, .app "multp" [.fresh 123, .pub "P1"]),
   (⟨"B", .msg⟩, TamarinDyLean.Replay.ground bs54 ⟨"B", .msg⟩),
   (⟨"C", .msg⟩, TamarinDyLean.Replay.ground bs54 ⟨"C", .msg⟩),
   (⟨"D", .msg⟩, TamarinDyLean.Replay.ground bs54 ⟨"D", .msg⟩),
   (⟨"S", .msg⟩, TamarinDyLean.Replay.ground bs81 ⟨"S", .msg⟩)]
def i100 : transition.Input := ⟨.rule ⟨39, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs100, [265, 254, 239])⟩
def s100 : ExecTrace := runStep transition s99 i100
theorem r100 : s100.Reachable transition := reachable_step r99 i100
  (TamarinDyLean.Replay.wf sig Host_Receive_Signature_C_TPM.deep bs100 (by decide +kernel) (by native_decide))

theorem oracle_correctness_two_sigs_different_credentials_different_bsn_proof : oracle_correctness_two_sigs_different_credentials_different_bsn := by
  apply (semantics_iff oracle_correctness_two_sigs_different_credentials_different_bsn.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2
  exact ⟨s100, r100, linear_of_nodup s100 (by native_decide),
    TamarinDyLean.Replay.restrictions _ _ (by native_decide),
    TamarinDyLean.ev_true (actionAt_iff s100) (by native_decide)⟩

end TPM_DAA_JoinSign_withFix_BSN.Replay.Signing.DifferentCredentialsDifferentBasename
