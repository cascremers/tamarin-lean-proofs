import Distribution.examples.asiaccs20_eccDAA.SIGN.TPM_DAA_JoinSign_withFix_noBSN.ReplayModel
import Distribution.examples.asiaccs20_eccDAA.SIGN.TPM_DAA_JoinSign_withFix_noBSN.Replay.oracle_correctness_join_only

namespace TPM_DAA_JoinSign_withFix_NoBSN.Replay.Signing
open DY Tamarin

/-- Host_Randomise_Credentials in the honest transcript. -/
def bs55 : TamarinDyLean.Replay.Bindings :=
  [(⟨"PS", .pub⟩, .pub "$PS"),
   (⟨"AS", .pub⟩, .pub "$AS"),
   (⟨"TPM_EK_Seed", .fresh⟩, .fresh 10),
   (⟨"A", .msg⟩, .app "multp" [.fresh 123, .pub "P1"]),
   (⟨"B", .msg⟩, TamarinDyLean.Replay.ground bs54 ⟨"B", .msg⟩),
   (⟨"C", .msg⟩, TamarinDyLean.Replay.ground bs54 ⟨"C", .msg⟩),
   (⟨"D", .msg⟩, TamarinDyLean.Replay.ground bs54 ⟨"D", .msg⟩),
   (⟨"l", .fresh⟩, .fresh 148)]
def i55 : transition.Input := ⟨.rule ⟨29, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs55, [145])⟩
def s55 : ExecTrace := runStep transition s54 i55
theorem r55 : s55.Reachable transition := reachable_step r54 i55
  (TamarinDyLean.Replay.wf sig Host_Randomise_Credentials.deep bs55 (by decide +kernel) (by native_decide))

/-- Host_Process_Credentials in the honest transcript. -/
def bs56 : TamarinDyLean.Replay.Bindings :=
  [(⟨"PS", .pub⟩, .pub "$PS"),
   (⟨"AS", .pub⟩, .pub "$AS"),
   (⟨"TPM_EK_Seed", .fresh⟩, .fresh 10),
   (⟨"l", .fresh⟩, .fresh 148),
   (⟨"r", .msg⟩, .fresh 123),
   (⟨"y", .msg⟩, .fresh 1),
   (⟨"x", .msg⟩, .fresh 0),
   (⟨"Q", .msg⟩, .app "multp" [.fresh 38, .pub "P1"])]
def i56 : transition.Input := ⟨.rule ⟨30, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs56, [150])⟩
def s56 : ExecTrace := runStep transition s55 i56
theorem r56 : s56.Reachable transition := reachable_step r55 i56
  (TamarinDyLean.Replay.wf sig Host_Process_Credentials.deep bs56 (by decide +kernel) (by native_decide))

/-- ChanOut_S in the honest transcript. -/
def bs57 : TamarinDyLean.Replay.Bindings :=
  [(⟨"A", .pub⟩, .pub "$AS"),
   (⟨"B", .pub⟩, .pub "$PS"),
   (⟨"x", .msg⟩, .app "pair" [.app "BSN" [.pub "bottom"], .app "pair" [.app "BSN" [.pub "bottom"], .app "pair" [.app "multp" [.fresh 148, TamarinDyLean.Replay.ground bs54 ⟨"B", .msg⟩], .pub "TPM2_Commit_rand"]]])]
def i57 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs57, [152, 17])⟩
def s57 : ExecTrace := runStep transition s56 i57
theorem r57 : s57.Reachable transition := reachable_step r56 i57
  (TamarinDyLean.Replay.wf sig ChanOut_S.deep bs57 (by decide +kernel) (by native_decide))

/-- ChanIn_S in the honest transcript. -/
def bs58 : TamarinDyLean.Replay.Bindings :=
  [(⟨"A", .pub⟩, .pub "$AS"),
   (⟨"B", .pub⟩, .pub "$PS"),
   (⟨"x", .msg⟩, TamarinDyLean.Replay.ground bs57 ⟨"x", .msg⟩)]
def i58 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs58, [156])⟩
def s58 : ExecTrace := runStep transition s57 i58
theorem r58 : s58.Reachable transition := reachable_step r57 i58
  (TamarinDyLean.Replay.wf sig ChanIn_S.deep bs58 (by decide +kernel) (by native_decide))

/-- TPM2_Commit_2 in the honest transcript. -/
def bs59 : TamarinDyLean.Replay.Bindings :=
  [(⟨"AS", .pub⟩, .pub "$AS"),
   (⟨"PS", .pub⟩, .pub "$PS"),
   (⟨"s_2_bar", .msg⟩, .app "BSN" [.pub "bottom"]),
   (⟨"y_2", .msg⟩, .app "BSN" [.pub "bottom"]),
   (⟨"S", .msg⟩, .app "multp" [.fresh 148, TamarinDyLean.Replay.ground bs54 ⟨"B", .msg⟩]),
   (⟨"TPM_EK_Seed", .fresh⟩, .fresh 10),
   (⟨"f", .fresh⟩, .fresh 38),
   (⟨"cv1", .fresh⟩, .fresh 159),
   (⟨"r_cv1", .fresh⟩, .fresh 160)]
def i59 : transition.Input := ⟨.rule ⟨32, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs59, [158, 41])⟩
def s59 : ExecTrace := runStep transition s58 i59
theorem r59 : s59.Reachable transition := reachable_step r58 i59
  (TamarinDyLean.Replay.wf sig TPM2_Commit_2.deep bs59 (by decide +kernel) (by native_decide))

/-- ChanOut_S in the honest transcript. -/
def bs60 : TamarinDyLean.Replay.Bindings :=
  [(⟨"A", .pub⟩, .pub "$PS"),
   (⟨"B", .pub⟩, .pub "$AS"),
   (⟨"x", .msg⟩, .app "pair" [.app "E_S" [.fresh 160, TamarinDyLean.Replay.ground bs59 ⟨"S", .msg⟩], .app "pair" [.app "Nonce" [.fresh 159], .pub "ret_TPM2_Commit_rand"]])]
def i60 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs60, [162, 18])⟩
def s60 : ExecTrace := runStep transition s59 i60
theorem r60 : s60.Reachable transition := reachable_step r59 i60
  (TamarinDyLean.Replay.wf sig ChanOut_S.deep bs60 (by decide +kernel) (by native_decide))

/-- ChanIn_S in the honest transcript. -/
def bs61 : TamarinDyLean.Replay.Bindings :=
  [(⟨"A", .pub⟩, .pub "$PS"),
   (⟨"B", .pub⟩, .pub "$AS"),
   (⟨"x", .msg⟩, TamarinDyLean.Replay.ground bs60 ⟨"x", .msg⟩)]
def i61 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs61, [165])⟩
def s61 : ExecTrace := runStep transition s60 i61
theorem r61 : s61.Reachable transition := reachable_step r60 i61
  (TamarinDyLean.Replay.wf sig ChanIn_S.deep bs61 (by decide +kernel) (by native_decide))

/-- Host_Generate_Message_for_Signing in the honest transcript. -/
def bs62 : TamarinDyLean.Replay.Bindings :=
  [(⟨"PS", .pub⟩, .pub "$PS"),
   (⟨"AS", .pub⟩, .pub "$AS"),
   (⟨"E", .msg⟩, .app "E_S" [.fresh 160, TamarinDyLean.Replay.ground bs59 ⟨"S", .msg⟩]),
   (⟨"cv1", .msg⟩, .fresh 159),
   (⟨"m", .fresh⟩, .fresh 168),
   (⟨"TPM_EK_Seed", .fresh⟩, .fresh 10),
   (⟨"basename", .msg⟩, .pub "bottom"),
   (⟨"sl", .msg⟩, .fresh 148),
   (⟨"r", .msg⟩, .fresh 123),
   (⟨"y", .msg⟩, .fresh 1),
   (⟨"x", .msg⟩, .fresh 0),
   (⟨"Q", .msg⟩, .app "multp" [.fresh 38, .pub "P1"])]
def i62 : transition.Input := ⟨.rule ⟨33, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs62, [167, 153])⟩
def s62 : ExecTrace := runStep transition s61 i62
theorem r62 : s62.Reachable transition := reachable_step r61 i62
  (TamarinDyLean.Replay.wf sig Host_Generate_Message_for_Signing.deep bs62 (by decide +kernel) (by native_decide))

/-- ChanOut_S in the honest transcript. -/
def bs63 : TamarinDyLean.Replay.Bindings :=
  [(⟨"A", .pub⟩, .pub "$AS"),
   (⟨"B", .pub⟩, .pub "$PS"),
   (⟨"x", .msg⟩, .app "pair" [.app "pk" [.app "KDF_EK" [.fresh 10]], .app "pair" [.app "H_k_6" [.app "Message" [.fresh 168], .app "multp" [.fresh 148, .app "multp" [.fresh 123, .pub "P1"]], TamarinDyLean.Replay.ground bs59 ⟨"S", .msg⟩, .app "multp" [.fresh 148, TamarinDyLean.Replay.ground bs54 ⟨"C", .msg⟩], .app "multp" [.fresh 148, TamarinDyLean.Replay.ground bs54 ⟨"D", .msg⟩], TamarinDyLean.Replay.ground bs62 ⟨"E", .msg⟩], .app "pair" [.app "Nonce" [.fresh 159], .pub "TPM2_Hash_2"]]])]
def i63 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs63, [170, 17])⟩
def s63 : ExecTrace := runStep transition s62 i63
theorem r63 : s63.Reachable transition := reachable_step r62 i63
  (TamarinDyLean.Replay.wf sig ChanOut_S.deep bs63 (by decide +kernel) (by native_decide))

/-- ChanIn_S in the honest transcript. -/
def bs64 : TamarinDyLean.Replay.Bindings :=
  [(⟨"A", .pub⟩, .pub "$AS"),
   (⟨"B", .pub⟩, .pub "$PS"),
   (⟨"x", .msg⟩, TamarinDyLean.Replay.ground bs63 ⟨"x", .msg⟩)]
def i64 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs64, [174])⟩
def s64 : ExecTrace := runStep transition s63 i64
theorem r64 : s64.Reachable transition := reachable_step r63 i64
  (TamarinDyLean.Replay.wf sig ChanIn_S.deep bs64 (by decide +kernel) (by native_decide))

/-- TPM2_Hash_2 in the honest transcript. -/
def bs65 : TamarinDyLean.Replay.Bindings :=
  [(⟨"AS", .pub⟩, .pub "$AS"),
   (⟨"PS", .pub⟩, .pub "$PS"),
   (⟨"TPM_EK_Seed", .fresh⟩, .fresh 10),
   (⟨"msg", .msg⟩, .app "Message" [.fresh 168]),
   (⟨"R", .msg⟩, .app "multp" [.fresh 148, .app "multp" [.fresh 123, .pub "P1"]]),
   (⟨"S", .msg⟩, TamarinDyLean.Replay.ground bs59 ⟨"S", .msg⟩),
   (⟨"T", .msg⟩, .app "multp" [.fresh 148, TamarinDyLean.Replay.ground bs54 ⟨"C", .msg⟩]),
   (⟨"W", .msg⟩, .app "multp" [.fresh 148, TamarinDyLean.Replay.ground bs54 ⟨"D", .msg⟩]),
   (⟨"E", .msg⟩, TamarinDyLean.Replay.ground bs62 ⟨"E", .msg⟩),
   (⟨"cv1val_in", .msg⟩, .app "Nonce" [.fresh 159]),
   (⟨"c_tkt", .fresh⟩, .fresh 177),
   (⟨"cv1val", .msg⟩, .app "Nonce" [.fresh 159]),
   (⟨"r_cv1", .fresh⟩, .fresh 160)]
def i65 : transition.Input := ⟨.rule ⟨34, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs65, [176, 163])⟩
def s65 : ExecTrace := runStep transition s64 i65
theorem r65 : s65.Reachable transition := reachable_step r64 i65
  (TamarinDyLean.Replay.wf sig TPM2_Hash_2.deep bs65 (by decide +kernel) (by native_decide))

/-- ChanOut_S in the honest transcript. -/
def bs66 : TamarinDyLean.Replay.Bindings :=
  [(⟨"A", .pub⟩, .pub "$PS"),
   (⟨"B", .pub⟩, .pub "$AS"),
   (⟨"x", .msg⟩, .app "pair" [.app "H_k_1" [.app "H_k_6" [.app "Message" [.fresh 168], TamarinDyLean.Replay.ground bs65 ⟨"R", .msg⟩, TamarinDyLean.Replay.ground bs59 ⟨"S", .msg⟩, TamarinDyLean.Replay.ground bs65 ⟨"T", .msg⟩, TamarinDyLean.Replay.ground bs65 ⟨"W", .msg⟩, TamarinDyLean.Replay.ground bs62 ⟨"E", .msg⟩]], .app "pair" [.app "Nonce" [.fresh 177], .pub "ret_TPM2_Hash_2"]])]
def i66 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs66, [179, 18])⟩
def s66 : ExecTrace := runStep transition s65 i66
theorem r66 : s66.Reachable transition := reachable_step r65 i66
  (TamarinDyLean.Replay.wf sig ChanOut_S.deep bs66 (by decide +kernel) (by native_decide))

/-- ChanIn_S in the honest transcript. -/
def bs67 : TamarinDyLean.Replay.Bindings :=
  [(⟨"A", .pub⟩, .pub "$PS"),
   (⟨"B", .pub⟩, .pub "$AS"),
   (⟨"x", .msg⟩, TamarinDyLean.Replay.ground bs66 ⟨"x", .msg⟩)]
def i67 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs67, [182])⟩
def s67 : ExecTrace := runStep transition s66 i67
theorem r67 : s67.Reachable transition := reachable_step r66 i67
  (TamarinDyLean.Replay.wf sig ChanIn_S.deep bs67 (by decide +kernel) (by native_decide))

/-- Host_Receive_C_TPM_TKT in the honest transcript. -/
def bs68 : TamarinDyLean.Replay.Bindings :=
  [(⟨"PS", .pub⟩, .pub "$PS"),
   (⟨"AS", .pub⟩, .pub "$AS"),
   (⟨"c_tpm", .msg⟩, .app "H_k_1" [.app "H_k_6" [.app "Message" [.fresh 168], TamarinDyLean.Replay.ground bs65 ⟨"R", .msg⟩, TamarinDyLean.Replay.ground bs59 ⟨"S", .msg⟩, TamarinDyLean.Replay.ground bs65 ⟨"T", .msg⟩, TamarinDyLean.Replay.ground bs65 ⟨"W", .msg⟩, TamarinDyLean.Replay.ground bs62 ⟨"E", .msg⟩]]),
   (⟨"c_tkt", .msg⟩, .fresh 177),
   (⟨"TPM_EK_Seed", .fresh⟩, .fresh 10),
   (⟨"c", .msg⟩, .app "H_k_6" [.app "Message" [.fresh 168], TamarinDyLean.Replay.ground bs65 ⟨"R", .msg⟩, TamarinDyLean.Replay.ground bs59 ⟨"S", .msg⟩, TamarinDyLean.Replay.ground bs65 ⟨"T", .msg⟩, TamarinDyLean.Replay.ground bs65 ⟨"W", .msg⟩, TamarinDyLean.Replay.ground bs62 ⟨"E", .msg⟩]),
   (⟨"cv1", .msg⟩, .app "Nonce" [.fresh 159])]
def i68 : transition.Input := ⟨.rule ⟨35, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs68, [184, 171])⟩
def s68 : ExecTrace := runStep transition s67 i68
theorem r68 : s68.Reachable transition := reachable_step r67 i68
  (TamarinDyLean.Replay.wf sig Host_Receive_C_TPM_TKT.deep bs68 (by decide +kernel) (by native_decide))

/-- ChanOut_S in the honest transcript. -/
def bs69 : TamarinDyLean.Replay.Bindings :=
  [(⟨"A", .pub⟩, .pub "$AS"),
   (⟨"B", .pub⟩, .pub "$PS"),
   (⟨"x", .msg⟩, .app "pair" [TamarinDyLean.Replay.ground bs68 ⟨"c_tpm", .msg⟩, .app "pair" [.app "Nonce" [.fresh 177], .pub "TPM2_Sign_2"]])]
def i69 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs69, [186, 17])⟩
def s69 : ExecTrace := runStep transition s68 i69
theorem r69 : s69.Reachable transition := reachable_step r68 i69
  (TamarinDyLean.Replay.wf sig ChanOut_S.deep bs69 (by decide +kernel) (by native_decide))

/-- ChanIn_S in the honest transcript. -/
def bs70 : TamarinDyLean.Replay.Bindings :=
  [(⟨"A", .pub⟩, .pub "$AS"),
   (⟨"B", .pub⟩, .pub "$PS"),
   (⟨"x", .msg⟩, TamarinDyLean.Replay.ground bs69 ⟨"x", .msg⟩)]
def i70 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs70, [189])⟩
def s70 : ExecTrace := runStep transition s69 i70
theorem r70 : s70.Reachable transition := reachable_step r69 i70
  (TamarinDyLean.Replay.wf sig ChanIn_S.deep bs70 (by decide +kernel) (by native_decide))

/-- TPM2_Sign_2 in the honest transcript. -/
def bs71 : TamarinDyLean.Replay.Bindings :=
  [(⟨"AS", .pub⟩, .pub "$AS"),
   (⟨"PS", .pub⟩, .pub "$PS"),
   (⟨"c_tpm", .msg⟩, TamarinDyLean.Replay.ground bs68 ⟨"c_tpm", .msg⟩),
   (⟨"c_ticket_in", .msg⟩, .app "Nonce" [.fresh 177]),
   (⟨"TPM_EK_Seed", .fresh⟩, .fresh 10),
   (⟨"f", .fresh⟩, .fresh 38),
   (⟨"c_ticket", .msg⟩, .app "Nonce" [.fresh 177]),
   (⟨"r_cv1", .fresh⟩, .fresh 160),
   (⟨"rnd_n_M", .fresh⟩, .fresh 192)]
def i71 : transition.Input := ⟨.rule ⟨36, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs71, [191, 41, 180])⟩
def s71 : ExecTrace := runStep transition s70 i71
theorem r71 : s71.Reachable transition := reachable_step r70 i71
  (TamarinDyLean.Replay.wf sig TPM2_Sign_2.deep bs71 (by decide +kernel) (by native_decide))

/-- ChanOut_S in the honest transcript. -/
def bs72 : TamarinDyLean.Replay.Bindings :=
  [(⟨"A", .pub⟩, .pub "$PS"),
   (⟨"B", .pub⟩, .pub "$AS"),
   (⟨"x", .msg⟩, .app "pair" [.app "Nonce" [.fresh 192], .app "pair" [.app "plus" [.fresh 160, .app "multp" [.app "H_n_2" [.app "Nonce" [.fresh 192], TamarinDyLean.Replay.ground bs68 ⟨"c_tpm", .msg⟩], .fresh 38]], .pub "ret_TPM2_Sign_2"]])]
def i72 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs72, [194, 18])⟩
def s72 : ExecTrace := runStep transition s71 i72
theorem r72 : s72.Reachable transition := reachable_step r71 i72
  (TamarinDyLean.Replay.wf sig ChanOut_S.deep bs72 (by decide +kernel) (by native_decide))

/-- ChanIn_S in the honest transcript. -/
def bs73 : TamarinDyLean.Replay.Bindings :=
  [(⟨"A", .pub⟩, .pub "$PS"),
   (⟨"B", .pub⟩, .pub "$AS"),
   (⟨"x", .msg⟩, TamarinDyLean.Replay.ground bs72 ⟨"x", .msg⟩)]
def i73 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs73, [196])⟩
def s73 : ExecTrace := runStep transition s72 i73
theorem r73 : s73.Reachable transition := reachable_step r72 i73
  (TamarinDyLean.Replay.wf sig ChanIn_S.deep bs73 (by decide +kernel) (by native_decide))

/-- Host_Receive_Signature_C_TPM in the honest transcript. -/
def bs74 : TamarinDyLean.Replay.Bindings :=
  [(⟨"PS", .pub⟩, .pub "$PS"),
   (⟨"AS", .pub⟩, .pub "$AS"),
   (⟨"rnd_n_M", .fresh⟩, .fresh 192),
   (⟨"r_cv1", .msg⟩, .fresh 160),
   (⟨"h2", .msg⟩, .app "H_n_2" [.app "Nonce" [.fresh 192], TamarinDyLean.Replay.ground bs68 ⟨"c_tpm", .msg⟩]),
   (⟨"f", .msg⟩, .fresh 38),
   (⟨"TPM_EK_Seed", .fresh⟩, .fresh 10),
   (⟨"c_tpm", .msg⟩, TamarinDyLean.Replay.ground bs68 ⟨"c_tpm", .msg⟩),
   (⟨"m", .msg⟩, .fresh 168),
   (⟨"basename", .msg⟩, .pub "bottom"),
   (⟨"sl", .msg⟩, .fresh 148),
   (⟨"A", .msg⟩, .app "multp" [.fresh 123, .pub "P1"]),
   (⟨"B", .msg⟩, TamarinDyLean.Replay.ground bs54 ⟨"B", .msg⟩),
   (⟨"C", .msg⟩, TamarinDyLean.Replay.ground bs54 ⟨"C", .msg⟩),
   (⟨"D", .msg⟩, TamarinDyLean.Replay.ground bs54 ⟨"D", .msg⟩),
   (⟨"S", .msg⟩, TamarinDyLean.Replay.ground bs59 ⟨"S", .msg⟩)]
def i74 : transition.Input := ⟨.rule ⟨37, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs74, [198, 187, 172])⟩
def s74 : ExecTrace := runStep transition s73 i74
theorem r74 : s74.Reachable transition := reachable_step r73 i74
  (TamarinDyLean.Replay.wf sig Host_Receive_Signature_C_TPM.deep bs74 (by decide +kernel) (by native_decide))

theorem oracle_correctness_no_verify_proof : oracle_correctness_no_verify := by
  apply (semantics_iff oracle_correctness_no_verify.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2
  exact ⟨s74, r74, linear_of_nodup s74 (by native_decide),
    TamarinDyLean.Replay.restrictions _ _ (by native_decide),
    TamarinDyLean.ev_true (actionAt_iff s74) (by native_decide)⟩

end TPM_DAA_JoinSign_withFix_NoBSN.Replay.Signing
