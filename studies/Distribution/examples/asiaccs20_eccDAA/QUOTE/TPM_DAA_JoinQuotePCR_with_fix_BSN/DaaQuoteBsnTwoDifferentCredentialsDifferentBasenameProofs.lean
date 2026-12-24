import Distribution.examples.asiaccs20_eccDAA.QUOTE.TPM_DAA_JoinQuotePCR_with_fix_BSN.ReplayModel
import Distribution.examples.asiaccs20_eccDAA.QUOTE.TPM_DAA_JoinQuotePCR_with_fix_BSN.DaaQuoteBsnCorrectnessWithVerifyProofs

namespace TPM_DAA_JoinQuote_with_fix_BSN.Replay.Quote.DifferentCredentialsDifferentBasename
open DY Tamarin

/-- Host_Randomise_Credentials in the honest transcript. -/
def bs73 : TamarinDyLean.Replay.Bindings :=
  [(⟨"PS", .pub⟩, .pub "$PS"),
   (⟨"AS", .pub⟩, .pub "$AS"),
   (⟨"TPM_EK_Seed", .fresh⟩, .fresh 10),
   (⟨"A", .msg⟩, .app "multp" [.fresh 123, .pub "P1"]),
   (⟨"B", .msg⟩, TamarinDyLean.Replay.ground bs54 ⟨"B", .msg⟩),
   (⟨"C", .msg⟩, TamarinDyLean.Replay.ground bs54 ⟨"C", .msg⟩),
   (⟨"D", .msg⟩, TamarinDyLean.Replay.ground bs54 ⟨"D", .msg⟩),
   (⟨"l", .fresh⟩, .fresh 195)]
def i73 : transition.Input := ⟨.rule ⟨29, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs73, [145])⟩
def s73 : ExecTrace := runStep transition s72 i73
theorem r73 : s73.Reachable transition := reachable_step r72 i73
  (TamarinDyLean.Replay.wf sig Host_Randomise_Credentials.deep bs73 (by decide +kernel) (by native_decide))

/-- Generate_Basename in the honest transcript. -/
def bs74 : TamarinDyLean.Replay.Bindings :=
  [(⟨"PS", .pub⟩, .pub "$PS"),
   (⟨"AS", .pub⟩, .pub "$AS"),
   (⟨"TPM_EK_Seed", .fresh⟩, .fresh 10),
   (⟨"BaseName", .fresh⟩, .fresh 198)]
def i74 : transition.Input := ⟨.rule ⟨30, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs74, [146])⟩
def s74 : ExecTrace := runStep transition s73 i74
theorem r74 : s74.Reachable transition := reachable_step r73 i74
  (TamarinDyLean.Replay.wf sig Generate_Basename.deep bs74 (by decide +kernel) (by native_decide))

/-- Host_Basename in the honest transcript. -/
def bs75 : TamarinDyLean.Replay.Bindings :=
  [(⟨"PS", .pub⟩, .pub "$PS"),
   (⟨"AS", .pub⟩, .pub "$AS"),
   (⟨"TPM_EK_Seed", .fresh⟩, .fresh 10),
   (⟨"R", .msg⟩, .app "multp" [.fresh 195, .app "multp" [.fresh 123, .pub "P1"]]),
   (⟨"S", .msg⟩, .app "multp" [.fresh 195, TamarinDyLean.Replay.ground bs54 ⟨"B", .msg⟩]),
   (⟨"T", .msg⟩, .app "multp" [.fresh 195, TamarinDyLean.Replay.ground bs54 ⟨"C", .msg⟩]),
   (⟨"W", .msg⟩, .app "multp" [.fresh 195, TamarinDyLean.Replay.ground bs54 ⟨"D", .msg⟩]),
   (⟨"bsn", .msg⟩, .app "BSN" [.fresh 198])]
def i75 : transition.Input := ⟨.rule ⟨31, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs75, [197, 200])⟩
def s75 : ExecTrace := runStep transition s74 i75
theorem r75 : s75.Reachable transition := reachable_step r74 i75
  (TamarinDyLean.Replay.wf sig Host_Basename.deep bs75 (by decide +kernel) (by native_decide))

/-- Host_Process_Credentials in the honest transcript. -/
def bs76 : TamarinDyLean.Replay.Bindings :=
  [(⟨"PS", .pub⟩, .pub "$PS"),
   (⟨"AS", .pub⟩, .pub "$AS"),
   (⟨"TPM_EK_Seed", .fresh⟩, .fresh 10),
   (⟨"l", .fresh⟩, .fresh 195),
   (⟨"r", .msg⟩, .fresh 123),
   (⟨"y", .msg⟩, .fresh 1),
   (⟨"x", .msg⟩, .fresh 0),
   (⟨"Q", .msg⟩, .app "multp" [.fresh 38, .pub "P1"]),
   (⟨"basename", .msg⟩, .fresh 198)]
def i76 : transition.Input := ⟨.rule ⟨32, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs76, [202])⟩
def s76 : ExecTrace := runStep transition s75 i76
theorem r76 : s76.Reachable transition := reachable_step r75 i76
  (TamarinDyLean.Replay.wf sig Host_Process_Credentials.deep bs76 (by decide +kernel) (by native_decide))

/-- ChanOut_S in the honest transcript. -/
def bs77 : TamarinDyLean.Replay.Bindings :=
  [(⟨"A", .pub⟩, .pub "$AS"),
   (⟨"B", .pub⟩, .pub "$PS"),
   (⟨"x", .msg⟩, .app "pair" [.app "F1" [.app "BSN" [.fresh 198]], .app "pair" [.app "F2" [.app "BSN" [.fresh 198]], .app "pair" [TamarinDyLean.Replay.ground bs75 ⟨"S", .msg⟩, .pub "TPM2_Commit_rand"]]])]
def i77 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs77, [204, 17])⟩
def s77 : ExecTrace := runStep transition s76 i77
theorem r77 : s77.Reachable transition := reachable_step r76 i77
  (TamarinDyLean.Replay.wf sig ChanOut_S.deep bs77 (by decide +kernel) (by native_decide))

/-- ChanIn_S in the honest transcript. -/
def bs78 : TamarinDyLean.Replay.Bindings :=
  [(⟨"A", .pub⟩, .pub "$AS"),
   (⟨"B", .pub⟩, .pub "$PS"),
   (⟨"x", .msg⟩, TamarinDyLean.Replay.ground bs77 ⟨"x", .msg⟩)]
def i78 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs78, [208])⟩
def s78 : ExecTrace := runStep transition s77 i78
theorem r78 : s78.Reachable transition := reachable_step r77 i78
  (TamarinDyLean.Replay.wf sig ChanIn_S.deep bs78 (by decide +kernel) (by native_decide))

/-- TPM2_Commit_2 in the honest transcript. -/
def bs79 : TamarinDyLean.Replay.Bindings :=
  [(⟨"AS", .pub⟩, .pub "$AS"),
   (⟨"PS", .pub⟩, .pub "$PS"),
   (⟨"bsn", .msg⟩, .app "BSN" [.fresh 198]),
   (⟨"S", .msg⟩, TamarinDyLean.Replay.ground bs75 ⟨"S", .msg⟩),
   (⟨"TPM_EK_Seed", .fresh⟩, .fresh 10),
   (⟨"f", .fresh⟩, .fresh 38),
   (⟨"cv1", .fresh⟩, .fresh 211),
   (⟨"r_cv1", .fresh⟩, .fresh 212)]
def i79 : transition.Input := ⟨.rule ⟨34, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs79, [210, 41])⟩
def s79 : ExecTrace := runStep transition s78 i79
theorem r79 : s79.Reachable transition := reachable_step r78 i79
  (TamarinDyLean.Replay.wf sig TPM2_Commit_2.deep bs79 (by decide +kernel) (by native_decide))

/-- ChanOut_S in the honest transcript. -/
def bs80 : TamarinDyLean.Replay.Bindings :=
  [(⟨"A", .pub⟩, .pub "$PS"),
   (⟨"B", .pub⟩, .pub "$AS"),
   (⟨"x", .msg⟩, .app "pair" [.app "multp" [.fresh 38, .app "PointG1" [.app "H_p" [.app "F1" [.app "BSN" [.fresh 198]]], .app "F2" [.app "BSN" [.fresh 198]]]], .app "pair" [.app "L_J" [.fresh 212, .app "PointG1" [.app "H_p" [.app "F1" [.app "BSN" [.fresh 198]]], .app "F2" [.app "BSN" [.fresh 198]]]], .app "pair" [.app "E_S" [.fresh 212, TamarinDyLean.Replay.ground bs75 ⟨"S", .msg⟩], .app "pair" [.app "Nonce" [.fresh 211], .pub "ret_TPM2_Commit_rand"]]]])]
def i80 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs80, [214, 18])⟩
def s80 : ExecTrace := runStep transition s79 i80
theorem r80 : s80.Reachable transition := reachable_step r79 i80
  (TamarinDyLean.Replay.wf sig ChanOut_S.deep bs80 (by decide +kernel) (by native_decide))

/-- ChanIn_S in the honest transcript. -/
def bs81 : TamarinDyLean.Replay.Bindings :=
  [(⟨"A", .pub⟩, .pub "$PS"),
   (⟨"B", .pub⟩, .pub "$AS"),
   (⟨"x", .msg⟩, TamarinDyLean.Replay.ground bs80 ⟨"x", .msg⟩)]
def i81 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs81, [217])⟩
def s81 : ExecTrace := runStep transition s80 i81
theorem r81 : s81.Reachable transition := reachable_step r80 i81
  (TamarinDyLean.Replay.wf sig ChanIn_S.deep bs81 (by decide +kernel) (by native_decide))

/-- Host_Request_PCR_Quote in the honest transcript. -/
def bs82 : TamarinDyLean.Replay.Bindings :=
  [(⟨"PS", .pub⟩, .pub "$PS"),
   (⟨"AS", .pub⟩, .pub "$AS"),
   (⟨"K", .msg⟩, .app "multp" [.fresh 38, .app "PointG1" [.app "H_p" [.app "F1" [.app "BSN" [.fresh 198]]], .app "F2" [.app "BSN" [.fresh 198]]]]),
   (⟨"L", .msg⟩, .app "L_J" [.fresh 212, .app "PointG1" [.app "H_p" [.app "F1" [.app "BSN" [.fresh 198]]], .app "F2" [.app "BSN" [.fresh 198]]]]),
   (⟨"E", .msg⟩, .app "E_S" [.fresh 212, TamarinDyLean.Replay.ground bs75 ⟨"S", .msg⟩]),
   (⟨"cv1", .msg⟩, .fresh 211),
   (⟨"pcr_set", .fresh⟩, .fresh 220),
   (⟨"TPM_EK_Seed", .fresh⟩, .fresh 10),
   (⟨"basename", .msg⟩, .fresh 198),
   (⟨"sl", .msg⟩, .fresh 195),
   (⟨"r", .msg⟩, .fresh 123),
   (⟨"y", .msg⟩, .fresh 1),
   (⟨"x", .msg⟩, .fresh 0),
   (⟨"Q", .msg⟩, .app "multp" [.fresh 38, .pub "P1"]),
   (⟨"J", .msg⟩, .app "PointG1" [.app "H_p" [.app "F1" [.app "BSN" [.fresh 198]]], .app "F2" [.app "BSN" [.fresh 198]]])]
def i82 : transition.Input := ⟨.rule ⟨35, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs82, [219, 205])⟩
def s82 : ExecTrace := runStep transition s81 i82
theorem r82 : s82.Reachable transition := reachable_step r81 i82
  (TamarinDyLean.Replay.wf sig Host_Request_PCR_Quote.deep bs82 (by decide +kernel) (by native_decide))

/-- ChanOut_S in the honest transcript. -/
def bs83 : TamarinDyLean.Replay.Bindings :=
  [(⟨"A", .pub⟩, .pub "$AS"),
   (⟨"B", .pub⟩, .pub "$PS"),
   (⟨"x", .msg⟩, .app "pair" [.app "pk" [.app "KDF_EK" [.fresh 10]], .app "pair" [.app "H_k_9" [.pub "pcr_data", TamarinDyLean.Replay.ground bs75 ⟨"R", .msg⟩, TamarinDyLean.Replay.ground bs75 ⟨"S", .msg⟩, TamarinDyLean.Replay.ground bs75 ⟨"T", .msg⟩, TamarinDyLean.Replay.ground bs75 ⟨"W", .msg⟩, TamarinDyLean.Replay.ground bs82 ⟨"J", .msg⟩, TamarinDyLean.Replay.ground bs82 ⟨"K", .msg⟩, TamarinDyLean.Replay.ground bs82 ⟨"L", .msg⟩, TamarinDyLean.Replay.ground bs82 ⟨"E", .msg⟩], .app "pair" [.app "Nonce" [.fresh 211], .app "pair" [.app "Pcr_Set" [.fresh 220], .pub "TPM2_Quote"]]]])]
def i83 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs83, [222, 17])⟩
def s83 : ExecTrace := runStep transition s82 i83
theorem r83 : s83.Reachable transition := reachable_step r82 i83
  (TamarinDyLean.Replay.wf sig ChanOut_S.deep bs83 (by decide +kernel) (by native_decide))

/-- ChanIn_S in the honest transcript. -/
def bs84 : TamarinDyLean.Replay.Bindings :=
  [(⟨"A", .pub⟩, .pub "$AS"),
   (⟨"B", .pub⟩, .pub "$PS"),
   (⟨"x", .msg⟩, TamarinDyLean.Replay.ground bs83 ⟨"x", .msg⟩)]
def i84 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs84, [225])⟩
def s84 : ExecTrace := runStep transition s83 i84
theorem r84 : s84.Reachable transition := reachable_step r83 i84
  (TamarinDyLean.Replay.wf sig ChanIn_S.deep bs84 (by decide +kernel) (by native_decide))

/-- TPM2_Quote in the honest transcript. -/
def bs85 : TamarinDyLean.Replay.Bindings :=
  [(⟨"AS", .pub⟩, .pub "$AS"),
   (⟨"PS", .pub⟩, .pub "$PS"),
   (⟨"TPM_EK_Seed", .fresh⟩, .fresh 10),
   (⟨"pcrData", .msg⟩, .pub "pcr_data"),
   (⟨"R", .msg⟩, TamarinDyLean.Replay.ground bs75 ⟨"R", .msg⟩),
   (⟨"S", .msg⟩, TamarinDyLean.Replay.ground bs75 ⟨"S", .msg⟩),
   (⟨"T", .msg⟩, TamarinDyLean.Replay.ground bs75 ⟨"T", .msg⟩),
   (⟨"W", .msg⟩, TamarinDyLean.Replay.ground bs75 ⟨"W", .msg⟩),
   (⟨"J", .msg⟩, TamarinDyLean.Replay.ground bs82 ⟨"J", .msg⟩),
   (⟨"K", .msg⟩, TamarinDyLean.Replay.ground bs82 ⟨"K", .msg⟩),
   (⟨"L", .msg⟩, TamarinDyLean.Replay.ground bs82 ⟨"L", .msg⟩),
   (⟨"E", .msg⟩, TamarinDyLean.Replay.ground bs82 ⟨"E", .msg⟩),
   (⟨"cv1val_in", .msg⟩, .app "Nonce" [.fresh 211]),
   (⟨"pcrset", .msg⟩, .app "Pcr_Set" [.fresh 220]),
   (⟨"f", .fresh⟩, .fresh 38),
   (⟨"cv1val", .msg⟩, .app "Nonce" [.fresh 211]),
   (⟨"r_cv1", .fresh⟩, .fresh 212),
   (⟨"pcrset_values", .fresh⟩, .fresh 228),
   (⟨"rnd_n_Q", .fresh⟩, .fresh 229)]
def i85 : transition.Input := ⟨.rule ⟨36, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs85, [227, 41, 215])⟩
def s85 : ExecTrace := runStep transition s84 i85
theorem r85 : s85.Reachable transition := reachable_step r84 i85
  (TamarinDyLean.Replay.wf sig TPM2_Quote.deep bs85 (by decide +kernel) (by native_decide))

/-- ChanOut_S in the honest transcript. -/
def bs86 : TamarinDyLean.Replay.Bindings :=
  [(⟨"A", .pub⟩, .pub "$PS"),
   (⟨"B", .pub⟩, .pub "$AS"),
   (⟨"x", .msg⟩, .app "pair" [.app "quotePCR" [.app "Pcr_Set" [.fresh 220], .fresh 228], .app "pair" [.app "plus" [.fresh 212, .app "multp" [.app "H_n_2" [.app "Nonce" [.fresh 229], .app "H_k_2" [.app "H_k_9" [.pub "pcr_data", TamarinDyLean.Replay.ground bs75 ⟨"R", .msg⟩, TamarinDyLean.Replay.ground bs75 ⟨"S", .msg⟩, TamarinDyLean.Replay.ground bs75 ⟨"T", .msg⟩, TamarinDyLean.Replay.ground bs75 ⟨"W", .msg⟩, TamarinDyLean.Replay.ground bs82 ⟨"J", .msg⟩, TamarinDyLean.Replay.ground bs82 ⟨"K", .msg⟩, TamarinDyLean.Replay.ground bs82 ⟨"L", .msg⟩, TamarinDyLean.Replay.ground bs82 ⟨"E", .msg⟩], .app "H_6" [.app "quotePCR" [.app "Pcr_Set" [.fresh 220], .fresh 228]]]], .fresh 38]], .app "pair" [.app "Nonce" [.fresh 229], .pub "ret_TPM2_Quote"]]])]
def i86 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs86, [231, 18])⟩
def s86 : ExecTrace := runStep transition s85 i86
theorem r86 : s86.Reachable transition := reachable_step r85 i86
  (TamarinDyLean.Replay.wf sig ChanOut_S.deep bs86 (by decide +kernel) (by native_decide))

/-- ChanIn_S in the honest transcript. -/
def bs87 : TamarinDyLean.Replay.Bindings :=
  [(⟨"A", .pub⟩, .pub "$PS"),
   (⟨"B", .pub⟩, .pub "$AS"),
   (⟨"x", .msg⟩, TamarinDyLean.Replay.ground bs86 ⟨"x", .msg⟩)]
def i87 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs87, [233])⟩
def s87 : ExecTrace := runStep transition s86 i87
theorem r87 : s87.Reachable transition := reachable_step r86 i87
  (TamarinDyLean.Replay.wf sig ChanIn_S.deep bs87 (by decide +kernel) (by native_decide))

/-- Host_Receive_Quoted_PCR in the honest transcript. -/
def bs88 : TamarinDyLean.Replay.Bindings :=
  [(⟨"PS", .pub⟩, .pub "$PS"),
   (⟨"AS", .pub⟩, .pub "$AS"),
   (⟨"pcr_set", .fresh⟩, .fresh 220),
   (⟨"pcrset_values", .msg⟩, .fresh 228),
   (⟨"r_cv1", .msg⟩, .fresh 212),
   (⟨"h2", .msg⟩, .app "H_n_2" [.app "Nonce" [.fresh 229], .app "H_k_2" [.app "H_k_9" [.pub "pcr_data", TamarinDyLean.Replay.ground bs75 ⟨"R", .msg⟩, TamarinDyLean.Replay.ground bs75 ⟨"S", .msg⟩, TamarinDyLean.Replay.ground bs75 ⟨"T", .msg⟩, TamarinDyLean.Replay.ground bs75 ⟨"W", .msg⟩, TamarinDyLean.Replay.ground bs82 ⟨"J", .msg⟩, TamarinDyLean.Replay.ground bs82 ⟨"K", .msg⟩, TamarinDyLean.Replay.ground bs82 ⟨"L", .msg⟩, TamarinDyLean.Replay.ground bs82 ⟨"E", .msg⟩], .app "H_6" [.app "quotePCR" [.app "Pcr_Set" [.fresh 220], .fresh 228]]]]),
   (⟨"f", .msg⟩, .fresh 38),
   (⟨"rnd_n_Q", .msg⟩, .fresh 229),
   (⟨"TPM_EK_Seed", .fresh⟩, .fresh 10),
   (⟨"small_c", .msg⟩, .app "H_k_9" [.pub "pcr_data", TamarinDyLean.Replay.ground bs75 ⟨"R", .msg⟩, TamarinDyLean.Replay.ground bs75 ⟨"S", .msg⟩, TamarinDyLean.Replay.ground bs75 ⟨"T", .msg⟩, TamarinDyLean.Replay.ground bs75 ⟨"W", .msg⟩, TamarinDyLean.Replay.ground bs82 ⟨"J", .msg⟩, TamarinDyLean.Replay.ground bs82 ⟨"K", .msg⟩, TamarinDyLean.Replay.ground bs82 ⟨"L", .msg⟩, TamarinDyLean.Replay.ground bs82 ⟨"E", .msg⟩]),
   (⟨"basename", .msg⟩, .fresh 198),
   (⟨"sl", .msg⟩, .fresh 195),
   (⟨"A", .msg⟩, .app "multp" [.fresh 123, .pub "P1"]),
   (⟨"B", .msg⟩, TamarinDyLean.Replay.ground bs54 ⟨"B", .msg⟩),
   (⟨"C", .msg⟩, TamarinDyLean.Replay.ground bs54 ⟨"C", .msg⟩),
   (⟨"D", .msg⟩, TamarinDyLean.Replay.ground bs54 ⟨"D", .msg⟩),
   (⟨"S", .msg⟩, TamarinDyLean.Replay.ground bs75 ⟨"S", .msg⟩)]
def i88 : transition.Input := ⟨.rule ⟨37, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs88, [235, 223])⟩
def s88 : ExecTrace := runStep transition s87 i88
theorem r88 : s88.Reachable transition := reachable_step r87 i88
  (TamarinDyLean.Replay.wf sig Host_Receive_Quoted_PCR.deep bs88 (by decide +kernel) (by native_decide))

theorem oracle_correctness_two_quotes_different_credentials_different_bsn_proof : oracle_correctness_two_quotes_different_credentials_different_bsn := by
  apply (semantics_iff oracle_correctness_two_quotes_different_credentials_different_bsn.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2
  exact ⟨s88, r88, linear_of_nodup s88 (by native_decide),
    TamarinDyLean.Replay.restrictions _ _ (by native_decide),
    TamarinDyLean.ev_true (actionAt_iff s88) (by native_decide)⟩

end TPM_DAA_JoinQuote_with_fix_BSN.Replay.Quote.DifferentCredentialsDifferentBasename
