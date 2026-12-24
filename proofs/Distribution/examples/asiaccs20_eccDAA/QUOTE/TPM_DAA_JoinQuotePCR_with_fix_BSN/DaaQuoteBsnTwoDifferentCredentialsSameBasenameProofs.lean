import Distribution.examples.asiaccs20_eccDAA.QUOTE.TPM_DAA_JoinQuotePCR_with_fix_BSN.ReplayModel
import Distribution.examples.asiaccs20_eccDAA.QUOTE.TPM_DAA_JoinQuotePCR_with_fix_BSN.DaaQuoteBsnCorrectnessWithVerifyProofs

namespace TPM_DAA_JoinQuote_with_fix_BSN.Replay.Quote.DifferentCredentialsSameBasename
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

/-- Host_Basename in the honest transcript. -/
def bs74 : TamarinDyLean.Replay.Bindings :=
  [(⟨"PS", .pub⟩, .pub "$PS"),
   (⟨"AS", .pub⟩, .pub "$AS"),
   (⟨"TPM_EK_Seed", .fresh⟩, .fresh 10),
   (⟨"R", .msg⟩, .app "multp" [.fresh 195, .app "multp" [.fresh 123, .pub "P1"]]),
   (⟨"S", .msg⟩, .app "multp" [.fresh 195, TamarinDyLean.Replay.ground bs54 ⟨"B", .msg⟩]),
   (⟨"T", .msg⟩, .app "multp" [.fresh 195, TamarinDyLean.Replay.ground bs54 ⟨"C", .msg⟩]),
   (⟨"W", .msg⟩, .app "multp" [.fresh 195, TamarinDyLean.Replay.ground bs54 ⟨"D", .msg⟩]),
   (⟨"bsn", .msg⟩, .app "BSN" [.fresh 151])]
def i74 : transition.Input := ⟨.rule ⟨31, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs74, [197, 153])⟩
def s74 : ExecTrace := runStep transition s73 i74
theorem r74 : s74.Reachable transition := reachable_step r73 i74
  (TamarinDyLean.Replay.wf sig Host_Basename.deep bs74 (by decide +kernel) (by native_decide))

/-- Host_Process_Credentials in the honest transcript. -/
def bs75 : TamarinDyLean.Replay.Bindings :=
  [(⟨"PS", .pub⟩, .pub "$PS"),
   (⟨"AS", .pub⟩, .pub "$AS"),
   (⟨"TPM_EK_Seed", .fresh⟩, .fresh 10),
   (⟨"l", .fresh⟩, .fresh 195),
   (⟨"r", .msg⟩, .fresh 123),
   (⟨"y", .msg⟩, .fresh 1),
   (⟨"x", .msg⟩, .fresh 0),
   (⟨"Q", .msg⟩, .app "multp" [.fresh 38, .pub "P1"]),
   (⟨"basename", .msg⟩, .fresh 151)]
def i75 : transition.Input := ⟨.rule ⟨32, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs75, [199])⟩
def s75 : ExecTrace := runStep transition s74 i75
theorem r75 : s75.Reachable transition := reachable_step r74 i75
  (TamarinDyLean.Replay.wf sig Host_Process_Credentials.deep bs75 (by decide +kernel) (by native_decide))

/-- ChanOut_S in the honest transcript. -/
def bs76 : TamarinDyLean.Replay.Bindings :=
  [(⟨"A", .pub⟩, .pub "$AS"),
   (⟨"B", .pub⟩, .pub "$PS"),
   (⟨"x", .msg⟩, .app "pair" [.app "F1" [.app "BSN" [.fresh 151]], .app "pair" [.app "F2" [.app "BSN" [.fresh 151]], .app "pair" [TamarinDyLean.Replay.ground bs74 ⟨"S", .msg⟩, .pub "TPM2_Commit_rand"]]])]
def i76 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs76, [201, 17])⟩
def s76 : ExecTrace := runStep transition s75 i76
theorem r76 : s76.Reachable transition := reachable_step r75 i76
  (TamarinDyLean.Replay.wf sig ChanOut_S.deep bs76 (by decide +kernel) (by native_decide))

/-- ChanIn_S in the honest transcript. -/
def bs77 : TamarinDyLean.Replay.Bindings :=
  [(⟨"A", .pub⟩, .pub "$AS"),
   (⟨"B", .pub⟩, .pub "$PS"),
   (⟨"x", .msg⟩, TamarinDyLean.Replay.ground bs76 ⟨"x", .msg⟩)]
def i77 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs77, [205])⟩
def s77 : ExecTrace := runStep transition s76 i77
theorem r77 : s77.Reachable transition := reachable_step r76 i77
  (TamarinDyLean.Replay.wf sig ChanIn_S.deep bs77 (by decide +kernel) (by native_decide))

/-- TPM2_Commit_2 in the honest transcript. -/
def bs78 : TamarinDyLean.Replay.Bindings :=
  [(⟨"AS", .pub⟩, .pub "$AS"),
   (⟨"PS", .pub⟩, .pub "$PS"),
   (⟨"bsn", .msg⟩, .app "BSN" [.fresh 151]),
   (⟨"S", .msg⟩, TamarinDyLean.Replay.ground bs74 ⟨"S", .msg⟩),
   (⟨"TPM_EK_Seed", .fresh⟩, .fresh 10),
   (⟨"f", .fresh⟩, .fresh 38),
   (⟨"cv1", .fresh⟩, .fresh 208),
   (⟨"r_cv1", .fresh⟩, .fresh 209)]
def i78 : transition.Input := ⟨.rule ⟨34, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs78, [207, 41])⟩
def s78 : ExecTrace := runStep transition s77 i78
theorem r78 : s78.Reachable transition := reachable_step r77 i78
  (TamarinDyLean.Replay.wf sig TPM2_Commit_2.deep bs78 (by decide +kernel) (by native_decide))

/-- ChanOut_S in the honest transcript. -/
def bs79 : TamarinDyLean.Replay.Bindings :=
  [(⟨"A", .pub⟩, .pub "$PS"),
   (⟨"B", .pub⟩, .pub "$AS"),
   (⟨"x", .msg⟩, .app "pair" [TamarinDyLean.Replay.ground bs64 ⟨"K", .msg⟩, .app "pair" [.app "L_J" [.fresh 209, TamarinDyLean.Replay.ground bs64 ⟨"J", .msg⟩], .app "pair" [.app "E_S" [.fresh 209, TamarinDyLean.Replay.ground bs74 ⟨"S", .msg⟩], .app "pair" [.app "Nonce" [.fresh 208], .pub "ret_TPM2_Commit_rand"]]]])]
def i79 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs79, [211, 18])⟩
def s79 : ExecTrace := runStep transition s78 i79
theorem r79 : s79.Reachable transition := reachable_step r78 i79
  (TamarinDyLean.Replay.wf sig ChanOut_S.deep bs79 (by decide +kernel) (by native_decide))

/-- ChanIn_S in the honest transcript. -/
def bs80 : TamarinDyLean.Replay.Bindings :=
  [(⟨"A", .pub⟩, .pub "$PS"),
   (⟨"B", .pub⟩, .pub "$AS"),
   (⟨"x", .msg⟩, TamarinDyLean.Replay.ground bs79 ⟨"x", .msg⟩)]
def i80 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs80, [214])⟩
def s80 : ExecTrace := runStep transition s79 i80
theorem r80 : s80.Reachable transition := reachable_step r79 i80
  (TamarinDyLean.Replay.wf sig ChanIn_S.deep bs80 (by decide +kernel) (by native_decide))

/-- Host_Request_PCR_Quote in the honest transcript. -/
def bs81 : TamarinDyLean.Replay.Bindings :=
  [(⟨"PS", .pub⟩, .pub "$PS"),
   (⟨"AS", .pub⟩, .pub "$AS"),
   (⟨"K", .msg⟩, TamarinDyLean.Replay.ground bs64 ⟨"K", .msg⟩),
   (⟨"L", .msg⟩, .app "L_J" [.fresh 209, TamarinDyLean.Replay.ground bs64 ⟨"J", .msg⟩]),
   (⟨"E", .msg⟩, .app "E_S" [.fresh 209, TamarinDyLean.Replay.ground bs74 ⟨"S", .msg⟩]),
   (⟨"cv1", .msg⟩, .fresh 208),
   (⟨"pcr_set", .fresh⟩, .fresh 217),
   (⟨"TPM_EK_Seed", .fresh⟩, .fresh 10),
   (⟨"basename", .msg⟩, .fresh 151),
   (⟨"sl", .msg⟩, .fresh 195),
   (⟨"r", .msg⟩, .fresh 123),
   (⟨"y", .msg⟩, .fresh 1),
   (⟨"x", .msg⟩, .fresh 0),
   (⟨"Q", .msg⟩, .app "multp" [.fresh 38, .pub "P1"]),
   (⟨"J", .msg⟩, TamarinDyLean.Replay.ground bs64 ⟨"J", .msg⟩)]
def i81 : transition.Input := ⟨.rule ⟨35, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs81, [216, 202])⟩
def s81 : ExecTrace := runStep transition s80 i81
theorem r81 : s81.Reachable transition := reachable_step r80 i81
  (TamarinDyLean.Replay.wf sig Host_Request_PCR_Quote.deep bs81 (by decide +kernel) (by native_decide))

/-- ChanOut_S in the honest transcript. -/
def bs82 : TamarinDyLean.Replay.Bindings :=
  [(⟨"A", .pub⟩, .pub "$AS"),
   (⟨"B", .pub⟩, .pub "$PS"),
   (⟨"x", .msg⟩, .app "pair" [.app "pk" [.app "KDF_EK" [.fresh 10]], .app "pair" [.app "H_k_9" [.pub "pcr_data", TamarinDyLean.Replay.ground bs74 ⟨"R", .msg⟩, TamarinDyLean.Replay.ground bs74 ⟨"S", .msg⟩, TamarinDyLean.Replay.ground bs74 ⟨"T", .msg⟩, TamarinDyLean.Replay.ground bs74 ⟨"W", .msg⟩, TamarinDyLean.Replay.ground bs64 ⟨"J", .msg⟩, TamarinDyLean.Replay.ground bs64 ⟨"K", .msg⟩, TamarinDyLean.Replay.ground bs81 ⟨"L", .msg⟩, TamarinDyLean.Replay.ground bs81 ⟨"E", .msg⟩], .app "pair" [.app "Nonce" [.fresh 208], .app "pair" [.app "Pcr_Set" [.fresh 217], .pub "TPM2_Quote"]]]])]
def i82 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs82, [219, 17])⟩
def s82 : ExecTrace := runStep transition s81 i82
theorem r82 : s82.Reachable transition := reachable_step r81 i82
  (TamarinDyLean.Replay.wf sig ChanOut_S.deep bs82 (by decide +kernel) (by native_decide))

/-- ChanIn_S in the honest transcript. -/
def bs83 : TamarinDyLean.Replay.Bindings :=
  [(⟨"A", .pub⟩, .pub "$AS"),
   (⟨"B", .pub⟩, .pub "$PS"),
   (⟨"x", .msg⟩, TamarinDyLean.Replay.ground bs82 ⟨"x", .msg⟩)]
def i83 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs83, [222])⟩
def s83 : ExecTrace := runStep transition s82 i83
theorem r83 : s83.Reachable transition := reachable_step r82 i83
  (TamarinDyLean.Replay.wf sig ChanIn_S.deep bs83 (by decide +kernel) (by native_decide))

/-- TPM2_Quote in the honest transcript. -/
def bs84 : TamarinDyLean.Replay.Bindings :=
  [(⟨"AS", .pub⟩, .pub "$AS"),
   (⟨"PS", .pub⟩, .pub "$PS"),
   (⟨"TPM_EK_Seed", .fresh⟩, .fresh 10),
   (⟨"pcrData", .msg⟩, .pub "pcr_data"),
   (⟨"R", .msg⟩, TamarinDyLean.Replay.ground bs74 ⟨"R", .msg⟩),
   (⟨"S", .msg⟩, TamarinDyLean.Replay.ground bs74 ⟨"S", .msg⟩),
   (⟨"T", .msg⟩, TamarinDyLean.Replay.ground bs74 ⟨"T", .msg⟩),
   (⟨"W", .msg⟩, TamarinDyLean.Replay.ground bs74 ⟨"W", .msg⟩),
   (⟨"J", .msg⟩, TamarinDyLean.Replay.ground bs64 ⟨"J", .msg⟩),
   (⟨"K", .msg⟩, TamarinDyLean.Replay.ground bs64 ⟨"K", .msg⟩),
   (⟨"L", .msg⟩, TamarinDyLean.Replay.ground bs81 ⟨"L", .msg⟩),
   (⟨"E", .msg⟩, TamarinDyLean.Replay.ground bs81 ⟨"E", .msg⟩),
   (⟨"cv1val_in", .msg⟩, .app "Nonce" [.fresh 208]),
   (⟨"pcrset", .msg⟩, .app "Pcr_Set" [.fresh 217]),
   (⟨"f", .fresh⟩, .fresh 38),
   (⟨"cv1val", .msg⟩, .app "Nonce" [.fresh 208]),
   (⟨"r_cv1", .fresh⟩, .fresh 209),
   (⟨"pcrset_values", .fresh⟩, .fresh 225),
   (⟨"rnd_n_Q", .fresh⟩, .fresh 226)]
def i84 : transition.Input := ⟨.rule ⟨36, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs84, [224, 41, 212])⟩
def s84 : ExecTrace := runStep transition s83 i84
theorem r84 : s84.Reachable transition := reachable_step r83 i84
  (TamarinDyLean.Replay.wf sig TPM2_Quote.deep bs84 (by decide +kernel) (by native_decide))

/-- ChanOut_S in the honest transcript. -/
def bs85 : TamarinDyLean.Replay.Bindings :=
  [(⟨"A", .pub⟩, .pub "$PS"),
   (⟨"B", .pub⟩, .pub "$AS"),
   (⟨"x", .msg⟩, .app "pair" [.app "quotePCR" [.app "Pcr_Set" [.fresh 217], .fresh 225], .app "pair" [.app "plus" [.fresh 209, .app "multp" [.app "H_n_2" [.app "Nonce" [.fresh 226], .app "H_k_2" [.app "H_k_9" [.pub "pcr_data", TamarinDyLean.Replay.ground bs74 ⟨"R", .msg⟩, TamarinDyLean.Replay.ground bs74 ⟨"S", .msg⟩, TamarinDyLean.Replay.ground bs74 ⟨"T", .msg⟩, TamarinDyLean.Replay.ground bs74 ⟨"W", .msg⟩, TamarinDyLean.Replay.ground bs64 ⟨"J", .msg⟩, TamarinDyLean.Replay.ground bs64 ⟨"K", .msg⟩, TamarinDyLean.Replay.ground bs81 ⟨"L", .msg⟩, TamarinDyLean.Replay.ground bs81 ⟨"E", .msg⟩], .app "H_6" [.app "quotePCR" [.app "Pcr_Set" [.fresh 217], .fresh 225]]]], .fresh 38]], .app "pair" [.app "Nonce" [.fresh 226], .pub "ret_TPM2_Quote"]]])]
def i85 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs85, [228, 18])⟩
def s85 : ExecTrace := runStep transition s84 i85
theorem r85 : s85.Reachable transition := reachable_step r84 i85
  (TamarinDyLean.Replay.wf sig ChanOut_S.deep bs85 (by decide +kernel) (by native_decide))

/-- ChanIn_S in the honest transcript. -/
def bs86 : TamarinDyLean.Replay.Bindings :=
  [(⟨"A", .pub⟩, .pub "$PS"),
   (⟨"B", .pub⟩, .pub "$AS"),
   (⟨"x", .msg⟩, TamarinDyLean.Replay.ground bs85 ⟨"x", .msg⟩)]
def i86 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs86, [230])⟩
def s86 : ExecTrace := runStep transition s85 i86
theorem r86 : s86.Reachable transition := reachable_step r85 i86
  (TamarinDyLean.Replay.wf sig ChanIn_S.deep bs86 (by decide +kernel) (by native_decide))

/-- Host_Receive_Quoted_PCR in the honest transcript. -/
def bs87 : TamarinDyLean.Replay.Bindings :=
  [(⟨"PS", .pub⟩, .pub "$PS"),
   (⟨"AS", .pub⟩, .pub "$AS"),
   (⟨"pcr_set", .fresh⟩, .fresh 217),
   (⟨"pcrset_values", .msg⟩, .fresh 225),
   (⟨"r_cv1", .msg⟩, .fresh 209),
   (⟨"h2", .msg⟩, .app "H_n_2" [.app "Nonce" [.fresh 226], .app "H_k_2" [.app "H_k_9" [.pub "pcr_data", TamarinDyLean.Replay.ground bs74 ⟨"R", .msg⟩, TamarinDyLean.Replay.ground bs74 ⟨"S", .msg⟩, TamarinDyLean.Replay.ground bs74 ⟨"T", .msg⟩, TamarinDyLean.Replay.ground bs74 ⟨"W", .msg⟩, TamarinDyLean.Replay.ground bs64 ⟨"J", .msg⟩, TamarinDyLean.Replay.ground bs64 ⟨"K", .msg⟩, TamarinDyLean.Replay.ground bs81 ⟨"L", .msg⟩, TamarinDyLean.Replay.ground bs81 ⟨"E", .msg⟩], .app "H_6" [.app "quotePCR" [.app "Pcr_Set" [.fresh 217], .fresh 225]]]]),
   (⟨"f", .msg⟩, .fresh 38),
   (⟨"rnd_n_Q", .msg⟩, .fresh 226),
   (⟨"TPM_EK_Seed", .fresh⟩, .fresh 10),
   (⟨"small_c", .msg⟩, .app "H_k_9" [.pub "pcr_data", TamarinDyLean.Replay.ground bs74 ⟨"R", .msg⟩, TamarinDyLean.Replay.ground bs74 ⟨"S", .msg⟩, TamarinDyLean.Replay.ground bs74 ⟨"T", .msg⟩, TamarinDyLean.Replay.ground bs74 ⟨"W", .msg⟩, TamarinDyLean.Replay.ground bs64 ⟨"J", .msg⟩, TamarinDyLean.Replay.ground bs64 ⟨"K", .msg⟩, TamarinDyLean.Replay.ground bs81 ⟨"L", .msg⟩, TamarinDyLean.Replay.ground bs81 ⟨"E", .msg⟩]),
   (⟨"basename", .msg⟩, .fresh 151),
   (⟨"sl", .msg⟩, .fresh 195),
   (⟨"A", .msg⟩, .app "multp" [.fresh 123, .pub "P1"]),
   (⟨"B", .msg⟩, TamarinDyLean.Replay.ground bs54 ⟨"B", .msg⟩),
   (⟨"C", .msg⟩, TamarinDyLean.Replay.ground bs54 ⟨"C", .msg⟩),
   (⟨"D", .msg⟩, TamarinDyLean.Replay.ground bs54 ⟨"D", .msg⟩),
   (⟨"S", .msg⟩, TamarinDyLean.Replay.ground bs74 ⟨"S", .msg⟩)]
def i87 : transition.Input := ⟨.rule ⟨37, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs87, [232, 220])⟩
def s87 : ExecTrace := runStep transition s86 i87
theorem r87 : s87.Reachable transition := reachable_step r86 i87
  (TamarinDyLean.Replay.wf sig Host_Receive_Quoted_PCR.deep bs87 (by decide +kernel) (by native_decide))

theorem oracle_correctness_two_quotes_different_credentials_same_bsn_proof : oracle_correctness_two_quotes_different_credentials_same_bsn := by
  apply (semantics_iff oracle_correctness_two_quotes_different_credentials_same_bsn.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2
  exact ⟨s87, r87, linear_of_nodup s87 (by native_decide),
    TamarinDyLean.Replay.restrictions _ _ (by native_decide),
    TamarinDyLean.ev_true (actionAt_iff s87) (by native_decide)⟩

end TPM_DAA_JoinQuote_with_fix_BSN.Replay.Quote.DifferentCredentialsSameBasename
