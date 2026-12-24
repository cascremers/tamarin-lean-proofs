import Distribution.examples.asiaccs20_eccDAA.QUOTE.TPM_DAA_JoinQuotePCR_with_fix_noBSN.ReplayModel
import Distribution.examples.asiaccs20_eccDAA.QUOTE.TPM_DAA_JoinQuotePCR_with_fix_noBSN.DaaQuoteNoBsnCorrectnessWithVerifyProofs

namespace TPM_DAA_JoinQuote_with_fix_noBSN.Replay.Quote.SameCredentials
open DY Tamarin

/-- Host_Process_Credentials in the honest transcript. -/
def bs71 : TamarinDyLean.Replay.Bindings :=
  [(⟨"PS", .pub⟩, .pub "$PS"),
   (⟨"AS", .pub⟩, .pub "$AS"),
   (⟨"TPM_EK_Seed", .fresh⟩, .fresh 10),
   (⟨"l", .fresh⟩, .fresh 148),
   (⟨"r", .msg⟩, .fresh 123),
   (⟨"y", .msg⟩, .fresh 1),
   (⟨"x", .msg⟩, .fresh 0),
   (⟨"Q", .msg⟩, .app "multp" [.fresh 38, .pub "P1"])]
def i71 : transition.Input := ⟨.rule ⟨30, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs71, [150])⟩
def s71 : ExecTrace := runStep transition s70 i71
theorem r71 : s71.Reachable transition := reachable_step r70 i71
  (TamarinDyLean.Replay.wf sig Host_Process_Credentials.deep bs71 (by decide +kernel) (by native_decide))

/-- ChanOut_S in the honest transcript. -/
def bs72 : TamarinDyLean.Replay.Bindings :=
  [(⟨"A", .pub⟩, .pub "$AS"),
   (⟨"B", .pub⟩, .pub "$PS"),
   (⟨"x", .msg⟩, TamarinDyLean.Replay.ground bs57 ⟨"x", .msg⟩)]
def i72 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs72, [190, 17])⟩
def s72 : ExecTrace := runStep transition s71 i72
theorem r72 : s72.Reachable transition := reachable_step r71 i72
  (TamarinDyLean.Replay.wf sig ChanOut_S.deep bs72 (by decide +kernel) (by native_decide))

/-- ChanIn_S in the honest transcript. -/
def bs73 : TamarinDyLean.Replay.Bindings :=
  [(⟨"A", .pub⟩, .pub "$AS"),
   (⟨"B", .pub⟩, .pub "$PS"),
   (⟨"x", .msg⟩, TamarinDyLean.Replay.ground bs57 ⟨"x", .msg⟩)]
def i73 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs73, [194])⟩
def s73 : ExecTrace := runStep transition s72 i73
theorem r73 : s73.Reachable transition := reachable_step r72 i73
  (TamarinDyLean.Replay.wf sig ChanIn_S.deep bs73 (by decide +kernel) (by native_decide))

/-- TPM2_Commit_2 in the honest transcript. -/
def bs74 : TamarinDyLean.Replay.Bindings :=
  [(⟨"AS", .pub⟩, .pub "$AS"),
   (⟨"PS", .pub⟩, .pub "$PS"),
   (⟨"S", .msg⟩, TamarinDyLean.Replay.ground bs59 ⟨"S", .msg⟩),
   (⟨"TPM_EK_Seed", .fresh⟩, .fresh 10),
   (⟨"f", .fresh⟩, .fresh 38),
   (⟨"cv1", .fresh⟩, .fresh 197),
   (⟨"r_cv1", .fresh⟩, .fresh 198)]
def i74 : transition.Input := ⟨.rule ⟨32, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs74, [196, 41])⟩
def s74 : ExecTrace := runStep transition s73 i74
theorem r74 : s74.Reachable transition := reachable_step r73 i74
  (TamarinDyLean.Replay.wf sig TPM2_Commit_2.deep bs74 (by decide +kernel) (by native_decide))

/-- Host_Store_Randomised_Credentials in the honest transcript. -/
def bs75 : TamarinDyLean.Replay.Bindings :=
  [(⟨"PS", .pub⟩, .pub "$PS"),
   (⟨"AS", .pub⟩, .pub "$AS"),
   (⟨"l", .fresh⟩, .fresh 148),
   (⟨"B", .msg⟩, TamarinDyLean.Replay.ground bs54 ⟨"B", .msg⟩),
   (⟨"E", .msg⟩, .app "E_S" [.fresh 198, TamarinDyLean.Replay.ground bs59 ⟨"S", .msg⟩]),
   (⟨"cv1val", .msg⟩, .app "Nonce" [.fresh 197]),
   (⟨"TPM_EK_Seed", .fresh⟩, .fresh 10),
   (⟨"A", .msg⟩, .app "multp" [.fresh 123, .pub "P1"]),
   (⟨"C", .msg⟩, TamarinDyLean.Replay.ground bs54 ⟨"C", .msg⟩),
   (⟨"D", .msg⟩, TamarinDyLean.Replay.ground bs54 ⟨"D", .msg⟩)]
def i75 : transition.Input := ⟨.rule ⟨33, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs75, [200, 191])⟩
def s75 : ExecTrace := runStep transition s74 i75
theorem r75 : s75.Reachable transition := reachable_step r74 i75
  (TamarinDyLean.Replay.wf sig Host_Store_Randomised_Credentials.deep bs75 (by decide +kernel) (by native_decide))

/-- Create_PCR_Sets in the honest transcript. -/
def bs76 : TamarinDyLean.Replay.Bindings :=
  [(⟨"pcr_set", .fresh⟩, .fresh 204),
   (⟨"PS", .pub⟩, .pub "$PS"),
   (⟨"AS", .pub⟩, .pub "$AS")]
def i76 : transition.Input := ⟨.rule ⟨34, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs76, [])⟩
def s76 : ExecTrace := runStep transition s75 i76
theorem r76 : s76.Reachable transition := reachable_step r75 i76
  (TamarinDyLean.Replay.wf sig Create_PCR_Sets.deep bs76 (by decide +kernel) (by native_decide))

/-- Host_Request_PCR_Quote in the honest transcript. -/
def bs77 : TamarinDyLean.Replay.Bindings :=
  [(⟨"PS", .pub⟩, .pub "$PS"),
   (⟨"AS", .pub⟩, .pub "$AS"),
   (⟨"pcr_set", .msg⟩, .fresh 204),
   (⟨"TPM_EK_Seed", .fresh⟩, .fresh 10),
   (⟨"basename", .msg⟩, .pub "bottom"),
   (⟨"sl", .msg⟩, .fresh 148),
   (⟨"r", .msg⟩, .fresh 123),
   (⟨"y", .msg⟩, .fresh 1),
   (⟨"x", .msg⟩, .fresh 0),
   (⟨"Q", .msg⟩, .app "multp" [.fresh 38, .pub "P1"]),
   (⟨"E", .msg⟩, TamarinDyLean.Replay.ground bs75 ⟨"E", .msg⟩),
   (⟨"cv1", .msg⟩, .fresh 197)]
def i77 : transition.Input := ⟨.rule ⟨35, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs77, [206, 203])⟩
def s77 : ExecTrace := runStep transition s76 i77
theorem r77 : s77.Reachable transition := reachable_step r76 i77
  (TamarinDyLean.Replay.wf sig Host_Request_PCR_Quote.deep bs77 (by decide +kernel) (by native_decide))

/-- ChanOut_S in the honest transcript. -/
def bs78 : TamarinDyLean.Replay.Bindings :=
  [(⟨"A", .pub⟩, .pub "$AS"),
   (⟨"B", .pub⟩, .pub "$PS"),
   (⟨"x", .msg⟩, .app "pair" [.app "pk" [.app "KDF_EK" [.fresh 10]], .app "pair" [.app "H_k_6" [.pub "pcr_data", TamarinDyLean.Replay.ground bs65 ⟨"R", .msg⟩, TamarinDyLean.Replay.ground bs59 ⟨"S", .msg⟩, TamarinDyLean.Replay.ground bs65 ⟨"T", .msg⟩, TamarinDyLean.Replay.ground bs65 ⟨"W", .msg⟩, TamarinDyLean.Replay.ground bs75 ⟨"E", .msg⟩], .app "pair" [.app "Nonce" [.fresh 197], .app "pair" [.app "Pcr_Set" [.fresh 204], .pub "TPM2_Quote"]]]])]
def i78 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs78, [208, 17])⟩
def s78 : ExecTrace := runStep transition s77 i78
theorem r78 : s78.Reachable transition := reachable_step r77 i78
  (TamarinDyLean.Replay.wf sig ChanOut_S.deep bs78 (by decide +kernel) (by native_decide))

/-- ChanIn_S in the honest transcript. -/
def bs79 : TamarinDyLean.Replay.Bindings :=
  [(⟨"A", .pub⟩, .pub "$AS"),
   (⟨"B", .pub⟩, .pub "$PS"),
   (⟨"x", .msg⟩, TamarinDyLean.Replay.ground bs78 ⟨"x", .msg⟩)]
def i79 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs79, [211])⟩
def s79 : ExecTrace := runStep transition s78 i79
theorem r79 : s79.Reachable transition := reachable_step r78 i79
  (TamarinDyLean.Replay.wf sig ChanIn_S.deep bs79 (by decide +kernel) (by native_decide))

/-- TPM2_Quote in the honest transcript. -/
def bs80 : TamarinDyLean.Replay.Bindings :=
  [(⟨"AS", .pub⟩, .pub "$AS"),
   (⟨"PS", .pub⟩, .pub "$PS"),
   (⟨"TPM_EK_Seed", .fresh⟩, .fresh 10),
   (⟨"pcrData", .msg⟩, .pub "pcr_data"),
   (⟨"R", .msg⟩, TamarinDyLean.Replay.ground bs65 ⟨"R", .msg⟩),
   (⟨"S", .msg⟩, TamarinDyLean.Replay.ground bs59 ⟨"S", .msg⟩),
   (⟨"T", .msg⟩, TamarinDyLean.Replay.ground bs65 ⟨"T", .msg⟩),
   (⟨"W", .msg⟩, TamarinDyLean.Replay.ground bs65 ⟨"W", .msg⟩),
   (⟨"E", .msg⟩, TamarinDyLean.Replay.ground bs75 ⟨"E", .msg⟩),
   (⟨"cv1val_in", .msg⟩, .app "Nonce" [.fresh 197]),
   (⟨"pcrset", .msg⟩, .app "Pcr_Set" [.fresh 204]),
   (⟨"f", .fresh⟩, .fresh 38),
   (⟨"cv1val", .msg⟩, .app "Nonce" [.fresh 197]),
   (⟨"r_cv1", .fresh⟩, .fresh 198),
   (⟨"pcrset_values", .fresh⟩, .fresh 214),
   (⟨"rnd_n_Q", .fresh⟩, .fresh 215)]
def i80 : transition.Input := ⟨.rule ⟨36, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs80, [213, 41, 201])⟩
def s80 : ExecTrace := runStep transition s79 i80
theorem r80 : s80.Reachable transition := reachable_step r79 i80
  (TamarinDyLean.Replay.wf sig TPM2_Quote.deep bs80 (by decide +kernel) (by native_decide))

/-- ChanOut_S in the honest transcript. -/
def bs81 : TamarinDyLean.Replay.Bindings :=
  [(⟨"A", .pub⟩, .pub "$PS"),
   (⟨"B", .pub⟩, .pub "$AS"),
   (⟨"x", .msg⟩, .app "pair" [.app "quotePCR" [.app "Pcr_Set" [.fresh 204], .fresh 214], .app "pair" [.app "plus" [.fresh 198, .app "multp" [.app "H_n_2" [.app "Nonce" [.fresh 215], .app "H_k_2" [.app "H_k_6" [.pub "pcr_data", TamarinDyLean.Replay.ground bs65 ⟨"R", .msg⟩, TamarinDyLean.Replay.ground bs59 ⟨"S", .msg⟩, TamarinDyLean.Replay.ground bs65 ⟨"T", .msg⟩, TamarinDyLean.Replay.ground bs65 ⟨"W", .msg⟩, TamarinDyLean.Replay.ground bs75 ⟨"E", .msg⟩], .app "H_6" [.app "quotePCR" [.app "Pcr_Set" [.fresh 204], .fresh 214]]]], .fresh 38]], .app "pair" [.app "Nonce" [.fresh 215], .pub "ret_TPM2_Quote"]]])]
def i81 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs81, [217, 18])⟩
def s81 : ExecTrace := runStep transition s80 i81
theorem r81 : s81.Reachable transition := reachable_step r80 i81
  (TamarinDyLean.Replay.wf sig ChanOut_S.deep bs81 (by decide +kernel) (by native_decide))

/-- ChanIn_S in the honest transcript. -/
def bs82 : TamarinDyLean.Replay.Bindings :=
  [(⟨"A", .pub⟩, .pub "$PS"),
   (⟨"B", .pub⟩, .pub "$AS"),
   (⟨"x", .msg⟩, TamarinDyLean.Replay.ground bs81 ⟨"x", .msg⟩)]
def i82 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs82, [219])⟩
def s82 : ExecTrace := runStep transition s81 i82
theorem r82 : s82.Reachable transition := reachable_step r81 i82
  (TamarinDyLean.Replay.wf sig ChanIn_S.deep bs82 (by decide +kernel) (by native_decide))

/-- Host_Receive_Quoted_PCR in the honest transcript. -/
def bs83 : TamarinDyLean.Replay.Bindings :=
  [(⟨"PS", .pub⟩, .pub "$PS"),
   (⟨"AS", .pub⟩, .pub "$AS"),
   (⟨"pcr_set", .fresh⟩, .fresh 204),
   (⟨"pcrset_values", .msg⟩, .fresh 214),
   (⟨"r_cv1", .msg⟩, .fresh 198),
   (⟨"h2", .msg⟩, .app "H_n_2" [.app "Nonce" [.fresh 215], .app "H_k_2" [.app "H_k_6" [.pub "pcr_data", TamarinDyLean.Replay.ground bs65 ⟨"R", .msg⟩, TamarinDyLean.Replay.ground bs59 ⟨"S", .msg⟩, TamarinDyLean.Replay.ground bs65 ⟨"T", .msg⟩, TamarinDyLean.Replay.ground bs65 ⟨"W", .msg⟩, TamarinDyLean.Replay.ground bs75 ⟨"E", .msg⟩], .app "H_6" [.app "quotePCR" [.app "Pcr_Set" [.fresh 204], .fresh 214]]]]),
   (⟨"f", .msg⟩, .fresh 38),
   (⟨"rnd_n_Q", .msg⟩, .fresh 215),
   (⟨"TPM_EK_Seed", .fresh⟩, .fresh 10),
   (⟨"small_c", .msg⟩, .app "H_k_6" [.pub "pcr_data", TamarinDyLean.Replay.ground bs65 ⟨"R", .msg⟩, TamarinDyLean.Replay.ground bs59 ⟨"S", .msg⟩, TamarinDyLean.Replay.ground bs65 ⟨"T", .msg⟩, TamarinDyLean.Replay.ground bs65 ⟨"W", .msg⟩, TamarinDyLean.Replay.ground bs75 ⟨"E", .msg⟩]),
   (⟨"basename", .msg⟩, .pub "bottom"),
   (⟨"sl", .msg⟩, .fresh 148),
   (⟨"A", .msg⟩, .app "multp" [.fresh 123, .pub "P1"]),
   (⟨"B", .msg⟩, TamarinDyLean.Replay.ground bs54 ⟨"B", .msg⟩),
   (⟨"C", .msg⟩, TamarinDyLean.Replay.ground bs54 ⟨"C", .msg⟩),
   (⟨"D", .msg⟩, TamarinDyLean.Replay.ground bs54 ⟨"D", .msg⟩),
   (⟨"S", .msg⟩, TamarinDyLean.Replay.ground bs59 ⟨"S", .msg⟩)]
def i83 : transition.Input := ⟨.rule ⟨37, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs83, [221, 209])⟩
def s83 : ExecTrace := runStep transition s82 i83
theorem r83 : s83.Reachable transition := reachable_step r82 i83
  (TamarinDyLean.Replay.wf sig Host_Receive_Quoted_PCR.deep bs83 (by decide +kernel) (by native_decide))

theorem oracle_correctness_two_pcr_quotes_same_credentials_proof : oracle_correctness_two_pcr_quotes_same_credentials := by
  apply (semantics_iff oracle_correctness_two_pcr_quotes_same_credentials.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2
  exact ⟨s83, r83, linear_of_nodup s83 (by native_decide),
    TamarinDyLean.Replay.restrictions _ _ (by native_decide),
    TamarinDyLean.ev_true (actionAt_iff s83) (by native_decide)⟩

end TPM_DAA_JoinQuote_with_fix_noBSN.Replay.Quote.SameCredentials
