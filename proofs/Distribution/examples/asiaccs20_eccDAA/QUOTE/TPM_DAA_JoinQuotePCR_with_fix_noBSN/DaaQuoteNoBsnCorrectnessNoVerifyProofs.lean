import Distribution.examples.asiaccs20_eccDAA.QUOTE.TPM_DAA_JoinQuotePCR_with_fix_noBSN.ReplayModel
import Distribution.examples.asiaccs20_eccDAA.QUOTE.TPM_DAA_JoinQuotePCR_with_fix_noBSN.DaaQuoteNoBsnJoinOnlyProofs

namespace TPM_DAA_JoinQuote_with_fix_noBSN.Replay.Quote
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
   (⟨"S", .msg⟩, .app "multp" [.fresh 148, TamarinDyLean.Replay.ground bs54 ⟨"B", .msg⟩]),
   (⟨"TPM_EK_Seed", .fresh⟩, .fresh 10),
   (⟨"f", .fresh⟩, .fresh 38),
   (⟨"cv1", .fresh⟩, .fresh 159),
   (⟨"r_cv1", .fresh⟩, .fresh 160)]
def i59 : transition.Input := ⟨.rule ⟨32, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs59, [158, 41])⟩
def s59 : ExecTrace := runStep transition s58 i59
theorem r59 : s59.Reachable transition := reachable_step r58 i59
  (TamarinDyLean.Replay.wf sig TPM2_Commit_2.deep bs59 (by decide +kernel) (by native_decide))

/-- Host_Store_Randomised_Credentials in the honest transcript. -/
def bs60 : TamarinDyLean.Replay.Bindings :=
  [(⟨"PS", .pub⟩, .pub "$PS"),
   (⟨"AS", .pub⟩, .pub "$AS"),
   (⟨"l", .fresh⟩, .fresh 148),
   (⟨"B", .msg⟩, TamarinDyLean.Replay.ground bs54 ⟨"B", .msg⟩),
   (⟨"E", .msg⟩, .app "E_S" [.fresh 160, TamarinDyLean.Replay.ground bs59 ⟨"S", .msg⟩]),
   (⟨"cv1val", .msg⟩, .app "Nonce" [.fresh 159]),
   (⟨"TPM_EK_Seed", .fresh⟩, .fresh 10),
   (⟨"A", .msg⟩, .app "multp" [.fresh 123, .pub "P1"]),
   (⟨"C", .msg⟩, TamarinDyLean.Replay.ground bs54 ⟨"C", .msg⟩),
   (⟨"D", .msg⟩, TamarinDyLean.Replay.ground bs54 ⟨"D", .msg⟩)]
def i60 : transition.Input := ⟨.rule ⟨33, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs60, [162, 153])⟩
def s60 : ExecTrace := runStep transition s59 i60
theorem r60 : s60.Reachable transition := reachable_step r59 i60
  (TamarinDyLean.Replay.wf sig Host_Store_Randomised_Credentials.deep bs60 (by decide +kernel) (by native_decide))

/-- Create_PCR_Sets in the honest transcript. -/
def bs61 : TamarinDyLean.Replay.Bindings :=
  [(⟨"pcr_set", .fresh⟩, .fresh 166),
   (⟨"PS", .pub⟩, .pub "$PS"),
   (⟨"AS", .pub⟩, .pub "$AS")]
def i61 : transition.Input := ⟨.rule ⟨34, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs61, [])⟩
def s61 : ExecTrace := runStep transition s60 i61
theorem r61 : s61.Reachable transition := reachable_step r60 i61
  (TamarinDyLean.Replay.wf sig Create_PCR_Sets.deep bs61 (by decide +kernel) (by native_decide))

/-- Host_Request_PCR_Quote in the honest transcript. -/
def bs62 : TamarinDyLean.Replay.Bindings :=
  [(⟨"PS", .pub⟩, .pub "$PS"),
   (⟨"AS", .pub⟩, .pub "$AS"),
   (⟨"pcr_set", .msg⟩, .fresh 166),
   (⟨"TPM_EK_Seed", .fresh⟩, .fresh 10),
   (⟨"basename", .msg⟩, .pub "bottom"),
   (⟨"sl", .msg⟩, .fresh 148),
   (⟨"r", .msg⟩, .fresh 123),
   (⟨"y", .msg⟩, .fresh 1),
   (⟨"x", .msg⟩, .fresh 0),
   (⟨"Q", .msg⟩, .app "multp" [.fresh 38, .pub "P1"]),
   (⟨"E", .msg⟩, TamarinDyLean.Replay.ground bs60 ⟨"E", .msg⟩),
   (⟨"cv1", .msg⟩, .fresh 159)]
def i62 : transition.Input := ⟨.rule ⟨35, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs62, [168, 165])⟩
def s62 : ExecTrace := runStep transition s61 i62
theorem r62 : s62.Reachable transition := reachable_step r61 i62
  (TamarinDyLean.Replay.wf sig Host_Request_PCR_Quote.deep bs62 (by decide +kernel) (by native_decide))

/-- ChanOut_S in the honest transcript. -/
def bs63 : TamarinDyLean.Replay.Bindings :=
  [(⟨"A", .pub⟩, .pub "$AS"),
   (⟨"B", .pub⟩, .pub "$PS"),
   (⟨"x", .msg⟩, .app "pair" [.app "pk" [.app "KDF_EK" [.fresh 10]], .app "pair" [.app "H_k_6" [.pub "pcr_data", .app "multp" [.fresh 148, .app "multp" [.fresh 123, .pub "P1"]], TamarinDyLean.Replay.ground bs59 ⟨"S", .msg⟩, .app "multp" [.fresh 148, TamarinDyLean.Replay.ground bs54 ⟨"C", .msg⟩], .app "multp" [.fresh 148, TamarinDyLean.Replay.ground bs54 ⟨"D", .msg⟩], TamarinDyLean.Replay.ground bs60 ⟨"E", .msg⟩], .app "pair" [.app "Nonce" [.fresh 159], .app "pair" [.app "Pcr_Set" [.fresh 166], .pub "TPM2_Quote"]]]])]
def i63 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs63, [170, 17])⟩
def s63 : ExecTrace := runStep transition s62 i63
theorem r63 : s63.Reachable transition := reachable_step r62 i63
  (TamarinDyLean.Replay.wf sig ChanOut_S.deep bs63 (by decide +kernel) (by native_decide))

/-- ChanIn_S in the honest transcript. -/
def bs64 : TamarinDyLean.Replay.Bindings :=
  [(⟨"A", .pub⟩, .pub "$AS"),
   (⟨"B", .pub⟩, .pub "$PS"),
   (⟨"x", .msg⟩, TamarinDyLean.Replay.ground bs63 ⟨"x", .msg⟩)]
def i64 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs64, [173])⟩
def s64 : ExecTrace := runStep transition s63 i64
theorem r64 : s64.Reachable transition := reachable_step r63 i64
  (TamarinDyLean.Replay.wf sig ChanIn_S.deep bs64 (by decide +kernel) (by native_decide))

/-- TPM2_Quote in the honest transcript. -/
def bs65 : TamarinDyLean.Replay.Bindings :=
  [(⟨"AS", .pub⟩, .pub "$AS"),
   (⟨"PS", .pub⟩, .pub "$PS"),
   (⟨"TPM_EK_Seed", .fresh⟩, .fresh 10),
   (⟨"pcrData", .msg⟩, .pub "pcr_data"),
   (⟨"R", .msg⟩, .app "multp" [.fresh 148, .app "multp" [.fresh 123, .pub "P1"]]),
   (⟨"S", .msg⟩, TamarinDyLean.Replay.ground bs59 ⟨"S", .msg⟩),
   (⟨"T", .msg⟩, .app "multp" [.fresh 148, TamarinDyLean.Replay.ground bs54 ⟨"C", .msg⟩]),
   (⟨"W", .msg⟩, .app "multp" [.fresh 148, TamarinDyLean.Replay.ground bs54 ⟨"D", .msg⟩]),
   (⟨"E", .msg⟩, TamarinDyLean.Replay.ground bs60 ⟨"E", .msg⟩),
   (⟨"cv1val_in", .msg⟩, .app "Nonce" [.fresh 159]),
   (⟨"pcrset", .msg⟩, .app "Pcr_Set" [.fresh 166]),
   (⟨"f", .fresh⟩, .fresh 38),
   (⟨"cv1val", .msg⟩, .app "Nonce" [.fresh 159]),
   (⟨"r_cv1", .fresh⟩, .fresh 160),
   (⟨"pcrset_values", .fresh⟩, .fresh 176),
   (⟨"rnd_n_Q", .fresh⟩, .fresh 177)]
def i65 : transition.Input := ⟨.rule ⟨36, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs65, [175, 41, 163])⟩
def s65 : ExecTrace := runStep transition s64 i65
theorem r65 : s65.Reachable transition := reachable_step r64 i65
  (TamarinDyLean.Replay.wf sig TPM2_Quote.deep bs65 (by decide +kernel) (by native_decide))

/-- ChanOut_S in the honest transcript. -/
def bs66 : TamarinDyLean.Replay.Bindings :=
  [(⟨"A", .pub⟩, .pub "$PS"),
   (⟨"B", .pub⟩, .pub "$AS"),
   (⟨"x", .msg⟩, .app "pair" [.app "quotePCR" [.app "Pcr_Set" [.fresh 166], .fresh 176], .app "pair" [.app "plus" [.fresh 160, .app "multp" [.app "H_n_2" [.app "Nonce" [.fresh 177], .app "H_k_2" [.app "H_k_6" [.pub "pcr_data", TamarinDyLean.Replay.ground bs65 ⟨"R", .msg⟩, TamarinDyLean.Replay.ground bs59 ⟨"S", .msg⟩, TamarinDyLean.Replay.ground bs65 ⟨"T", .msg⟩, TamarinDyLean.Replay.ground bs65 ⟨"W", .msg⟩, TamarinDyLean.Replay.ground bs60 ⟨"E", .msg⟩], .app "H_6" [.app "quotePCR" [.app "Pcr_Set" [.fresh 166], .fresh 176]]]], .fresh 38]], .app "pair" [.app "Nonce" [.fresh 177], .pub "ret_TPM2_Quote"]]])]
def i66 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs66, [179, 18])⟩
def s66 : ExecTrace := runStep transition s65 i66
theorem r66 : s66.Reachable transition := reachable_step r65 i66
  (TamarinDyLean.Replay.wf sig ChanOut_S.deep bs66 (by decide +kernel) (by native_decide))

/-- ChanIn_S in the honest transcript. -/
def bs67 : TamarinDyLean.Replay.Bindings :=
  [(⟨"A", .pub⟩, .pub "$PS"),
   (⟨"B", .pub⟩, .pub "$AS"),
   (⟨"x", .msg⟩, TamarinDyLean.Replay.ground bs66 ⟨"x", .msg⟩)]
def i67 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs67, [181])⟩
def s67 : ExecTrace := runStep transition s66 i67
theorem r67 : s67.Reachable transition := reachable_step r66 i67
  (TamarinDyLean.Replay.wf sig ChanIn_S.deep bs67 (by decide +kernel) (by native_decide))

/-- Host_Receive_Quoted_PCR in the honest transcript. -/
def bs68 : TamarinDyLean.Replay.Bindings :=
  [(⟨"PS", .pub⟩, .pub "$PS"),
   (⟨"AS", .pub⟩, .pub "$AS"),
   (⟨"pcr_set", .fresh⟩, .fresh 166),
   (⟨"pcrset_values", .msg⟩, .fresh 176),
   (⟨"r_cv1", .msg⟩, .fresh 160),
   (⟨"h2", .msg⟩, .app "H_n_2" [.app "Nonce" [.fresh 177], .app "H_k_2" [.app "H_k_6" [.pub "pcr_data", TamarinDyLean.Replay.ground bs65 ⟨"R", .msg⟩, TamarinDyLean.Replay.ground bs59 ⟨"S", .msg⟩, TamarinDyLean.Replay.ground bs65 ⟨"T", .msg⟩, TamarinDyLean.Replay.ground bs65 ⟨"W", .msg⟩, TamarinDyLean.Replay.ground bs60 ⟨"E", .msg⟩], .app "H_6" [.app "quotePCR" [.app "Pcr_Set" [.fresh 166], .fresh 176]]]]),
   (⟨"f", .msg⟩, .fresh 38),
   (⟨"rnd_n_Q", .msg⟩, .fresh 177),
   (⟨"TPM_EK_Seed", .fresh⟩, .fresh 10),
   (⟨"small_c", .msg⟩, .app "H_k_6" [.pub "pcr_data", TamarinDyLean.Replay.ground bs65 ⟨"R", .msg⟩, TamarinDyLean.Replay.ground bs59 ⟨"S", .msg⟩, TamarinDyLean.Replay.ground bs65 ⟨"T", .msg⟩, TamarinDyLean.Replay.ground bs65 ⟨"W", .msg⟩, TamarinDyLean.Replay.ground bs60 ⟨"E", .msg⟩]),
   (⟨"basename", .msg⟩, .pub "bottom"),
   (⟨"sl", .msg⟩, .fresh 148),
   (⟨"A", .msg⟩, .app "multp" [.fresh 123, .pub "P1"]),
   (⟨"B", .msg⟩, TamarinDyLean.Replay.ground bs54 ⟨"B", .msg⟩),
   (⟨"C", .msg⟩, TamarinDyLean.Replay.ground bs54 ⟨"C", .msg⟩),
   (⟨"D", .msg⟩, TamarinDyLean.Replay.ground bs54 ⟨"D", .msg⟩),
   (⟨"S", .msg⟩, TamarinDyLean.Replay.ground bs59 ⟨"S", .msg⟩)]
def i68 : transition.Input := ⟨.rule ⟨37, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs68, [183, 171])⟩
def s68 : ExecTrace := runStep transition s67 i68
theorem r68 : s68.Reachable transition := reachable_step r67 i68
  (TamarinDyLean.Replay.wf sig Host_Receive_Quoted_PCR.deep bs68 (by decide +kernel) (by native_decide))

theorem oracle_correctness_no_verify_proof : oracle_correctness_no_verify := by
  apply (semantics_iff oracle_correctness_no_verify.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2
  exact ⟨s68, r68, linear_of_nodup s68 (by native_decide),
    TamarinDyLean.Replay.restrictions _ _ (by native_decide),
    TamarinDyLean.ev_true (actionAt_iff s68) (by native_decide)⟩

end TPM_DAA_JoinQuote_with_fix_noBSN.Replay.Quote
