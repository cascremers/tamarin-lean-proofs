import Distribution.examples.asiaccs20_eccDAA.QUOTE.TPM_DAA_JoinQuotePCR_with_fix_BSN.ReplayModel
import Distribution.examples.asiaccs20_eccDAA.QUOTE.TPM_DAA_JoinQuotePCR_with_fix_BSN.DaaQuoteBsnTwoSameCredentialsSameBasenameProofs

namespace TPM_DAA_JoinQuote_with_fix_BSN.Replay.Quote.SameCredentialsSameBasename.Verification
open DY Tamarin

def deliver : Deriv := .sent 231
def i87 : transition.Input := ⟨.isend, (deliver.value sig s86).getD (pub "")⟩
def s87 : ExecTrace := runStep transition s86 i87
theorem r87 : s87.Reachable transition := reachable_step r86 i87
  (Deriv.sound sig s86 deliver _ (by native_decide))

/-- Verifier_Check_TPM_PCR_Quote in the honest transcript. -/
def bs88 : TamarinDyLean.Replay.Bindings :=
  [(⟨"pcr_set", .msg⟩, .fresh 214),
   (⟨"basename", .msg⟩, .fresh 151),
   (⟨"sl", .msg⟩, .fresh 148),
   (⟨"A", .msg⟩, .app "multp" [.fresh 123, .pub "P1"]),
   (⟨"B", .msg⟩, TamarinDyLean.Replay.ground bs54 ⟨"B", .msg⟩),
   (⟨"C", .msg⟩, TamarinDyLean.Replay.ground bs54 ⟨"C", .msg⟩),
   (⟨"D", .msg⟩, TamarinDyLean.Replay.ground bs54 ⟨"D", .msg⟩),
   (⟨"s_2_bar", .msg⟩, .app "F1" [.app "BSN" [.fresh 151]]),
   (⟨"y_2", .msg⟩, .app "F2" [.app "BSN" [.fresh 151]]),
   (⟨"f", .msg⟩, .fresh 38),
   (⟨"pcrset", .msg⟩, .app "Pcr_Set" [.fresh 214]),
   (⟨"pcrset_values", .msg⟩, .fresh 222),
   (⟨"rnd_n_Q", .msg⟩, .fresh 223),
   (⟨"h1", .msg⟩, .app "H_k_2" [TamarinDyLean.Replay.ground bs86 ⟨"small_c", .msg⟩, .app "H_6" [.app "quotePCR" [.app "Pcr_Set" [.fresh 214], .fresh 222]]]),
   (⟨"r_cv1", .msg⟩, .fresh 206),
   (⟨"h2", .msg⟩, TamarinDyLean.Replay.ground bs86 ⟨"h2", .msg⟩),
   (⟨"pkX", .msg⟩, .app "PkX" [.fresh 0, .pub "P2"]),
   (⟨"pkY", .msg⟩, .app "PkY" [.fresh 1, .pub "P2"]),
   (⟨"V", .pub⟩, .pub "$Verifier")]
def i88 : transition.Input := ⟨.rule ⟨38, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs88, [233, 4])⟩
def s88 : ExecTrace := runStep transition s87 i88
theorem r88 : s88.Reachable transition := reachable_step r87 i88
  (TamarinDyLean.Replay.wf sig Verifier_Check_TPM_PCR_Quote.deep bs88 (by decide +kernel) (by native_decide))

/-- Signatures_Linked in the honest transcript. -/
def bs89 : TamarinDyLean.Replay.Bindings :=
  [(⟨"V", .pub⟩, .pub "$Verifier"),
   (⟨"pcrset1", .msg⟩, .app "Pcr_Set" [.fresh 173]),
   (⟨"bsn_in1", .msg⟩, .app "BSN" [.fresh 151]),
   (⟨"R1", .msg⟩, TamarinDyLean.Replay.ground bs57 ⟨"R", .msg⟩),
   (⟨"S1", .msg⟩, TamarinDyLean.Replay.ground bs57 ⟨"S", .msg⟩),
   (⟨"T1", .msg⟩, TamarinDyLean.Replay.ground bs57 ⟨"T", .msg⟩),
   (⟨"W1", .msg⟩, TamarinDyLean.Replay.ground bs57 ⟨"W", .msg⟩),
   (⟨"J1", .msg⟩, TamarinDyLean.Replay.ground bs64 ⟨"J", .msg⟩),
   (⟨"K1", .msg⟩, TamarinDyLean.Replay.ground bs64 ⟨"K", .msg⟩),
   (⟨"curlyP1", .msg⟩, .app "quotePCR" [.app "Pcr_Set" [.fresh 173], .fresh 181]),
   (⟨"h2_host1", .msg⟩, TamarinDyLean.Replay.ground bs70 ⟨"h2", .msg⟩),
   (⟨"small_s1", .msg⟩, .app "plus" [.fresh 165, .app "multp" [TamarinDyLean.Replay.ground bs70 ⟨"h2", .msg⟩, .fresh 38]]),
   (⟨"n_Q1", .msg⟩, .app "Nonce" [.fresh 182]),
   (⟨"pcrData1", .msg⟩, .pub "pcr_data"),
   (⟨"pcrset2", .msg⟩, .app "Pcr_Set" [.fresh 214]),
   (⟨"bsn_in2", .msg⟩, .app "BSN" [.fresh 151]),
   (⟨"R2", .msg⟩, TamarinDyLean.Replay.ground bs57 ⟨"R", .msg⟩),
   (⟨"S2", .msg⟩, TamarinDyLean.Replay.ground bs57 ⟨"S", .msg⟩),
   (⟨"T2", .msg⟩, TamarinDyLean.Replay.ground bs57 ⟨"T", .msg⟩),
   (⟨"W2", .msg⟩, TamarinDyLean.Replay.ground bs57 ⟨"W", .msg⟩),
   (⟨"J2", .msg⟩, TamarinDyLean.Replay.ground bs64 ⟨"J", .msg⟩),
   (⟨"K2", .msg⟩, TamarinDyLean.Replay.ground bs64 ⟨"K", .msg⟩),
   (⟨"curlyP2", .msg⟩, .app "quotePCR" [.app "Pcr_Set" [.fresh 214], .fresh 222]),
   (⟨"h2_host2", .msg⟩, TamarinDyLean.Replay.ground bs86 ⟨"h2", .msg⟩),
   (⟨"small_s2", .msg⟩, .app "plus" [.fresh 206, .app "multp" [TamarinDyLean.Replay.ground bs86 ⟨"h2", .msg⟩, .fresh 38]]),
   (⟨"n_Q2", .msg⟩, .app "Nonce" [.fresh 223]),
   (⟨"pcrData2", .msg⟩, .pub "pcr_data")]
def i89 : transition.Input := ⟨.rule ⟨39, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs89, [194, 235])⟩
def s89 : ExecTrace := runStep transition s88 i89
theorem r89 : s89.Reachable transition := reachable_step r88 i89
  (TamarinDyLean.Replay.wf sig Signatures_Linked.deep bs89 (by decide +kernel) (by native_decide))

theorem oracle_correctness_two_valid_linked_quotes_proof : oracle_correctness_two_valid_linked_quotes := by
  apply (semantics_iff oracle_correctness_two_valid_linked_quotes.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2
  exact ⟨s89, r89, linear_of_nodup s89 (by native_decide),
    TamarinDyLean.Replay.restrictions _ _ (by native_decide),
    TamarinDyLean.ev_true (actionAt_iff s89) (by native_decide)⟩

end TPM_DAA_JoinQuote_with_fix_BSN.Replay.Quote.SameCredentialsSameBasename.Verification
