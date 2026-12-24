import Distribution.examples.asiaccs20_eccDAA.QUOTE.TPM_DAA_JoinQuotePCR_with_fix_noBSN.ReplayModel
import Distribution.examples.asiaccs20_eccDAA.QUOTE.TPM_DAA_JoinQuotePCR_with_fix_noBSN.DaaQuoteNoBsnCorrectnessNoVerifyProofs

namespace TPM_DAA_JoinQuote_with_fix_noBSN.Replay.Quote
open DY Tamarin

def deliver : Deriv := .sent 185
def i69 : transition.Input := ⟨.isend, (deliver.value sig s68).getD (pub "")⟩
def s69 : ExecTrace := runStep transition s68 i69
theorem r69 : s69.Reachable transition := reachable_step r68 i69
  (Deriv.sound sig s68 deliver _ (by native_decide))

/-- Verifier_Check_TPM_PCR_Quote in the honest transcript. -/
def bs70 : TamarinDyLean.Replay.Bindings :=
  [(⟨"pcr_set", .msg⟩, .fresh 166),
   (⟨"sl", .msg⟩, .fresh 148),
   (⟨"A", .msg⟩, .app "multp" [.fresh 123, .pub "P1"]),
   (⟨"B", .msg⟩, TamarinDyLean.Replay.ground bs54 ⟨"B", .msg⟩),
   (⟨"C", .msg⟩, TamarinDyLean.Replay.ground bs54 ⟨"C", .msg⟩),
   (⟨"D", .msg⟩, TamarinDyLean.Replay.ground bs54 ⟨"D", .msg⟩),
   (⟨"pcrset", .msg⟩, .app "Pcr_Set" [.fresh 166]),
   (⟨"pcrset_values", .msg⟩, .fresh 176),
   (⟨"rnd_n_Q", .msg⟩, .fresh 177),
   (⟨"h1", .msg⟩, .app "H_k_2" [TamarinDyLean.Replay.ground bs68 ⟨"small_c", .msg⟩, .app "H_6" [.app "quotePCR" [.app "Pcr_Set" [.fresh 166], .fresh 176]]]),
   (⟨"r_cv1", .msg⟩, .fresh 160),
   (⟨"h2", .msg⟩, TamarinDyLean.Replay.ground bs68 ⟨"h2", .msg⟩),
   (⟨"f", .msg⟩, .fresh 38),
   (⟨"pkX", .msg⟩, .app "PkX" [.fresh 0, .pub "P2"]),
   (⟨"pkY", .msg⟩, .app "PkY" [.fresh 1, .pub "P2"]),
   (⟨"V", .pub⟩, .pub "$Verifier")]
def i70 : transition.Input := ⟨.rule ⟨38, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs70, [187, 4])⟩
def s70 : ExecTrace := runStep transition s69 i70
theorem r70 : s70.Reachable transition := reachable_step r69 i70
  (TamarinDyLean.Replay.wf sig Verifier_Check_TPM_PCR_Quote.deep bs70 (by decide +kernel) (by native_decide))

theorem oracle_correctness_with_verify_proof : oracle_correctness_with_verify := by
  apply (semantics_iff oracle_correctness_with_verify.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2
  exact ⟨s70, r70, linear_of_nodup s70 (by native_decide),
    TamarinDyLean.Replay.restrictions _ _ (by native_decide),
    TamarinDyLean.ev_true (actionAt_iff s70) (by native_decide)⟩

end TPM_DAA_JoinQuote_with_fix_noBSN.Replay.Quote
