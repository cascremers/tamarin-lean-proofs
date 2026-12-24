import Distribution.examples.asiaccs20_eccDAA.QUOTE.TPM_DAA_JoinQuotePCR_with_fix_BSN.ReplayModel
import Distribution.examples.asiaccs20_eccDAA.QUOTE.TPM_DAA_JoinQuotePCR_with_fix_BSN.DaaQuoteBsnCorrectnessNoVerifyProofs

namespace TPM_DAA_JoinQuote_with_fix_BSN.Replay.Quote
open DY Tamarin

def deliver : Deriv := .sent 190
def i71 : transition.Input := ⟨.isend, (deliver.value sig s70).getD (pub "")⟩
def s71 : ExecTrace := runStep transition s70 i71
theorem r71 : s71.Reachable transition := reachable_step r70 i71
  (Deriv.sound sig s70 deliver _ (by native_decide))

/-- Verifier_Check_TPM_PCR_Quote in the honest transcript. -/
def bs72 : TamarinDyLean.Replay.Bindings :=
  [(⟨"pcr_set", .msg⟩, .fresh 173),
   (⟨"basename", .msg⟩, .fresh 151),
   (⟨"sl", .msg⟩, .fresh 148),
   (⟨"A", .msg⟩, .app "multp" [.fresh 123, .pub "P1"]),
   (⟨"B", .msg⟩, TamarinDyLean.Replay.ground bs54 ⟨"B", .msg⟩),
   (⟨"C", .msg⟩, TamarinDyLean.Replay.ground bs54 ⟨"C", .msg⟩),
   (⟨"D", .msg⟩, TamarinDyLean.Replay.ground bs54 ⟨"D", .msg⟩),
   (⟨"s_2_bar", .msg⟩, .app "F1" [.app "BSN" [.fresh 151]]),
   (⟨"y_2", .msg⟩, .app "F2" [.app "BSN" [.fresh 151]]),
   (⟨"f", .msg⟩, .fresh 38),
   (⟨"pcrset", .msg⟩, .app "Pcr_Set" [.fresh 173]),
   (⟨"pcrset_values", .msg⟩, .fresh 181),
   (⟨"rnd_n_Q", .msg⟩, .fresh 182),
   (⟨"h1", .msg⟩, .app "H_k_2" [TamarinDyLean.Replay.ground bs70 ⟨"small_c", .msg⟩, .app "H_6" [.app "quotePCR" [.app "Pcr_Set" [.fresh 173], .fresh 181]]]),
   (⟨"r_cv1", .msg⟩, .fresh 165),
   (⟨"h2", .msg⟩, TamarinDyLean.Replay.ground bs70 ⟨"h2", .msg⟩),
   (⟨"pkX", .msg⟩, .app "PkX" [.fresh 0, .pub "P2"]),
   (⟨"pkY", .msg⟩, .app "PkY" [.fresh 1, .pub "P2"]),
   (⟨"V", .pub⟩, .pub "$Verifier")]
def i72 : transition.Input := ⟨.rule ⟨38, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs72, [192, 4])⟩
def s72 : ExecTrace := runStep transition s71 i72
theorem r72 : s72.Reachable transition := reachable_step r71 i72
  (TamarinDyLean.Replay.wf sig Verifier_Check_TPM_PCR_Quote.deep bs72 (by decide +kernel) (by native_decide))

theorem oracle_correctness_with_verify_proof : oracle_correctness_with_verify := by
  apply (semantics_iff oracle_correctness_with_verify.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2
  exact ⟨s72, r72, linear_of_nodup s72 (by native_decide),
    TamarinDyLean.Replay.restrictions _ _ (by native_decide),
    TamarinDyLean.ev_true (actionAt_iff s72) (by native_decide)⟩

end TPM_DAA_JoinQuote_with_fix_BSN.Replay.Quote
