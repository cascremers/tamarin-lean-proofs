import Distribution.examples.asiaccs20_eccDAA.SIGN.TPM_DAA_JoinSign_withFix_BSN.Theory
import Distribution.examples.asiaccs20_eccDAA.SIGN.TPM_DAA_JoinSign_withFix_BSN.DaaSignBsnCorrectnessNoVerifyProofs

namespace TPM_DAA_JoinSign_withFix_BSN.Replay.Signing
open DY Tamarin

def deliver : Deriv := .sent 205
def i77 : transition.Input := ⟨.isend, (deliver.value sig s76).getD (pub "")⟩
def s77 : ExecTrace := runStep transition s76 i77
theorem r77 : s77.Reachable transition := reachable_step r76 i77
  (Deriv.sound sig s76 deliver _ (by native_decide))

/-- Verifier_Check_TPM_Message in the honest transcript. -/
def bs78 : TamarinDyLean.Replay.Bindings :=
  [(⟨"basename", .msg⟩, .fresh 151),
   (⟨"sl", .msg⟩, .fresh 148),
   (⟨"A", .msg⟩, .app "multp" [.fresh 123, .pub "P1"]),
   (⟨"B", .msg⟩, TamarinDyLean.Replay.ground bs54 ⟨"B", .msg⟩),
   (⟨"C", .msg⟩, TamarinDyLean.Replay.ground bs54 ⟨"C", .msg⟩),
   (⟨"D", .msg⟩, TamarinDyLean.Replay.ground bs54 ⟨"D", .msg⟩),
   (⟨"s_2_bar", .msg⟩, .app "F1" [.app "BSN" [.fresh 151]]),
   (⟨"y_2", .msg⟩, .app "F2" [.app "BSN" [.fresh 151]]),
   (⟨"f", .msg⟩, .fresh 38),
   (⟨"n_M", .msg⟩, .app "Nonce" [.fresh 197]),
   (⟨"c_tpm", .msg⟩, TamarinDyLean.Replay.ground bs70 ⟨"c_tpm", .msg⟩),
   (⟨"r_cv1", .msg⟩, .fresh 165),
   (⟨"h2", .msg⟩, TamarinDyLean.Replay.ground bs76 ⟨"h2", .msg⟩),
   (⟨"rnd_n_M", .msg⟩, .fresh 197),
   (⟨"m_in", .msg⟩, .fresh 173),
   (⟨"pkX", .msg⟩, .app "PkX" [.fresh 0, .pub "P2"]),
   (⟨"pkY", .msg⟩, .app "PkY" [.fresh 1, .pub "P2"]),
   (⟨"V", .pub⟩, .pub "$Verifier")]
def i78 : transition.Input := ⟨.rule ⟨40, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs78, [207, 4])⟩
def s78 : ExecTrace := runStep transition s77 i78
theorem r78 : s78.Reachable transition := reachable_step r77 i78
  (TamarinDyLean.Replay.wf sig Verifier_Check_TPM_Message.deep bs78 (by decide +kernel) (by native_decide))

theorem oracle_correctness_with_verify_proof : oracle_correctness_with_verify := by
  apply (semantics_iff oracle_correctness_with_verify.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2
  exact ⟨s78, r78, linear_of_nodup s78 (by native_decide),
    TamarinDyLean.Replay.restrictions _ _ (by native_decide),
    TamarinDyLean.ev_true (actionAt_iff s78) (by native_decide)⟩

end TPM_DAA_JoinSign_withFix_BSN.Replay.Signing
