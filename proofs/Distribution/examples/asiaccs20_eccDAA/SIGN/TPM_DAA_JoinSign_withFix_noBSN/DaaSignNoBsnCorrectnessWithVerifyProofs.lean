import Distribution.examples.asiaccs20_eccDAA.SIGN.TPM_DAA_JoinSign_withFix_noBSN.ReplayModel
import Distribution.examples.asiaccs20_eccDAA.SIGN.TPM_DAA_JoinSign_withFix_noBSN.DaaSignNoBsnCorrectnessNoVerifyProofs

namespace TPM_DAA_JoinSign_withFix_NoBSN.Replay.Signing
open DY Tamarin

def deliver : Deriv := .sent 200
def i75 : transition.Input := ⟨.isend, (deliver.value sig s74).getD (pub "")⟩
def s75 : ExecTrace := runStep transition s74 i75
theorem r75 : s75.Reachable transition := reachable_step r74 i75
  (Deriv.sound sig s74 deliver _ (by native_decide))

/-- Verifier_Check_TPM_Message in the honest transcript. -/
def bs76 : TamarinDyLean.Replay.Bindings :=
  [(⟨"sl", .msg⟩, .fresh 148),
   (⟨"A", .msg⟩, .app "multp" [.fresh 123, .pub "P1"]),
   (⟨"B", .msg⟩, TamarinDyLean.Replay.ground bs54 ⟨"B", .msg⟩),
   (⟨"C", .msg⟩, TamarinDyLean.Replay.ground bs54 ⟨"C", .msg⟩),
   (⟨"D", .msg⟩, TamarinDyLean.Replay.ground bs54 ⟨"D", .msg⟩),
   (⟨"n_M", .msg⟩, .app "Nonce" [.fresh 192]),
   (⟨"c_tpm", .msg⟩, TamarinDyLean.Replay.ground bs68 ⟨"c_tpm", .msg⟩),
   (⟨"r_cv1", .msg⟩, .fresh 160),
   (⟨"h2", .msg⟩, TamarinDyLean.Replay.ground bs74 ⟨"h2", .msg⟩),
   (⟨"f", .msg⟩, .fresh 38),
   (⟨"rnd_n_M", .msg⟩, .fresh 192),
   (⟨"m_in", .msg⟩, .fresh 168),
   (⟨"pkX", .msg⟩, .app "PkX" [.fresh 0, .pub "P2"]),
   (⟨"pkY", .msg⟩, .app "PkY" [.fresh 1, .pub "P2"]),
   (⟨"V", .pub⟩, .pub "$Verifier")]
def i76 : transition.Input := ⟨.rule ⟨38, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs76, [202, 4])⟩
def s76 : ExecTrace := runStep transition s75 i76
theorem r76 : s76.Reachable transition := reachable_step r75 i76
  (TamarinDyLean.Replay.wf sig Verifier_Check_TPM_Message.deep bs76 (by decide +kernel) (by native_decide))

theorem oracle_correctness_with_verify_proof : oracle_correctness_with_verify := by
  apply (semantics_iff oracle_correctness_with_verify.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2
  exact ⟨s76, r76, linear_of_nodup s76 (by native_decide),
    TamarinDyLean.Replay.restrictions _ _ (by native_decide),
    TamarinDyLean.ev_true (actionAt_iff s76) (by native_decide)⟩

end TPM_DAA_JoinSign_withFix_NoBSN.Replay.Signing
