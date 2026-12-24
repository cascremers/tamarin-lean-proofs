import Distribution.examples.asiaccs20_eccDAA.SIGN.TPM_DAA_JoinSign_withFix_BSN.Theory
import Distribution.examples.asiaccs20_eccDAA.SIGN.TPM_DAA_JoinSign_withFix_BSN.DaaSignBsnTwoSameCredentialsDifferentBasenameProofs

namespace TPM_DAA_JoinSign_withFix_BSN.Replay.Signing.SameCredentialsDifferentBasename.Verification
open DY Tamarin

def deliver : Deriv := .sent 264
def i100 : transition.Input := ⟨.isend, (deliver.value sig s99).getD (pub "")⟩
def s100 : ExecTrace := runStep transition s99 i100
theorem r100 : s100.Reachable transition := reachable_step r99 i100
  (Deriv.sound sig s99 deliver _ (by native_decide))

/-- Verifier_Check_TPM_Message in the honest transcript. -/
def bs101 : TamarinDyLean.Replay.Bindings :=
  [(⟨"basename", .msg⟩, .fresh 210),
   (⟨"sl", .msg⟩, .fresh 148),
   (⟨"A", .msg⟩, .app "multp" [.fresh 123, .pub "P1"]),
   (⟨"B", .msg⟩, TamarinDyLean.Replay.ground bs54 ⟨"B", .msg⟩),
   (⟨"C", .msg⟩, TamarinDyLean.Replay.ground bs54 ⟨"C", .msg⟩),
   (⟨"D", .msg⟩, TamarinDyLean.Replay.ground bs54 ⟨"D", .msg⟩),
   (⟨"s_2_bar", .msg⟩, .app "F1" [.app "BSN" [.fresh 210]]),
   (⟨"y_2", .msg⟩, .app "F2" [.app "BSN" [.fresh 210]]),
   (⟨"f", .msg⟩, .fresh 38),
   (⟨"n_M", .msg⟩, .app "Nonce" [.fresh 256]),
   (⟨"c_tpm", .msg⟩, TamarinDyLean.Replay.ground bs93 ⟨"c_tpm", .msg⟩),
   (⟨"r_cv1", .msg⟩, .fresh 224),
   (⟨"h2", .msg⟩, TamarinDyLean.Replay.ground bs99 ⟨"h2", .msg⟩),
   (⟨"rnd_n_M", .msg⟩, .fresh 256),
   (⟨"m_in", .msg⟩, .fresh 232),
   (⟨"pkX", .msg⟩, .app "PkX" [.fresh 0, .pub "P2"]),
   (⟨"pkY", .msg⟩, .app "PkY" [.fresh 1, .pub "P2"]),
   (⟨"V", .pub⟩, .pub "$Verifier")]
def i101 : transition.Input := ⟨.rule ⟨40, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs101, [266, 4])⟩
def s101 : ExecTrace := runStep transition s100 i101
theorem r101 : s101.Reachable transition := reachable_step r100 i101
  (TamarinDyLean.Replay.wf sig Verifier_Check_TPM_Message.deep bs101 (by decide +kernel) (by native_decide))

/-- Signatures_NotLinked in the honest transcript. -/
def bs102 : TamarinDyLean.Replay.Bindings :=
  [(⟨"V", .pub⟩, .pub "$Verifier"),
   (⟨"bsn_in1", .msg⟩, .app "BSN" [.fresh 151]),
   (⟨"R1", .msg⟩, TamarinDyLean.Replay.ground bs57 ⟨"R", .msg⟩),
   (⟨"S1", .msg⟩, TamarinDyLean.Replay.ground bs57 ⟨"S", .msg⟩),
   (⟨"T1", .msg⟩, TamarinDyLean.Replay.ground bs57 ⟨"T", .msg⟩),
   (⟨"W1", .msg⟩, TamarinDyLean.Replay.ground bs57 ⟨"W", .msg⟩),
   (⟨"J1", .msg⟩, TamarinDyLean.Replay.ground bs64 ⟨"J", .msg⟩),
   (⟨"K1", .msg⟩, TamarinDyLean.Replay.ground bs64 ⟨"K", .msg⟩),
   (⟨"h2_host1", .msg⟩, TamarinDyLean.Replay.ground bs76 ⟨"h2", .msg⟩),
   (⟨"small_s1", .msg⟩, .app "plus" [.fresh 165, .app "multp" [TamarinDyLean.Replay.ground bs76 ⟨"h2", .msg⟩, .fresh 38]]),
   (⟨"n_M1", .msg⟩, .app "Nonce" [.fresh 197]),
   (⟨"msg1", .msg⟩, .app "Message" [.fresh 173]),
   (⟨"bsn_in2", .msg⟩, .app "BSN" [.fresh 210]),
   (⟨"R2", .msg⟩, TamarinDyLean.Replay.ground bs57 ⟨"R", .msg⟩),
   (⟨"S2", .msg⟩, TamarinDyLean.Replay.ground bs57 ⟨"S", .msg⟩),
   (⟨"T2", .msg⟩, TamarinDyLean.Replay.ground bs57 ⟨"T", .msg⟩),
   (⟨"W2", .msg⟩, TamarinDyLean.Replay.ground bs57 ⟨"W", .msg⟩),
   (⟨"J2", .msg⟩, TamarinDyLean.Replay.ground bs87 ⟨"J", .msg⟩),
   (⟨"K2", .msg⟩, TamarinDyLean.Replay.ground bs87 ⟨"K", .msg⟩),
   (⟨"h2_host2", .msg⟩, TamarinDyLean.Replay.ground bs99 ⟨"h2", .msg⟩),
   (⟨"small_s2", .msg⟩, .app "plus" [.fresh 224, .app "multp" [TamarinDyLean.Replay.ground bs99 ⟨"h2", .msg⟩, .fresh 38]]),
   (⟨"n_M2", .msg⟩, .app "Nonce" [.fresh 256]),
   (⟨"msg2", .msg⟩, .app "Message" [.fresh 232])]
def i102 : transition.Input := ⟨.rule ⟨42, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs102, [209, 268])⟩
def s102 : ExecTrace := runStep transition s101 i102
theorem r102 : s102.Reachable transition := reachable_step r101 i102
  (TamarinDyLean.Replay.wf sig Signatures_NotLinked.deep bs102 (by decide +kernel) (by native_decide))

theorem oracle_correctness_two_valid_unlinked_sigs_proof : oracle_correctness_two_valid_unlinked_sigs := by
  apply (semantics_iff oracle_correctness_two_valid_unlinked_sigs.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2
  exact ⟨s102, r102, linear_of_nodup s102 (by native_decide),
    TamarinDyLean.Replay.restrictions _ _ (by native_decide),
    TamarinDyLean.ev_true (actionAt_iff s102) (by native_decide)⟩

end TPM_DAA_JoinSign_withFix_BSN.Replay.Signing.SameCredentialsDifferentBasename.Verification
